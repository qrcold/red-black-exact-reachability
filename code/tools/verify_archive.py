"""Verify archive hashes, source imports, map links and source-scan evidence."""
from pathlib import Path
import argparse, hashlib, json, re

ROOT = Path(__file__).resolve().parents[1]

def lean_code(text):
    """Mask nested Lean comments and string literals, retaining line numbers."""
    out, i, depth = [], 0, 0
    string = False
    while i < len(text):
        c, pair = text[i], text[i:i+2]
        if depth:
            if pair == '/-':
                depth += 1; out.extend('  '); i += 2; continue
            if pair == '-/':
                depth -= 1; out.extend('  '); i += 2; continue
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if string:
            if c == '\\' and i + 1 < len(text):
                out.extend('  '); i += 2; continue
            if c == '"':
                string = False
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if pair == '/-':
            depth = 1; out.extend('  '); i += 2; continue
        if pair == '--':
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            out.extend(' ' * (end - i)); i = end; continue
        if c == '"':
            string = True; out.append(' '); i += 1; continue
        out.append(c); i += 1
    return ''.join(out)

def inspect():
    manifest = json.loads((ROOT / 'provenance/snapshot-files.json').read_text(encoding='utf-8'))
    proof_files = [x['path'] for x in manifest['files'] if x['included'] and x['path'].endswith('.lean')]
    supplement = json.loads((ROOT / 'provenance/supplementary-files.json').read_text(encoding='utf-8'))
    for item in supplement['files']:
        p = ROOT / item['path']
        if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != item['sha256']:
            raise RuntimeError('Supplementary source hash mismatch')
    errors, imports, hits, raw_hits = [], [], [], []
    for item in manifest['files']:
        if item['included']:
            p = ROOT / item['path']
            if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != item['sha256']:
                errors.append('Frozen file changed: ' + item['path'])
    scan = re.compile(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|opaque|implemented_by|extern|partial|trustCompiler|ofReduceBool|syntax|macro|elab|run_cmd|run_tac)\b|\bset_option\s+(?:debug\.skipKernelTC|type_check|kernel)')
    for name in proof_files + [x['path'] for x in supplement['files']]:
        text = (ROOT / name).read_text(encoding='utf-8')
        code = lean_code(text)
        for match in scan.finditer(text):
            raw_hits.append({'file': name, 'line': text.count('\n', 0, match.start()) + 1, 'token': match.group()})
        for match in scan.finditer(code):
            hits.append({'file': name, 'line': code.count('\n', 0, match.start()) + 1, 'token': match.group()})
        for match in re.finditer(r'^import\s+([^\n]+)', code, re.M):
            for module in match.group(1).split():
                imports.append(module)
                if module.startswith('RedBlackRat') and not (ROOT / (module.replace('.', '/') + '.lean')).is_file():
                    errors.append('Missing import: ' + module)
    if hits:
        errors.append('Suspicious executable Lean source tokens found')
    links = []
    for target, line in re.findall(r'\]\(([^()]+\.lean)(?:#L(\d+))?\)', (ROOT / 'THEOREM_MAP.md').read_text(encoding='utf-8')):
        path = ROOT / target
        exists = path.is_file()
        valid = exists and (not line or 1 <= int(line) <= len(path.read_text(encoding='utf-8').splitlines()))
        links.append({'target': target, 'line': int(line) if line else None, 'valid': valid})
        if not valid:
            errors.append('Broken theorem-map link: ' + target)
    packages = json.loads((ROOT / 'lake-manifest.json').read_text())['packages']
    if packages:
        errors.append('Unexpected external packages')
    return {'snapshot_commit': manifest['commit'], 'frozen_lean_files': len(proof_files),
            'frozen_hashes_match': not any(x.startswith('Frozen') for x in errors),
            'external_imports': sorted(set(x for x in imports if not x.startswith('RedBlackRat'))),
            'external_packages': packages, 'executable_source_hits': hits,
            'raw_token_hits': raw_hits, 'map_links': links, 'errors': errors}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--report', help='Write JSON report to this relative or absolute file')
    args = parser.parse_args()
    report = inspect()
    sums = ROOT / 'SHA256SUMS'
    if sums.is_file():
        failures = []
        entries = []
        for line in sums.read_text().splitlines():
            digest, name = line.split('  ', 1)
            entries.append(name)
            path = ROOT / name
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                failures.append(name)
        report['archive_hash_failures'] = failures
        report['archive_manifest_files'] = len(entries)
        report['errors'].extend('Archive file changed: ' + name for name in failures)
    if args.report:
        p = Path(args.report)
        if not p.is_absolute():
            p = ROOT / p
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: value for key, value in report.items() if key not in {'map_links', 'raw_token_hits'}}, indent=2))
    if report['errors']:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
