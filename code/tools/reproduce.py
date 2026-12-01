"""Run build and kernel-environment audits. Python 3.9+, standard library only."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, subprocess, sys, time

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def verify_sources():
    manifest = json.loads((ROOT / 'provenance/snapshot-files.json').read_text(encoding='utf-8'))
    errors = []
    for item in manifest['files']:
        if item['included']:
            path = ROOT / item['path']
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
                errors.append(item['path'])
    if errors:
        raise RuntimeError('Frozen source hash mismatch: ' + ', '.join(errors))
    return manifest['commit']

def parse_environment(log):
    declarations = []
    pattern = r'AUDITDECL ([^\s|]+) \| (\w+) \| AXIOMS \[(.*?)\] \| DEPS \[(.*?)\]'
    for match in re.finditer(pattern, log, re.S):
        name, kind, axioms, deps = match.groups()
        declarations.append({'name': name, 'kind': kind,
                             'axioms': [x.strip() for x in axioms.split(',') if x.strip()],
                             'project_dependencies': [x.strip() for x in deps.split(',') if x.strip()]})
    if not declarations or len(declarations) != log.count('AUDITDECL '):
        raise RuntimeError('Incomplete environment-log parsing')
    bad = [d for d in declarations if d['kind'] in {'axiom', 'opaque', 'unsafe'}
           or set(d['axioms']) - ALLOWED]
    summary = {'project_declarations': len(declarations),
               'theorems': sum(d['kind'] == 'theorem' for d in declarations),
               'axiom_union': sorted({a for d in declarations for a in d['axioms']}),
               'unexpected': bad}
    if bad:
        raise RuntimeError('Unexpected project declarations or axiom dependencies')
    return declarations, summary

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cold', action='store_true', help='Refuse existing .lake; never deletes a cache')
    parser.add_argument('--output', default='verification/local-run', help='New output directory')
    args = parser.parse_args()
    if args.cold and (ROOT / '.lake').exists():
        raise RuntimeError('Cold run requires a fresh extraction without .lake')
    output = Path(args.output)
    if not output.is_absolute():
        output = ROOT / output
    output.mkdir(parents=True, exist_ok=False)
    report = {'started_utc': now(), 'cold_requested': args.cold,
              'cache_existed_at_start': (ROOT / '.lake').exists(),
              'snapshot_commit': verify_sources(),
              'toolchain_file': (ROOT / 'lean-toolchain').read_text().strip(), 'steps': []}

    def save():
        (output / 'result.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')

    def run(label, command):
        start = time.monotonic()
        entry = {'label': label, 'command': command, 'started_utc': now()}
        report['steps'].append(entry)
        save()
        print('Running ' + ' '.join(command), flush=True)
        with (output / (label + '.log')).open('w', encoding='utf-8') as log:
            try:
                p = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
                code = p.returncode
            except OSError as exc:
                log.write(type(exc).__name__ + ': ' + str(exc) + '\n')
                code = 127
        entry.update(exit_code=code, seconds=round(time.monotonic() - start, 3), finished_utc=now())
        save()
        if code:
            raise RuntimeError(label + ' failed with exit code ' + str(code))
        return (output / (label + '.log')).read_text(encoding='utf-8')

    try:
        lean_version = run('lean-version', ['lean', '--version'])
        if not re.search(r'version 4\.34\.0\b', lean_version):
            raise RuntimeError('Lean version does not match frozen toolchain')
        run('lake-version', ['lake', '--version'])
        run('lake-build', ['lake', 'build'])
        run('snapshot-audit', ['lake', 'env', 'lean', 'Audit.lean'])
        run('core-axioms', ['lake', 'env', 'lean', 'tools/CheckAxioms.lean'])
        environment = run('environment-axioms', ['lake', 'env', 'lean', 'tools/CheckEnvironment.lean'])
        declarations, summary = parse_environment(environment)
        (output / 'declarations.json').write_text(json.dumps(declarations, indent=2) + '\n', encoding='utf-8')
        (output / 'axiom-summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
        supplement = run('supplementary-axioms', [sys.executable, 'tools/check_supplement.py'])
        _, supplement_summary = parse_environment(supplement)
        (output / 'supplementary-summary.json').write_text(json.dumps(supplement_summary, indent=2) + '\n', encoding='utf-8')
        report['source_hashes_after_match'] = verify_sources() == report['snapshot_commit']
        report['status'] = 'passed'
        print(json.dumps(summary, indent=2), flush=True)
    except Exception as exc:
        report.update(status='failed', error=str(exc))
        raise
    finally:
        report['finished_utc'] = now()
        save()

if __name__ == '__main__':
    main()
