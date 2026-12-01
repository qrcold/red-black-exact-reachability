"""Elaborate the unchanged historical example and audit its declarations."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
source = (ROOT / 'supplementary/AuditCounterexamples.lean').read_text(encoding='utf-8')
audit = (ROOT / 'tools/CheckEnvironment.lean').read_text(encoding='utf-8')
audit = audit.replace('import RedBlackRat\nimport Lean\n', '')
audit = audit.replace('"RedBlackRat."', '"PublicationAudit."')
audit = audit.replace('"_private.RedBlackRat."', '"_private.PublicationAudit."')
target = ROOT / '.lake/archive-audit/SupplementaryEnvironment.lean'
target.parent.mkdir(parents=True, exist_ok=True)
target.write_text('import Lean\n' + source + '\n' + audit, encoding='utf-8')
raise SystemExit(subprocess.run(['lake', 'env', 'lean', str(target.relative_to(ROOT))], cwd=ROOT).returncode)
