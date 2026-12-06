"""r3-only bridge to the frozen source's independent bounded-coverage reader."""
import hashlib
import importlib.util
import sys
from pathlib import Path

sys.dont_write_bytecode = True
DEFAULT_SOURCE_ROOT = Path("/opt/mj0-recovery-worktrees/rewind-v15-stack-barrier")


def review_rule_coverage(directory, request, source_root=DEFAULT_SOURCE_ROOT):
    source_root = Path(source_root)
    reader = source_root / "tools/diagnostics/read_bounded_rule_coverage.py"
    projection = source_root / "tools/diagnostics/bounded_rule_coverage.py"
    spec = importlib.util.spec_from_file_location("_r3_rule_coverage_readback", reader)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    report = module.review_rule_coverage(Path(directory), request)
    report["reader_sources"] = [
        {"path": str(path), "bytes": path.stat().st_size,
         "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        for path in (reader, projection)
    ]
    return report
