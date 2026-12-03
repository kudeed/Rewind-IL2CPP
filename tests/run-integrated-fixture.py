"""Run an integrated self-contained suite with its explicit argument contract."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

project = sys.argv[1]
spec = json.loads(Path(__file__).with_name("integrated-fixtures.json").read_text())
if project in spec:
    with tempfile.TemporaryDirectory(prefix="rewind-fixture-") as directory:
        arguments = [value.replace("{temp}", directory) for value in spec[project]]
        raise SystemExit(subprocess.run(["dotnet", "run", "--project", project, "-c", "Release", "--no-build", "--", *arguments]).returncode)
