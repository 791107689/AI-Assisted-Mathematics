"""Replay a WOWII Lean certificate with the pinned project dependencies."""
from pathlib import Path
import subprocess

project = Path(__file__).resolve().parent
modules = ["Counterexample354_36", "Full354", "Center354", "Refutation354", "ChainSeed354"] if (project / "Refutation354.lean").exists() else [
    "Core356", "TreeLayers356", "Strong356", "TreeCenterMetric", "Center356", "CenterGeometry356", "Official356"]
output = project / ".lake/build/lib/lean"
output.mkdir(parents=True, exist_ok=True)
for name in modules:
    print(f"Checking {name}", flush=True)
    subprocess.run(["lake", "env", "lean", "-o", str(output.relative_to(project) / (name + ".olean")), name + ".lean"],
                   cwd=project, check=True)
