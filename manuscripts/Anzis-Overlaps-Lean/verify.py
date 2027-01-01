"""Compile the complete local import graph and check the theorem dependencies."""

import json
import os
import re
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent



def run(work, name):
    result = subprocess.run(
        ["lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
        cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode:
        raise RuntimeError(f"{name}.lean failed\n{result.stdout}")
    return result.stdout


def scan(source):
    # Each file uses one named namespace. Anonymous sections do not add a prefix.
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
        raise ValueError("Unapproved declaration or proof escape")
    ns = re.findall(r"^namespace (Anzis\.\w+)", code, re.M)
    names = re.findall(r"^(?:@\[.*?\]\s*)?(?:lemma|theorem)\s+(\S+)", code, re.M)
    if names and len(ns) != 1:
        raise ValueError("Expected one namespace for each file containing theorems")
    return [ns[0] + "." + n for n in names]


# Use the same axiom collector as Lean's #print axioms. Reuse the visited
# set across theorems to avoid traversing Mathlib separately for each one.
AUDIT = """import Verification
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let names := [
    @@NAMES@@
  ].map String.toName
  let mut state : Lean.CollectAxioms.State := {}
  for name in names do
    let some (.thmInfo _) := env.find? name
      | throwError "Missing theorem {name}"
    state := (((Lean.CollectAxioms.collect name).run env).run state).2
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do
      throwError "Unapproved axiom {a}"
  logInfo m!"Audited {names.length} public theorems and lemmas."
  logInfo "Allowed dependencies: propext, Classical.choice, Quot.sound."
"""


def audit(work, names):
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or duplicate theorem names")
    rows = ",\n    ".join(json.dumps(n, ensure_ascii=False) for n in sorted(names))
    (work / "Audit.lean").write_text(AUDIT.replace("@@NAMES@@", rows))
    log = run(work, "Audit")
    if f"Audited {len(names)} public theorems and lemmas." not in log:
        raise ValueError("Missing axiom report")
    print(log, end="")


def check(work):
    deps = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    os.environ["LEAN_PATH"] = os.pathsep.join(
        [str(work)] + [str(Path(p).resolve()) for p in deps if p]
    )
    files = {p.stem: p.read_text() for p in HERE.glob("*.lean")}
    roots = re.findall(r'^  "(\w+)",$', (HERE / "lakefile.toml").read_text(), re.M)
    if set(roots) != set(files) or not {"Statement", "Verification"} <= set(roots):
        raise ValueError("Lean source set differs from the Lake project")
    pending, reports, names = {}, {}, []
    for name, src in files.items():
        (work / (name + ".lean")).write_text(src)
        pending[name] = set(re.findall(r"^import (\w+)", src, re.M)) - {"Mathlib", "Lean", "Std"}
        names.extend(scan(src))
    jobs = max(1, int(os.environ.get("ANZIS_JOBS", "2")))
    active = {}
    with ThreadPoolExecutor(jobs) as pool:
        while pending or active:
            ready = sorted(n for n, req in pending.items() if req <= reports.keys())
            for name in ready[:jobs - len(active)]:
                active[pool.submit(run, work, name)] = name
                del pending[name]
            if not active:
                raise ValueError(f"Missing dependency or cycle in {pending}")
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for job in done:
                reports[active.pop(job)] = job.result()
    for name in roots:
        print(f"Checked {name}.lean", flush=True)
        if reports[name]:
            print(reports[name], end="")
    audit(work, names)
    print(f"PASS. Rebuilt {len(files)} local modules without warnings.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(Path(directory))
