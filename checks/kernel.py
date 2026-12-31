"""Clean compilation, audit and module-by-module kernel replay."""
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = (ROOT/"modules.txt").read_text().splitlines()
JOBS = int(os.environ.get("LENGTHS_JOBS", "1"))
TARGETS = set("""exact_protocol_iff compile generate spectrum_iff multiples network_threshold sat_window
single_exception compare_lengths same_spectrum first_bound regularity tail_test
compress_patterns boolean_windows rotation_graph compile_narrow membership_certificate
tail_certificate containment_certificate single_length comparison window_answers
narrow_answers narrow_single families all_spectra_graph multiples_graph list_size
representation_size three_cuts shift_and_tail atoms""".split())


def need(condition, message):
    if not condition:
        raise SystemExit(message)


def listing():
    files = {Path(name.replace(".", "/") + ".lean") for name in MODULES}
    actual = {path.relative_to(ROOT) for path in ROOT.rglob("*.lean")
              if not set(path.relative_to(ROOT).parts) & {".lake", ".git"}}
    need(actual == files and len(files) == len(MODULES) == 51, "unexpected Lean input set")
    for path in sorted(files):
        src = (ROOT/path).read_text()
        need(not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|opaque|sorryAx)\b"
                           r"|^\s*axiom\b", src, re.M), f"check disallowed term in {path}")
        need("run_cmd" not in src or path.name == "LengthsAudit.lean", f"check command in {path}")
    return files


def call(*args, cwd, env):
    return args, subprocess.run(args, cwd=cwd, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def show(done):
    args, result = done
    print(result.stdout, end="", flush=True)
    need(result.returncode == 0, f"failed command {args}")
    return result.stdout


def run(*args, cwd, env):
    return show(call(*args, cwd=cwd, env=env))


def replay(pool, stage, env, lean, kernel):
    # Jobs start in the order of modules.txt, so every import was submitted earlier.
    # The output keeps this order for any number of jobs.
    started = {}

    def build(name):
        stem = name.replace(".", "/")
        for dep in re.findall(r"^import (\S+)", (stage/(stem+".lean")).read_text(), re.M):
            if dep in MODULES and started[dep].result()[1].returncode:
                return name, subprocess.CompletedProcess(name, 1, f"failed import {dep}\n")
        return call(lean, "-DwarningAsError=true", "-o", stem+".olean", stem+".lean",
                    cwd=stage, env=env)

    for name in MODULES:
        started[name] = pool.submit(build, name)
    for name in MODULES:
        print("compiling", name, flush=True)
        out = show(started[name].result())
        need(all(w not in out for w in ("sorryAx", "warning:", "declaration uses")), name)
        if name == "LengthsAudit":
            audited = re.findall(r"^FullCuts\.(\w+) depends on axioms \[(.*?)\]$", out, re.M)
            need(len(audited) == len(TARGETS) and {n for n, a in audited} == TARGETS,
                 "endpoint set mismatch")
            need(all(set(a.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}
                     for n, a in audited), "axiom mismatch")
            need("Checked 1179 project declarations" in out, "dependency count mismatch")
            need(set(re.findall(r"Flow\.\w+", out)) == {n for n in MODULES if n.startswith("Flow.")},
                 "module dependency mismatch")
    env = dict(env, LEAN_NUM_THREADS="1")
    for name in MODULES:
        started[name] = pool.submit(call, kernel, "-v", name, cwd=stage, env=env)
    for name in MODULES:
        out = show(started[name].result())
        need(out.splitlines() == ["replaying " + name], f"wrong replay set for {name}")


def main():
    files = listing()
    need(os.environ.get("LEAN_PATH"), "use lake env or a prepared Lean environment")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    lean, kernel = (prefix/"bin"/tool for tool in ("lean", "leanchecker"))
    version = run(lean, "--version", cwd=ROOT, env=os.environ)
    need("version 4.34.1," in version and "5045d0056413266e57c625dcd7c365b10e377c52" in version,
         "Lean revision mismatch")
    with tempfile.TemporaryDirectory(prefix="lengths-") as tmp:
        stage = Path(tmp).resolve()
        for src in sorted(files):
            (stage/src).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT/src, stage/src)
        paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        paths = [p for p in paths if p not in (ROOT, ROOT/".lake/build/lib/lean")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [stage, *paths])))
        with ThreadPoolExecutor(JOBS) as pool:
            try:
                replay(pool, stage, env, lean, kernel)
            finally:
                pool.shutdown(cancel_futures=True)
    print(f"PASS compiled and replayed {len(MODULES)} modules. Audited {len(TARGETS)} endpoints.")


if __name__ == "__main__":
    main()
