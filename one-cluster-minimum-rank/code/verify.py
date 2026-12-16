"""Compile the entire local proof graph and replay each module using Lean's kernel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess

project = Path(__file__).resolve().parent
lake = shutil.which("lake") or str(Path.home()/".elan/bin/lake")
sources = project/"Proofs"
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = ["Cerny133.OneCluster.square","Cerny133.OneCluster.sharp","Cerny133.OneCluster.synchronizing","Cerny133.OneCluster.circular","Cerny133.OneCluster.shorten","Cerny133.OneCluster.price","Cerny133.OneCluster.short_test","Cerny132.Hub.twice","Cerny132.Hub.high","Cerny132.Capacity.total","Cerny132.Capacity.sharp","Cerny132.Capacity.steer_tail","Cerny133.Pencil.short_extension"]

def run():
    local = {f.stem:f for f in sources.glob("*.lean")}
    edges = {}
    for name,path in local.items():
        imports = re.findall(r"^(?:public )?import (\S+)",path.read_text(),flags=re.M)
        unexpected = [t for t in imports if t not in local and
                      t.split(".")[0] not in {"Mathlib","Std","Init","Lean"}]
        if unexpected:
            raise RuntimeError((name,unexpected))
        edges[name] = {t for t in imports if t in local}
    needed = set()
    def visit(t):
        if t not in needed:
            needed.add(t)
            for v in edges[t]:
                visit(v)
    visit("ClusterRank")
    if needed != set(local):
        raise RuntimeError(("unreferenced sources",set(local)-needed))

    def config(*cmd):
        return subprocess.check_output([lake,"env",*cmd],cwd=project,text=True).strip()
    lean = Path(config("which","lean"))
    checker = lean.with_name("leanchecker")
    print(subprocess.check_output([lean,"--version"],text=True).strip(),flush=True)
    raw = config("printenv","LEAN_PATH")
    # No output directory from a previous build of this project is an input.
    paths = [(project/p).resolve() for p in raw.split(os.pathsep) if p]
    paths = [str(p) for p in paths if p != (project/".lake/build/lib/lean").resolve()]
    with TemporaryDirectory(prefix="rank-proof-") as temp, ThreadPoolExecutor(max_workers=3) as threads:
        env = {**os.environ, "LEAN_PATH":os.pathsep.join([temp,*paths])}
        def check(name):
            target = Path(temp)/(name+".olean")
            return name,subprocess.run([lean,"-DwarningAsError=true","-Dpp.fullNames=true","-o",str(target),
                                        local[name].name],cwd=sources,env=env,text=True,stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
        done = set()
        while len(done)<len(local):
            ready = sorted(t for t in local if t not in done and edges[t]<=done)
            if not ready:
                raise RuntimeError("cyclic dependencies")
            for name,p in threads.map(check,ready):
                print("Checking",name,flush=True)
                print(p.stdout,end="",flush=True)
                p.check_returncode()
                if "sorryAx" in p.stdout or "warning:" in p.stdout:
                    raise RuntimeError(name)
                for axioms in re.findall(r"depends on axioms: \[([^\]]*)\]",p.stdout):
                    if set(axioms.split(", "))-allowed:
                        raise RuntimeError((name,axioms))
                if name=="ClusterRank":
                    for theorem in expected:
                        if "'"+theorem+"' depends on axioms:" not in p.stdout:
                            raise RuntimeError(("missing axiom report",theorem))
                done.add(name)
        print("All local sources compiled with warnings fatal.",flush=True)
        mods = sorted(local)
        for at in range(0,len(mods),2):
            part=mods[at:at+2]
            log=subprocess.check_output([checker,"-v",*part],cwd=project,env=env,text=True,
                                        stderr=subprocess.STDOUT)
            if any("replaying "+m not in log for m in part):
                raise RuntimeError(log)
            print(log.strip(),flush=True)
        print("Kernel replay complete for",len(mods),"local modules. Package dependencies from cache.")

if __name__=="__main__":
    run()
