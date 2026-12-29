"""Run with lake env python3 -B verify.py from this directory after lake exe cache get."""
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess

ROOTS = ['PairConstant','RankBudget']
CLAIMS = ['Cerny195.Limit.rank_budget', 'Cerny195.Limit.block_cover', 'Cerny195.Limit.exact_reset', 'Cerny195.Limit.exact_blocks', 'Cerny195.Play.Joint.reset', 'Cerny195.Play.Joint.reach', 'Cerny195.Play.Extra.reach', 'Cerny195.Play.Joint.staircase', 'Cerny195.Play.cost_constant', 'Cerny195.Play.fractional_log', 'Cerny195.Binary.connected', 'Cerny195.Binary.lottery_cover', 'Cerny195.Binary.fixed_fail', 'Cerny195.Binary.growing_fail', 'Cerny195.Binary.risk_bound', 'Cerny195.Binary.Shape.gap', 'Cerny195.Limit.exact_size', 'Cerny195.Limit.attained', 'Cerny195.Limit.exact_endpoint', 'Cerny195.Limit.cost_mono', 'Cerny195.Limit.G_endpoint', 'Cerny195.Limit.G_log', 'Cerny195.Limit.G_fixed', 'Cerny195.Limit.G_growing', 'Cerny195.Limit.G_power', 'Cerny195.Limit.G_floor', 'Cerny195.Limit.G_ceil', 'Cerny195.Limit.G_half', 'Cerny195.Limit.G_below_half', 'Cerny195.Limit.exception_strong', 'Cerny195.Limit.exception_exact', 'Cerny195.Limit.pair_interval']
HERE = Path(__file__).resolve().parent
KNOWN = {'propext', 'Classical.choice', 'Quot.sound'}

def execute(arguments, env, source=None):
    job = subprocess.run(arguments, cwd=HERE, env=env, text=True, input=source,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if job.returncode:
        print(job.stdout, flush=True)
        job.check_returncode()
    if 'sorryAx' in job.stdout or 'warning:' in job.stdout:
        raise RuntimeError(job.stdout)
    for found in re.findall(r'depends on axioms: \[([^\]]*)\]', job.stdout):
        if not set(found.split(', ')) <= KNOWN:
            raise RuntimeError(found)
    return job.stdout

def main():
    local = {p.stem:p for p in sorted(HERE.glob('*.lean'))}
    dependencies = {}
    for name, path in local.items():
        if not re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*', name):
            raise ValueError(name)
        imports = re.findall(r'^(?:public )?(?:meta )?import (\S+)', path.read_text(encoding='utf-8'), re.M)
        for imp in imports:
            if imp not in local and imp.split('.')[0] not in {'Mathlib','Std','Init','Lean'}:
                raise RuntimeError('Missing dependency ' + imp)
        dependencies[name] = [imp for imp in imports if imp in local]
    order = list(TopologicalSorter(dependencies).static_order())
    if len(order) != 264:
        raise RuntimeError('Unexpected source count')
    with TemporaryDirectory(prefix='checked-lean-') as build:
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=build+os.pathsep+os.environ['LEAN_PATH'])
        lean = ['lean', '-j1', '-DwarningAsError=true']
        print(execute(['lean','--version'],env),end='')
        for name in order:
            p = local[name]
            print(hashlib.sha256(p.read_bytes()).hexdigest(), p.name, flush=True)
            execute([*lean,'-o',str(Path(build) / (name+'.olean')), p.name],env)
        diagnostics = ''.join('import '+m+'\n' for m in ROOTS)
        diagnostics += ''.join('#check '+n+'\n#print axioms '+n+'\n' for n in CLAIMS)
        result = execute([*lean,'--stdin'],env,diagnostics)
        print(result,flush=True)
        if not all(("'"+c+"' depends on axioms: [") in result or ("'"+c+"' does not depend on any axioms") in result for c in CLAIMS):
            raise RuntimeError('Missing axiom report')
        # Call the very same routine as the Lean 4.35 leanchecker executable.
        # Explicit module names avoid a filesystem search of all mathlib objects for each file.
        for i in range(0,len(order),10):
            batch = order[i:i+10]
            driver = ('import LeanChecker\n#eval do\n  for name in ['+
                      ','.join(chr(96)+m for m in batch)+'] do\n'+
                      '    replayFromImports name\n    IO.println s!"replayed {name}"\n')
            result = execute(['lean','-j1','--stdin'],env,driver)
            for name in batch:
                if 'replayed '+name not in result.splitlines():
                    raise RuntimeError('No replay for '+name)
            print(result,end='',flush=True)
    print('Kernel replay complete for', len(order), 'local modules.')

if __name__ == '__main__':
    main()
