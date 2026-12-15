"""Exact finite checks. Build the C++ verifier in a disposable directory."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
prior=here.parent/'round102' if (here.parent/'round102').is_dir() else here/'initial'
def py(folder, filename, *args):
    return subprocess.check_output([sys.executable,'-B',filename,*args],cwd=folder)
def check(file,actual):
    expected=file.read_bytes()
    if expected.rstrip(b'\n')!=actual.rstrip(b'\n'):
        raise ValueError(str(file)+' differs')
    print('OK',file.name,sha256(expected).hexdigest(),flush=True)
if not __debug__:
    raise RuntimeError('Please keep assertions enabled.')
if __name__=='__main__':
    from sympy import __version__
    print('Python',sys.version.split()[0],'SymPy',__version__,flush=True)
    folder=(here.parent/'round103' if (here.parent/'round103').is_dir() else here)/'circular'
    check(folder/'sharp.log',py(folder,'check_sharp.py'))
    with TemporaryDirectory(prefix='circular-spectra-') as tmp:
        exe=Path(tmp)/'audit_masks'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra','-Werror',
                        str(folder/'audit_masks.cpp'),'-o',str(exe)],check=True)
        check(folder/'masks.log',subprocess.check_output([str(exe),'9']))
    check(prior/'monolith/tree.log',py(prior/'monolith','check_tree.py'))
    older=prior/'circular'
    check(older/'orders.log',py(older,'check_orders.py'))
    check(older/'lifts.log',py(older,'check_lifts.py'))
    combined=bytearray()
    for fn in ['check_circular_spectra_su.py','check_circular_all_alphabets_su.py',
               'round17_radical_check.py','round17_two_blocks_check.py']:
        combined.extend(fn.encode()+b'\n'+py(older,fn)+b'\n')
    check(older/'earlier.log',bytes(combined))
    for folder,script,log in [
        ('algebra','edges','edges'),('algebra','graph','graph'),('algebra','depth','depth'),
        ('algebra','heights','heights'),('algebra','amplify_test','amplify_fast'),
        ('design','short','short'),('design','examples','examples'),
        ('convex','check_intervals','intervals')]:
        args=['direct'] if script=='amplify_test' else []
        check(here/folder/(log+'.log'),py(here/folder,script+'.py',*args))
    print('OK: 17 finite replays matched.')
