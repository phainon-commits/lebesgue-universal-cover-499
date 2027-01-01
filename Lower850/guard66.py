"""Require an active research guard on Windows or bounded resources on Linux."""

import ctypes as ct
import os
from pathlib import Path
import re


def need(condition, detail):
    if not condition:
        raise ValueError(detail)


def guarded_job():
    if os.name != 'nt':
        return False
    api = ct.WinDLL('kernel32',use_last_error=True)
    api.GetCurrentProcess.restype = ct.c_void_p
    api.IsProcessInJob.argtypes = [ct.c_void_p,ct.c_void_p,ct.POINTER(ct.c_int)]
    api.IsProcessInJob.restype = ct.c_int
    member = ct.c_int()
    if not api.IsProcessInJob(api.GetCurrentProcess(),None,ct.byref(member)):
        raise ct.WinError(ct.get_last_error())
    return bool(member.value)


# Linux edition. The pre-existing Windows checks below still apply on Windows.
def linux_path():
    import sys
    import resource
    need(sys.platform=='linux','requires Linux or guarded Windows')
    for item,bound in [(resource.RLIMIT_AS,3*1024**3),(resource.RLIMIT_CPU,14400)]:
        lo,hi=resource.getrlimit(item)
        need(0 < lo <= hi <= bound,'run the Linux launcher to set resource limits')
    path=Path(os.environ.get('RESEARCH_GUARD_STOP_FILE',''))
    need(path.is_absolute() and path.resolve()==path and path.parent.is_dir()
         and Path(__file__).resolve().is_relative_to(path.parent)
         and re.fullmatch(r'research_guard-stop-[0-9a-f]{32}\.signal',path.name),
         'no valid Linux stop file location')
    for name in ('TMP','TEMP','TMPDIR'):
        tmp=Path(os.environ.get(name,''))
        need(tmp.is_absolute() and tmp.is_dir() and tmp.resolve().is_relative_to(path.parent),
             'temporary directory must be inside the replay package')
    return path


def guard_path():
    if os.name != "nt": return linux_path()
    raw = os.environ.get('RESEARCH_GUARD_STOP_FILE','')
    path = Path(raw)
    need(path.is_absolute() and path.drive.upper()=='E:' and path.resolve()==path
         and path.parent.is_dir() and re.fullmatch(r'research_guard-stop-[0-9a-f]{32}\.signal',path.name),
         'start this verification through research_guard.py on E:')
    return path


def require_guard():
    path = guard_path()
    if os.name != 'nt':
        if path.exists(): raise SystemExit(75)
        return path
    need(guarded_job(),'the verifier is outside a guarded Windows Job')
    if path.exists():
        raise SystemExit(75)
    for name in ('TMP','TEMP','TMPDIR'):
        temporary = Path(os.environ.get(name,''))
        need(temporary.is_absolute() and temporary.resolve().drive.upper()=='E:' and temporary.is_dir(),
             'the guard must supply temporary storage on E:')
    return path


def stop():
    if guard_path().exists():
        raise SystemExit(75)
