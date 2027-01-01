"""Generate a private 7-slot copy of the same integer kernel. No other changes."""
from pathlib import Path
def kernel():
    data=Path('engine.c').read_bytes()
    src=data
    for a,b in [(b'#define D 24',b'#define D 28'),(b'#define M 6',b'#define M 7')]:
        if src.count(a)!=1:raise ValueError(a)
        src=src.replace(a,b)
    return src
if __name__=='__main__':
    Path('core7.h').write_bytes(kernel())
