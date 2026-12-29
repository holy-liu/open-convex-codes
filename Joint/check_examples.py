"""Regression checks for the recorded JSON data and numerical probes."""
import json
from itertools import combinations
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run this checker without Python optimization")
ROOT=Path(__file__).resolve().parent
z=[json.loads(s) for s in (ROOT/'QuickCode.log').read_text(encoding='utf8').splitlines()]
assert [(x['program'],x['budget']) for x in z] == [(0,0),(0,1),(11,0),(9369769,0),(9369769,4),(7,4)]
assert len(z)==6 and z[0]['code'] is None and z[3]['code'] is None
assert z[1]['code']==z[5]['code']=={'labels':3,'words':[[0,1],[0,2]]}
yes=z[2]['code']
assert yes==z[4]['code'] and yes['labels']==4
proper={tuple(s) for k in range(4) for s in combinations(range(4),k)}
assert len(yes['words'])==15 and {tuple(l) for l in yes['words']}==proper
assert yes['words']==[[i for i in range(4) if x>>(3-i)&1] for x in range(15)]
print('All six budgeted runs matched, including the exact row order, label bounds and the inconclusive cases.')
full=[json.loads(s) for s in (ROOT/'FullCode.log').read_text(encoding='utf8').splitlines()]
assert full==[{k:z[n][k] for k in ('program','code')} for n in (1,2,4,3)]
board=(ROOT/'ProbeBoard.log').read_text(encoding='utf8')
assert str((9**20*2**866).bit_length()-1) in board
assert 'Tile count, floor log2: 929' in board
assert 'Label count at row 4, floor log2: 943' in board
assert 'Small pivot test: true' in board
assert 'Active probes at (1,1,1), (0,0,0): true, false' in board
assert 'Local key set: [1, 2, 3]' in board
assert 'Numerical padding at B=2^1000 and j=5: 534' in board
print('Full interface and lightweight preview agree on all four shared outputs.')
