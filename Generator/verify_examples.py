import itertools, json, pathlib, math, functools
from pathlib import Path
root = Path(__file__).resolve().parent
lines = (root/'Smoke.log').read_text(encoding='utf-8-sig').splitlines()
data = list(map(json.loads,lines[:13]))
yes = {tuple(x) for n in range(4) for x in itertools.combinations(range(4), n)}
for item,ok in zip(data, [True,False,False,False,True,True,False,True,True,False]):
    assert item['labels']==(4 if ok else 3),item
    assert set(map(tuple,item['words']))==(yes if ok else {(0,1),(0,2)})
    if item['mode']=='graph': assert item['nonempty']==ok
    if item['mode']=='stage': assert item['status']==('undetermined' if ok else 'empty')
assert data[0]['pathPrefix']==[0,1,1,1,1]
assert data[10]['layer']==49**2+3
assert data[11]['words']==[[],[1,5],[0,2,4,6],[3,5,7]]
assert data[12]['words']==[[],[0,1]]
def pair(x,y):
    return y*y+x if x<y else x*x+x+y
def unpair(n):
    m=math.isqrt(n)
    a=n-m*m
    return (a,m) if a<m else (m,a-m)
@functools.lru_cache(None)
def ev(t,p,x):
    if x>=t: return None
    a,b=unpair(x)
    if p<4: return (0,x+1,a,b)[p]
    sub,op=divmod(p-4,4)
    l,r=unpair(sub)
    if op==0:
        u,v=ev(t,l,x),ev(t,r,x)
        if u!=None and v!=None: return pair(u,v)
    if op==1:
        if b==0: return ev(t,l,a)
        y=ev(t-1,p,pair(a,b-1))
        if y!=None: return ev(t,r,pair(a,pair(b-1,y)))
    if op==2:
        y=ev(t,r,x)
        if y!=None: return ev(t,l,y)
    if op==3:
        y=ev(t,sub,x)
        if y!=None: return b if y==0 else ev(t-1,p,pair(a,b+1))
def enc(s):
    return functools.reduce(lambda a,b:pair(b,a)+1,reversed(s),0)
def survives(i,t):
    return any(all(ev(t,i,enc(s[:k]))==None for k in range(t+1))
               for s in itertools.product(range(2),repeat=t))
trials=[s.split() for s in lines[13:] if s.strip()]
assert len(trials)==504
assert all((result=='true')==survives(int(i),int(t)) for i,t,result in trials)
print('PASS: 13 JSON outputs, 5 rejected arguments and 504 comparisons to an independent unpruned search.')
(root/'examples.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')

