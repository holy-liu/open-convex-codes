"""Independent finite checks of the alternating example and the compiler."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import gcd
from flip_model import Model,a,G,E,color,dot
from compile_spec import make_case,accepts
ROOT=Path(__file__).resolve().parent
def read(f):return json.loads((ROOT/f).read_bytes())
def rank(A):
    m=[[Q(v)for v in r]for r in A]
    p=0
    for c in range(4):
        j=next((j for j in range(p,len(m))if m[j][c]),None)
        if j is None:continue
        m[j],m[p]=m[p],m[j]
        for i in range(p+1,len(m)):
            f=m[i][c]/m[p][c]
            m[i]=[x-f*y for x,y in zip(m[i],m[p])]
        p+=1
    return p
def structural(s):
    rows=list(map(tuple,s['rows']));g=s['chart']
    assert len(set(rows))==len(rows)
    assert all(gcd(*r)==1 and next(v for v in r if v)>0 for r in rows)
    assert min(g[:3])>g[3]>0
    lookup={}
    ids={name:i+1 for i,name in enumerate(s['names'])}
    assert len(ids)==len(s['names'])
    for i,r in enumerate(rows):
        lookup[ids[f's{i}+']]=r
        lookup[ids[f's{i}-']]=tuple(-v for v in r)
    ordered=[set(L)for L,_ in s['witnesses']]
    def has(required):return any(required<=w for w in ordered)
    pencils=[]
    for pairs,allowed in s['pencils']:
        p=[lookup[i]for i,_ in pairs]
        assert len(set(p))==6 and rank(p)==2 and rank(p+[g])==3
        assert all(all(a==-b for a,b in zip(lookup[i],lookup[j]))for i,j in pairs)
        # Compute the twelve rays from restrictions to two free coordinates.
        u,v=next((u,v)for u,v in combinations(range(4),2)if p[0][u]*p[1][v]!=p[0][v]*p[1][u])
        allsigns={(0,)*6}
        for i in range(6):
            for d in (-1,1):
                h=tuple(d*(r[u]*p[i][v]-r[v]*p[i][u])for r in p)
                ray=tuple((q>0)-(q<0)for q in h)
                assert ray.count(0)==1 and ray[i]==0
                allsigns.add(ray)
                for t in (-1,1):
                    chamber=ray[:i]+(t,)+ray[i+1:]
                    allsigns.add(chamber)
                    assert has({pair[x<0]for pair,x in zip(pairs,chamber)})
        assert len(allsigns)==25 and allsigns==set(map(tuple,allowed))
        pencils.append(set(p))
    def belongs(group):return any(set(group)<=P for P in pencils)
    unit=[tuple(int(i==j)for i in range(4))for j in range(4)]
    known=set(unit)
    expected=[]
    for i,j in combinations(range(4),2):
        expected.append((unit[i],unit[j],tuple(int(t in (i,j))for t in range(4))))
    for i in [1,2,3]:
        u=tuple(int(t in (0,i))for t in range(4))
        expected.append((u,tuple(1-x for x in u),(1,1,1,1)))
    assert expected==[tuple(map(tuple,q))for q in s['boot']]
    for u,v,r in expected:
        assert u in known and v in known and belongs([u,v,r])
        known.add(r)
    for h,u,v,r,t in s['intersections']:
        h,u,v,r,t=map(tuple,(h,u,v,r,t))
        assert h not in known and {u,v,r,t}<=known
        assert belongs([h,u,v])and belongs([h,r,t])
        assert rank([u,v,r,t])==3 and rank([u,v])==rank([r,t])==2
        known.add(h)
    for h in product((-1,1),repeat=4):
        if max(h)==1:assert has({ids['s%d%s'%(rows.index(r),'+'if x>0 else '-')] for r,x in zip(unit,h)})
    # The only rows used in the actual clauses must be calibrated.
    used=set()
    for rule in s['clauses']:
        if len(rule)<=2 or (len(rule)==3 and all(x<0 for x in rule)
            and abs(rule[1])in lookup and abs(rule[2])in lookup
            and dot(lookup[abs(rule[1])],lookup[abs(rule[2])])<0):continue
        for literal in rule:
            i=abs(literal)
            if i in lookup:
                h=lookup[i]
                if next(v for v in h if v)<0:h=tuple(-x for x in h)
                used.add(h)
    assert used<=known
    print('PASS. Exact rank and sign tests for',len(pencils),'pencils and',len(known),'calibrated rows.')
def main():
    if not __debug__:raise RuntimeError('Run without -O')
    s=read('flip_spec.json')
    assert s==json.loads(json.dumps(make_case(read('flip.json'))))
    structural(s)
    m=Model(s)
    print('Labels',len(m.ids),'chart',m.g,'cube radius',m.r)
    table={frozenset()}
    for mask,p in s['witnesses']:
        v=m.word(p)
        assert set(mask)<=v,(p,set(mask)-v)
        table.add(v)
    print('PASS.',len(s['witnesses']),'strict sign and seed witnesses with integer representatives.',flush=True)
    assert accepts(s,table)
    print('PASS. Witness words and the empty word satisfy the finite conditions.')
    assert not accepts(s,[frozenset()])
    x,y,w,z=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    stateids={i:{j for j,_,r in m.states if r==i}for i in '0xyw'}
    for i,h in zip('0xyw',[z,(1,0,0,-1),(0,1,0,-1),(0,0,1,-1)]):
        for scale in (1,3,8,1000,10**9):
            p=[v*scale+u for v,u in zip(h,(2,100,1,0))]
            assert stateids[i]<=m.word(p)
    print('PASS. Common approach rays for all four centers.')
    N=0
    for t in [1,2,3,4,5,6,8,9,10,24,25,64,243,10000,2**100*3**37]:
        for u in [Q(-1,20),Q(-1,100),Q(-1,10**5),Q(0),Q(1,10**5),Q(1,100),Q(1,20)]:
            for v in [Q(-1,100),Q(-1,1000),Q(0),Q(1,100)]:
                T=t+u;V=T*T+v
                if not G(T,V) or E(T,V):continue
                active=[i for i in range(3)if color(i,T,V)]
                assert active==[a(t)]
                for k in (2,3):
                    for j in range(3):
                        if color(j,T/k,V/(k*k)):assert [j,a(t)] in s['instance'][str(k)]
                N+=1
    print('PASS.',N,'additional exact tile and boundary probes.')
    print('These finite checks do not assert realizability of the witness sublist.')
    print('The proof for all real points and all dimensions is in the manuscript.')
if __name__=='__main__':main()
