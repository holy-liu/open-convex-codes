"""Compile a finite seeded quadrant specification into conditions on exact words.

This program never asks whether the tiling exists.  It requires Python 3.10+.
Sign pairs are indexed by primitive integral projective rows.  All generated
rules are finite and their interpretation for explicit lists is in accepts().
"""
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product, permutations
from math import gcd, lcm
import json, sys
from pathlib import Path

I=range(4)
E=X,Y,W,Z=tuple(tuple(int(i==j) for j in I) for i in I)
B=(2,100,1,0)
NAMES='0xyw'
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def add(u,v,k=1): return tuple(x+k*y for x,y in zip(u,v))
def mul(k,u): return tuple(k*x for x in u)
def prim(v):
    k=lcm(*(t.denominator for t in v))
    v=tuple(int(k*t) for t in v)
    h=gcd(*v)
    assert h>0
    v=tuple(x//h for x in v)
    return v if next(x for x in v if x)>0 else mul(-1,v)
def det(A):
    if len(A)==1: return A[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]]) for i,x in enumerate(A[0]))
def minor(A,k):
    for cols in combinations(I,k):
        D=[[r[i]for i in cols]for r in A]
        if det(D): return cols,D
def independent(*A):return minor(A,len(A)) is not None
def coefficients(u,v,r):
    (i,j),A=minor([u,v],2)
    h=det(A)
    a=Q(r[i]*v[j]-r[j]*v[i],h)
    b=Q(u[i]*r[j]-u[j]*r[i],h)
    assert add(mul(a,u),mul(b,v))==r
    return a,b
def angcmp(a,b):
    half=lambda v:(v[1]<0 or v[1]==0 and v[0]<0)
    if half(a)!=half(b):return 1 if half(a)else -1
    d=a[0]*b[1]-a[1]*b[0]
    return (d<0)-(d>0)
def patterns(rows):
    uv=[coefficients(*rows[:2],h) for h in rows]
    rays=sorted([(s*b,-s*a) for a,b in uv for s in (1,-1)],key=cmp_to_key(angcmp))
    vals=lambda v:tuple((x>0)-(x<0)for x in (dot(v,f)for f in uv))
    ch=[add(v,w)for v,w in zip(rays,rays[1:]+rays[:1])]
    return list(map(vals,rays))+[(0,)*6],[(vals(c),c)for c in ch]
def witness(A,b):
    cols,M=minor(A,len(A))
    u=[Q(0)]*4
    for j,i in enumerate(cols):
        u[i]=Q(det([r[:j]+[v]+r[j+1:]for r,v in zip(M,b)]),det(M))
    assert [dot(a,u) for a in A]==list(b)
    return tuple(u)
def unit(v):
    d=lcm(*(x.denominator for x in v))
    z=tuple(int(d*x)for x in v)
    return tuple(x//gcd(*z) for x in z)

class Frame:
    def __init__(self):
        self.known=set(E)
        self.intersections=[]
        self.pencils=[]
        self.boot=[]
        for a,b in combinations(E,2): self.bootstrap(a,b,add(a,b))
        for i,j,k in [(1,2,3),(2,1,3),(3,1,2)]:
            self.bootstrap(add(X,E[i]),add(E[j],E[k]),(1,1,1,1))
    def pencil(self,rows):
        rows=list(map(prim,rows))
        assert len(set(rows))==len(rows) and 2<=len(rows)<=6
        k=1
        while len(rows)<6:
            t=prim(add(rows[0],rows[1],k))
            if t not in rows:rows.append(t)
            k+=1
        if not any(set(rows)==set(p)for p in self.pencils):self.pencils.append(rows)
    def bootstrap(self,a,b,c):
        assert a in self.known and b in self.known
        self.pencil([a,b,c])
        self.known.add(c)
        self.boot.append((a,b,c))
    def cross(self,h,u,v,r,s):
        h,u,v,r,s=map(prim,(h,u,v,r,s))
        if h in self.known:return
        assert {u,v,r,s}<=self.known
        assert independent(u,v,r) or independent(u,v,s)
        for a,b in [(u,v),(r,s)]:
            assert independent(a,b) and not independent(a,b,h)
            self.pencil([a,b,h])
        self.known.add(h)
        self.intersections.append((h,u,v,r,s))
    def axis(self,k,i,n):
        # e_k + n e_i.  Build two summands on perpendicular axes,
        # then project along the diagonal of slope -1.
        h=add(E[k],E[i],n)
        if prim(h) in self.known:return h
        j=next(a for a in I if a not in (k,i))
        if n==-1:
            self.cross(h,E[k],E[i],add(E[k],E[j]),add(E[i],E[j]))
            return h
        a=n//2
        u=self.axis(k,i,a)
        v=self.axis(k,j,n-a)
        q=add(u,E[j],n-a)
        self.cross(q,u,E[j],v,E[i])
        diag=add(E[i],E[j],-1)
        self.cross(diag,E[i],E[j],add(E[i],E[k]),add(E[j],E[k]))
        self.cross(h,E[k],E[i],q,diag)
        return h
    def make(self,h):
        h=prim(h)
        if h in self.known:return
        k=next(a for a in I if abs(h[a])==1)
        h=mul(h[k],h)
        V=[i for i in I if i!=k and h[i]]
        P=[self.axis(k,i,h[i])for i in V]
        if len(P)==1:return
        i,j=V[:2]
        q=add(P[0],E[j],h[j])
        self.cross(q,P[0],E[j],P[1],E[i])
        if len(P)==2:return
        diag=add(q,E[k],-1)
        self.cross(diag,q,E[k],E[i],E[j])
        self.cross(h,q,E[V[2]],P[2],diag)
    def chart(self):
        for k in range(2,5000):
            g=(k,k*k,k**3,1)
            if all(independent(*p[:2],g) for p in self.pencils):return g
        raise ArithmeticError("fixed chart search bound exceeded")

def local(i):
    if i==0:return Z,W,add(X,W,-2),add(Y,W,-100)
    b=[X,Y,W]
    b[i-1]=add(b[i-1],Z)
    x,y,w=b
    return mul(-1,Z),w,add(x,w,-2),add(y,w,-100)

def program(n):
    # (from, coordinate increment, change in z, to)
    paths=[('G','y',(2,0,1,0),'shift'),('shift','x',W,'G')]
    for k in [2,3]:
        paths += [('E','x',mul(k-1,X),f'back{k}'),
                  (f'back{k}','w',mul(k*k-1,W),'E')]
        for a in range(n):
            paths += [(f'C{a}','y',mul(k*k-1,Y),f'mid{k}.{a}'),
                      (f'mid{k}.{a}','x',mul(k-1,X),f'P{k}.{a}')]
    return paths
def frame(paths):
    f=Frame()
    forms=[add(X,W,-1),add(Y,W,-1),add(add(Y,W),X,-2)]
    forms.extend(add(Z,l,-1) for _,_,l,_ in paths)
    for i in I:
        t,s,r,q=local(i)
        forms.extend((t,s,r,q))
        f.pencil([r,s]+[add(s,r,-k) for k in range(1,5)])
    for h in forms:f.make(h)
    return f

def stateID(a,i='0'):return a+'@'+i
def make_case(data):
    n=data['size']
    assert type(n)==int and n>0
    R={k:set(map(tuple,data[str(k)])) for k in (2,3)}
    init=set(data['origin']);J=set(data['finite'])
    assert init|J<=set(range(n)) and all(a in range(n)and b in range(n)
        for edges in R.values()for a,b in edges)
    # The color of indices outside 2^i 3^j may use the spare
    # or a separately supplied extension satisfying the two shifts.
    paths=program(n)
    states=sorted(set(t for a,_,_,b in paths for t in [a,b]))
    f=frame(paths)
    g=f.chart()
    rows=sorted({h for p in f.pencils for h in p})
    names=['D','H']+[stateID(a,i)for a in states for i in NAMES]
    for i in range(len(rows)):names.extend([f's{i}+',f's{i}-'])
    number={a:j+1 for j,a in enumerate(names)}
    def sig(h,s=1):
        r=prim(h);i=rows.index(r)
        return number[f's{i}'+('+' if dot(r,h)*s>0 else '-')]
    def zero(h):return [-sig(h),-sig(h,-1)]
    def A(a,i='0'):return number[stateID(a,i)]
    D,H=number['D'],number['H']
    cnf=[[D,-i]for i in range(2,len(names)+1)]
    def rule(X,Y):
        cnf.append([-D]+[-i for i in X]+list(Y))
    def require(w,v):
        u=unit(v)
        assert dot(g,u)>0
        assert 0 not in w
        witnesses.append(([D]+list(w),u))
    def signed(rows,p):
        return [sig(u,l)for u,l in zip(rows,p)]
    pencils=[]
    witnesses=[]
    for row in rows:rule([sig(row),sig(row,-1)],[])
    for p in f.pencils:
        rays,ch=patterns(p)
        ps=[v for v,_ in ch]
        assert len(set(ps+rays))==25
        pencils.append(([(sig(h),sig(h,-1))for h in p],ps+rays))
        for h,c in ch:
            require(signed(p,h),witness(p[:2]+[g],[*c,1]))
    for signs in product((-1,1),repeat=4):
        if max(signs)<0:continue
        require(signed(E,signs),[Q(t*(4 if t==1 else 1),u)for t,u in zip(signs,g)])
    for i in I:
        t,s,r,q=local(i)
        p=[r,s]+[add(s,r,-k) for k in range(1,5)]
        _,ch=patterns(p)
        a=Z if i==0 else add(E[i-1],Z,-1)
        for sign in (1,-1):
            for h,(rv,sv) in ch:
                u=witness([t,s,r,q],[1,sv,rv,sign])
                if dot(g,u)<=0:u=add(u,a,1-dot(g,u))
                require([sig(t),sig(q,sign)]+signed(p,h),u)
        for v in states:rule([sig(t),sig(s),*zero(r),*zero(q)],[A(v,NAMES[i])])
    for src,i,L,dst in paths:
        rule([A(src),*zero(add(Z,L,-1))],[A(dst,i)])
        rule([A(dst,i),*zero(Z)],[A(dst)])
    seed=[add(X,W,-1),add(Y,W,-1),Z]
    for sx,sy,sz in product((-1,1),repeat=3):
        require([A('G'),sig(W),*signed(seed,[sx,sy,sz])],
            [10000+sx,10000+sy,10000,sz])
    rule([A('E')],[sig(add(add(Y,W),X,-2))])
    guard=[*zero(Z),A('G'),-A('E')]
    colors=[A(f'C{i}') for i in range(n)]
    rule(guard,colors)
    for i,j in combinations(colors,2):rule(guard+[i,j],[])
    rule(guard+zero(seed[0])+zero(seed[1]),[colors[a]for a in sorted(init)])
    for k in [2,3]:
        for i,j in product(range(n),repeat=2):
            if (i,j)not in R[k]:rule(guard+[A(f'P{k}.{i}'),colors[j]],[])
    rule(zero(X)+zero(W)+zero(Z),[H])
    for i in sorted(J):rule(guard+[H,colors[i]],[])
    return dict(instance=data,names=names,chart=g,rows=rows,boot=f.boot,
        intersections=f.intersections,pencils=pencils,clauses=cnf,witnesses=witnesses)

def accepts(spec,code):
    # code is an explicit iterable of words, using positive one-based IDs.
    words=set(map(frozenset,code))
    if frozenset()not in words:return False
    for w in words:
        if not w<=set(range(1,len(spec['names'])+1)):return False
        if any(not any((abs(i)in w)==(i>0)for i in clause) for clause in spec['clauses']):return False
        if 1 in w:
            for rows,allowed in spec['pencils']:
                if tuple(int(p in w)-int(q in w)for p,q in rows)not in map(tuple,allowed):return False
    return all(any(set(m)<=w for w in words)for m,_ in spec['witnesses'])

if __name__=='__main__':
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('flip.json')
    spec=make_case(json.loads(source.read_bytes()))
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(spec,separators=(',',':')),encoding='utf8')
    print({k:len(v) for k,v in spec.items()if k not in ['instance','chart']})
    print('Chart',spec['chart'])
