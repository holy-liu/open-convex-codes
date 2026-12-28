"""Source model for the alternating instance, with exact rational input.

Coordinates are a homogeneous vector P=(x,y,w,z) giving the chart point P/g(P).
The code is the image of the predicates on all REAL points with g(P)=1,
together with the empty word. Rational input is for independent evaluation.
"""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from math import floor
import json

@cache
def a(n):
    assert n>0
    b=0
    while n%2==0:n//=2;b^=1
    while n%3==0:n//=3
    return b if n==1 else 2

def G(t,v):
    if t<=Q(1,2):return False
    n=floor(t)
    return v>(2*n+1)*t-n*(n+1)-Q(1,100)
def E(t,v):return t>0 and v>t*t
def color(j,t,v):
    if not G(t,v):return False
    if v>t*t+Q(1,10):return True
    if j==2:
        # Only 2^i 3^j cut the spare.  n>2t+1 is harmless since v>0.
        n=1
        while n<=2*t+1:
            m=n
            while m<=2*t+1:
                if v<=2*m*t-m*m+Q(1,10):return False
                m*=3
            n*=2
        return True
    # Every positive multiple of five has the spare symbol.
    # Thus a closest forbidden index is within five units of t.
    m=floor(t)
    return all(a(n)==j or v>2*n*t-n*n+Q(1,10) for n in range(max(1,m-5),m+6))
def state(name,x,y,w):
    if w<=0:return False
    t=Q(x,w);v=Q(y,w)
    if name=='G':return G(t,v)
    if name=='E':return E(t,v)
    if name=='shift':return G(t,v-2*t-1)
    if name.startswith('back'):return E(t/int(name[-1]),v)
    if name.startswith('C'):return color(int(name[1:]),t,v)
    first,j=name.split('.')
    k=int(first[-1])
    if first.startswith('mid'):return color(int(j),t,v/(k*k))
    assert first.startswith('P')
    return color(int(j),t/k,v/(k*k))
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]

class Model:
    def __init__(self,spec):
        self.spec=spec
        self.g=spec['chart']
        self.r=10+max(max(map(abs,p))//dot(p,self.g) for _,p in spec['witnesses'])
        self.ids={name:i for i,name in enumerate(spec['names'],1)}
        self.pairs=[(r,self.ids['s%d+'%i],self.ids['s%d-'%i]) for i,r in enumerate(spec['rows'])]
        self.states=[(i,*name.split('@'))for name,i in self.ids.items()if '@'in name]
    def word(self,p):
        if any(type(v)not in (int,Q)for v in p):raise TypeError('Use integer or Fraction coordinates')
        d=dot(self.g,p)
        if d<=0:raise ValueError('Positive chart representative required')
        if max(map(abs,p))>=self.r*d:return frozenset()
        x,y,w,z=p;u={self.ids['D']}
        if y>w:u.add(self.ids['H'])
        for r,i,j in self.pairs:
            h=dot(r,p)
            if h>0:u.add(i)
            if h<0:u.add(j)
        for i,name,a0 in self.states:
            if state(name,x+(a0=='x')*z,y+(a0=='y')*z,w+(a0=='w')*z):u.add(i)
        return frozenset(u)

if __name__=='__main__':
    import sys
    s=json.loads(Path(__file__).with_name('flip_spec.json').read_bytes())
    p=[Q(x) for x in sys.argv[1:]]
    if not p:p=[1,1,1,0]
    if len(p)!=4:raise ValueError('Pass x y w z')
    m=Model(s)
    u=m.word(p)
    print('chart',m.g,'open chart cube radius',m.r)
    print('word',sorted(u))
    print('states',[name for name,i in m.ids.items()if i in u and '@'in name])
