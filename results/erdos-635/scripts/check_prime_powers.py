# Checks the map in Theorem 2 of PROOF.md for every N below 6000 and for N = 10^5 and 10^6.
from itertools import combinations
import time
t0=time.time(); M=6000; BIG=[10**5,10**6]
def ppow(L):
    s=[0]*(L+1); r=[False]*(L+1)
    for p in range(3,L+1,2):
        if not s[p]:
            for k in range(p,L+1,2*p): s[k]=s[k] or p
            q=p
            while q<=L: r[q]=True; q*=p
    return r
pp=ppow(max(BIG))
conf=lambda y,z: abs(y-z)>=2 and max(y,z)%abs(y-z)==0
def check(N):
    src=[]
    for a in range(1,N.bit_length()):
        src+=[(m<<a,m) for m in range(3,(N>>a)+1,2) if pp[m]]
    down={}
    for y,m in src: down.setdefault(y-m,[]).append(y)
    up={y for L in down.values() for y in L for z in L if z>y and not conf(y,z)}
    f={}
    for y,m in src:
        t=y+m if y in up else y-m
        if y==72 and N>=98: t=75
        if y==100: t=95
        assert 1<=t<=N and t%2 and abs(y-t)>=3 and y%abs(y-t)==0,(N,y,t)
        f.setdefault(t,[]).append(y)
    for L in f.values():
        for a,b in combinations(L,2): assert conf(a,b),(N,a,b)
    return len(up)
for N in range(1,M): check(N)
print('prime-power map valid for every N <',M,'and switches at',[(N,check(N)) for N in BIG],round(time.time()-t0,1),'s')
