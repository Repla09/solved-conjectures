# Checks the key step of Theorem 1 in PROOF.md: every allowed even y has weight at least 1.
# Usage: python3 check_weights.py N SECONDS   (N above 160000000)
# For each sampled y it assumes the worst case, a superset of any real set X: every boundary number
# that does not conflict with y reserves its target.
import sys,random,time
from math import log
N=int(sys.argv[1]);secs=float(sys.argv[2]);random.seed(N);t0=time.time()
small=[p for p in range(3,2000,2) if all(p%q for q in range(3,int(p**.5)+1,2))]
def isp(n):
    if n<2 or n%2==0: return n==2
    for p in small[:12]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def rho(n):
    from math import gcd
    while True:
        c=random.randrange(1,n);x=y=random.randrange(n);d=1
        while d==1:
            x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;d=gcd(x-y,n)
        if d!=n:return d
def fac(n):
    f={}
    for p in small:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
    st=[n] if n>1 else []
    while st:
        k=st.pop()
        if isp(k):f[k]=f.get(k,0)+1
        else:d=rho(k);st+=[d,k//d]
    return f
part=lambda y:y&-y
ok=lambda y:(u:=part(y))**10<=y and y//u>1
conf=lambda a,b:a!=b and max(a,b)%abs(a-b)==0
def reservers(t):
    v=2
    while v**10<=N:
        if t%(v-1)==0:
            n=t//(v-1);z=v*n
            if n%2 and n>1 and z<=N<z+n and ok(z): yield z,n
        v*=2
multi=0
def weight(y):
    global multi
    u=part(y);m=y//u;f=fac(m);w=0
    if y+m>N: w=1 if isp(m) else .32
    for p,e in f.items():
        for j in range(1,e+1):
            d=p**j
            for t in(y-d,y+d):
                if t>N:continue
                R=0;r=list(reservers(t))
                if len(r)>1:multi+=1
                for z,n in r:
                    if z==y or not conf(z,y):R=max(R,1 if isp(n) else .32)
                w+=(1-R)*log(p)/log(t)
    return w
U=2
while (2*U)**10<=N:U*=2
def samples():
    while True:
        u=2**random.randint(1,U.bit_length()-1)
        k=random.random()
        top=N//u
        if k<.25: m=random.randint(3,top)                         # anywhere
        elif k<.5: m=random.randint(N//(u+1),top)                  # boundary
        elif k<.65: m=top-random.randint(0,60)                     # at the very edge
        elif k<.85:                                                # prime powers and p^e*small
            p=random.choice(small[:200]);m=p
            while m*p<=top:m*=p
            m*=max(1,top//m-random.randint(0,1))
        else:                                                      # beside a prime reservation
            v=2**random.randint(1,U.bit_length()-1);n=random.randint(N//(v+1)+1,N//v)|1
            while not isp(n):n+=2
            if v>2:
                q=random.choice(list(fac(v-1)));yield (v-1)*n+random.choice((q,-q))
            continue
        m-=1-m%2
        yield u*m
n=0;lo=(9,);
for y in samples():
    if time.time()-t0>secs:break
    if not(0<y<=N and y%2==0 and ok(y)):continue
    n+=1;lo=min(lo,(weight(y),y))
y=lo[1];print(f'N={N} tested {n} smallest weight {lo[0]:.4f} at y={y} = {part(y)}*{fac(y//part(y))} double reservations {multi}',flush=True)
