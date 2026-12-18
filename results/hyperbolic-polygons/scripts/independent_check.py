"""Second check of PROOF.md, independent of verify.py.

Builds each polygon by reflecting the tile in the Poincare disk, then measures
every side and angle from the vertex positions. Needs mpmath.
"""
from mpmath import *
mp.dps=60
def mob(a,z): return (z-a)/(1-conj(a)*z)            # a -> 0
def imob(a,w): return (w+a)/(1+conj(a)*w)
def dist(p,q): return 2*atanh(abs(mob(p,q)))
def refl(p,q,z):                                     # reflect z in geodesic pq
    u=mob(p,q); u/=abs(u); return imob(p,u*u*conj(mob(p,z)))
def ang(a,p,b): return abs(arg(mob(p,b)/mob(p,a)))   # unsigned angle at p
x=2*atanh((2-sqrt(3))/tanh(mpf(1)/2))
def build(n):
    A=mpc(0); B=mpc(tanh(mpf(1)/2)); D=mpc(0,tanh(x/2))
    M=imob(B,mob(B,D)/abs(mob(B,D))*tanh(dist(B,D)/4)) # midpoint BD
    C=imob(M,-mob(M,A))
    # two chains from DA: left=[A,B..], right=[D,C..]; end tile corners (a,b | d,c), end edge b-c
    top,bot=[A,B],[D,C]; tile=(A,B,D,C); tiles=[(A,B,C,D)]
    for _ in range(n-4):
        a,b,d,c=tile; a2,d2=refl(b,c,a),refl(b,c,d)
        top.append(a2); bot.append(d2); tile=(b,a2,c,d2); tiles.append((b,a2,d2,c))
    poly=top+bot[::-1]
    out=[p for i,p in enumerate(poly) if abs(ang(poly[i-1],p,poly[(i+1)%len(poly)])-pi)>mpf(10)**-20]
    return out,tiles
if __name__=='__main__':
    for n in range(4,16):
        P,_=build(n); assert len(P)==n
        L=[dist(P[i],P[(i+1)%n]) for i in range(n)]; G=[degrees(ang(P[i-1],P[i],P[(i+1)%n])) for i in range(n)]
        nx=sum(abs(l-x)<1e-15 for l in L); no=sum(min(abs(l-1),abs(l-2))<1e-15 for l in L)
        assert nx==2 and no==n-2 and all(min(abs(g-k) for k in(60,90,120))<1e-12 for g in G)
        print(n,'transcendental',nx,'| integer sides',[int(nint(l)) if abs(l-nint(l))<1e-15 else 'x' for l in L],'| angles',[int(nint(g)) for g in G])
