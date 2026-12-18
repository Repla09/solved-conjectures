# Proofs

Distinct integers $x,y$ **conflict** if $|x-y|\ge 2$ and $|x-y|$ divides one of them, and hence both. A set is **admissible** if no two of its members conflict. $M_2(N)$ is the largest size of an admissible subset of $\lbrace 1,\dots,N\rbrace$, and $L=\lfloor\log_2 N\rfloor$.

Write an even number as $y=um$ with $u$ a power of two and $m$ odd. Call $u$ its **2-part** and $m$ its **odd part**.

The conjectured value is

```math
F(N)=\left\lceil \tfrac N2\right\rceil+\left\lceil \tfrac L2\right\rceil .
```

## 0. Lower bound and reduction

**Lower bound.** All odd numbers together with $2,8,32,\dots$ form an admissible set of size $F(N)$. Two odds differ by an even number, which divides no odd number. An odd number and a power of two differ by an odd number, whose only chance to divide the power is to be $1$. And $2^a<2^b$ conflict exactly when $b=a+1$.

**Reduction.** Let $A$ be admissible, and let $X$ be the set of its even members that are not powers of two. Let $\Gamma(X)$ be the set of odd $t\le N$ with $t=y\pm d$ for some $y\in X$ and some odd divisor $d\ge 3$ of $y$. Each such $t$ conflicts with $y$, so $A$ contains none of $\Gamma(X)$. The powers of two in $A$ have no two consecutive exponents among $1,\dots,L$, so there are at most $\lceil L/2\rceil$ of them. Therefore

```math
|A|\le \left\lceil \tfrac N2\right\rceil-|\Gamma(X)|+|X|+\left\lceil \tfrac L2\right\rceil ,
```

and $|A|\le F(N)$ follows from

```math
|\Gamma(X)|\ge |X|. \qquad (H)
```

One way to get (H) is a **map**: give each $y\in X$ a target $t(y)\in\Gamma(\lbrace y\rbrace)$ so that any two numbers with the same target conflict. Since $X$ has no conflicts, $t$ is injective on $X$.

## 1. Every $N\le 160{,}000{,}000$

[`scripts/construct.cpp`](scripts/construct.cpp) builds such a map on all even non-powers of two up to $N$, for each $N$ in turn, by inserting the next number and moving a few earlier ones when needed. It writes out every change. [`scripts/replay.cpp`](scripts/replay.cpp) shares no code with it. It reads the changes and checks after each insertion that every number has exactly one legal target and that numbers sharing a target conflict. So $M_2(N)=F(N)$ for every $N\le 160{,}000{,}000$.

## 2. Theorem 1: no large powers of two

**Theorem 1.** Let $A\subseteq\lbrace 1,\dots,N\rbrace$ be admissible, and suppose every even member $y$ that is not a power of two has 2-part $u\le y^{1/10}$. Then $|A|\le F(N)$.

By Section 1 we may take $N>160{,}000{,}000$. Put $U=N^{1/10}$ and $B=N/(2U)$. Then

```math
U>6,\quad \log_N(U+1)<0.11,\quad \frac{\log N}{\log(N/3)}<1.07,\quad B^2>N,\quad \frac{N}{U(2U+1)}>2U .
```

These hold at $N=160{,}000{,}000$ and stay true as $N$ grows. Let $X$ be as in the reduction, so $u\le U$ and $m\ge y^{9/10}$ for each $y=um\in X$. Below, $p$ is always an odd prime and $d=p^j$ with $j\ge1$ a prime power dividing $m$; call these $d$ the **steps** of $y$. Note $\sum_{p^j\mid m}\log p=\log m$.

**Reservations.** Call $y\in X$ a **boundary** number if $y+m>N$. Then $m>N/(u+1)\geq N/(U+1)$. It reserves a share $R$ of its target $t=y-m=(u-1)m$, where $R=1$ if $m$ is prime and $R=0.32$ otherwise. For a fixed $u$,

```math
N-\frac{2N}{u+1}<t\le N-\frac Nu .
```

For different $u$ these intervals are disjoint, and consecutive ones are separated by a gap of at least $N/(u(2u+1))>2U$. For the same $u$, the target determines $m$. So no target is reserved twice, and every reserved target exceeds $N/3$. Put $R(t)=0$ for all other odd $t$.

**Weights.** Besides its reservation, each $y\in X$ gives each odd number $t=y\pm d\le N$ the weight

```math
(1-R(t))\,\frac{\log p}{\log t}\qquad\text{for each step } d=p^j .
```

Fix $t$. A step $d$ occurring at $t$ divides $t$, and only one of $t-d,\ t+d$ can be in $X$: their difference $2d$ divides $t+d$ because $t/d$ is odd. So $t$ receives at most $R(t)+(1-R(t))\sum_{p^j\mid t}\log p/\log t=1$. All weight lands on $\Gamma(X)$. It remains to show that **every $y\in X$ gives out at least $1$**.

A boundary number with prime $m$ does so by its reservation alone.

**Loss to full reservations.** Suppose $t=y\pm d$ is fully reserved by another number $y'=vP$, with $P$ prime and $t=(v-1)P$. Here $P>N/(U+1)>U\ge v$. If $d$ is a power of $P$, then $d=P$ since $P^2>N$, and $y=t\pm P$ is $y'$ or $y'-2P$. The first is excluded and the second conflicts with $y'$. So $d$ divides $v-1$ and $d\le U$. All such $t$ lie within $U$ of $y$, hence in one interval above, so they share the same $v$. The total of $\log p$ over these losses, counting both signs, is at most $2\log(v-1)\le 2\log U$.

**Interior numbers** ($y+m\le N$). Both $y\pm d$ are in range for every step. Since $(y-d)(y+d)\le y^2$, the two reciprocals satisfy $1/\log(y-d)+1/\log(y+d)\ge 2/\log y$.

- If $y+m\le N/3$, nothing is reserved nearby, and the weight is at least $2\log m/\log y\ge 1.8$.
- Otherwise count $0.68$ of everything and subtract the full losses, which happen at $t>N/3$. The weight is at least $0.68\left(1.8-\frac{2\log U}{\log(N/3)}\right)\ge 0.68(1.8-0.214)>1$.

**Boundary numbers with composite $m$.** Put $h=N-y<m$ and $S=\log_N m>0.89$. We bound every $\log t$ by $\log N$.

*Large steps.* All steps $d>B$ are powers of one prime $p$, since $B^2>N$.

- (a) If $p\le U$, these steps have total $\log_N p$ at most $0.2$. If $p^i$ is the smallest and $p^k$ the largest, the total is $\log_N(p^k/p^{i-1})$, and $p^k/p^{i-1}<mp/B\le U^2$, using $m\le N/2$.
- (b) If $p>U$ and $d>\max(B,h)$, then $y-d$ is reserved by no other number. Suppose $y-d=(v-1)n$ is reserved by $vn$. Since $p>U\ge v$, $d$ divides $n$, while $n\le N-(y-d)=h+d<2d$. So $n=d$ and $vn=y$. In particular $y-d$ is reserved by $y$ itself, which happens only for $d=m$.

*Case $h<B$.* Use downward targets only. For $d\le B$ we have $N-(y-d)=h+d<2B=N/U$, so $y-d$ is above every reserved target and nothing is lost. For $d>B$ the loss is at most $0.2$ in case (a). In case (b) it is at most $0.32\log_N p$ at $d=m$, and then $m=p^e$ with $e\ge2$, so it is at most $0.16$. The total is at least $0.32+S-0.2>0.32+0.89-0.2>1$.

*Case $h\ge B$, and no step $d>h$ comes from a prime $p>U$.* The upward target is missing only for $d>h\ge B$, which costs at most $0.2$ by (a). The total is at least $0.32+0.68(2S-0.2-0.2)>1$.

*Case $h\ge B$, and some step $d>h$ comes from a prime $p>U$.* Then all steps $d>h$ are powers of $p$. Let $T$ be their total $\log_N p$. By (b) their downward targets give $T$, except possibly for a loss at $d=m$. The other steps have both targets in range and give at least $0.68(2(S-T)-0.2)$. Without a loss at $m$ the total is at least

```math
0.32+T+0.68\,(2(S-T)-0.2)=0.184+S+0.36(S-T)>1 .
```

If there is a loss at $m$, then $m=p^e$ with $e\ge2$, and $p^{e-1}\le (N/2)/p<B\le h$. So only $d=m$ exceeds $h$, and $T=S/e\le S/2$. The loss is $0.32\,T\le 0.36(S-T)$, and the total is still above $0.184+S>1$. $\blacksquare$

**The excluded numbers are rare.** An even $y\le N$ with 2-part above $y^{1/10}$ in a range $(x/2,x]$ is a multiple of a power of two above $(x/2)^{1/10}$. Summing over ranges gives $O(N^{9/10})$ numbers up to $N$. So the numbers allowed in Theorem 1 have density one among the evens.

## 3. Corollary: what a counterexample must contain

**Corollary.** If $A\subseteq\lbrace1,\dots,N\rbrace$ is admissible and $|A|>F(N)$, then $N>160{,}000{,}000$ and $A$ contains at least two even non-powers of two with 2-part above $y^{1/10}$.

**Proof.** Section 1 gives the first claim, and Theorem 1 gives at least one such number. Suppose $y=um$ is the only one. Let $X$ be the rest, with $b$ boundary numbers of prime odd part and $l$ others. The proof of Theorem 1 gives weight at least $1$ to the first kind and more than $1.01$ to the second, so $|\Gamma(X)|\ge b+1.01\,l$. Since (H) fails for $X\cup\lbrace y\rbrace$, we get $l=0$ and $\Gamma(X\cup\lbrace y\rbrace)$ is exactly the set of $b$ reserved targets $(v-1)P$.

If $y+m>N$, then $y-m$ lies in the interval of its own $u$. Those intervals are disjoint for all powers of two, so $y-m$ is a new target, a contradiction.

If $y+m\le N$, both $y-m=(v-1)P$ and $y+m$ are reserved. As $vP$ is a boundary number, $(y-m)+2P>N\ge (y-m)+2m$, so $m<P$ and $P\nmid m$. Thus $m$ divides $v-1$ and $m<U$. The two targets are less than $2U$ apart, so they lie in the same interval and $y+m=(v-1)P'$ with $P'$ prime. Then $2m=(v-1)(P'-P)$, so $v-1$ divides $m$. Hence $m=v-1$ and $P'=P+2$. Now $um=y=(v-1)P+m=m(P+1)$, so $P=u-1$ and $P'=u+1$. One of $u-1,u+1$ is divisible by $3$, but both are primes larger than $3$, a contradiction. $\blacksquare$

## 4. Theorem 2: odd parts that are prime powers

**Theorem 2.** Let $A\subseteq\lbrace 1,\dots,N\rbrace$ be admissible, and suppose the odd part of every even member is $1$ or a power of a single prime. Then $|A|\le F(N)$.

The primes and exponents may differ from member to member, and the 2-parts are arbitrary. This proof does not use the computer check.

Write $M(a)=2^a-1$ and $W(a)=2^a+1$. For $y=2^am$ put $D(y)=y-m=M(a)m$ and $V(y)=y+m=W(a)m$.

**The map.** Let $\mathcal S$ be the set of all $y=2^ap^e\le N$ with $a,e\ge1$ and $p$ an odd prime. Send $y$ to $D(y)$, unless some larger $z\in\mathcal S$ has $D(z)=D(y)$ and does not conflict with $y$. In that case **switch** $y$ to $V(y)$. Finally, send $72$ to $75$ if $N\ge98$, and send $100$ to $95$ if $N\ge100$.

*Switched targets fit.* Let $z=2^bn$ be as above. Then $z-y=n-m>0$, so $a>b$ and $n/m=M(a)/M(b)>2$. Hence $V(y)=y+m<y+(n-m)=z\le N$. Two unswitched numbers with the same target conflict by definition.

### Arithmetic

**Lemma A.** If $g\ge1$, $k\ge2$ and $R=M(gk)/M(g)$ is a prime power, then $k$ is prime and $g$ is a power of $k$ (possibly $1$), or $(k,g)=(2,3)$.

*Proof.* Let $R_j(X)=1+X+\dots+X^{j-1}$, so $R=R_k(2^g)$, a power of an odd prime $p$. If $w\equiv1\pmod p$ then $R_p(w)\equiv p\pmod{p^2}$.

Suppose $k=st$ with $s>1$ and $t$ prime, and put $X=2^g$. Then $R=R_s(X)R_t(X^s)$, and both factors are powers of $p$ above $1$. The first gives $X^s\equiv1\pmod p$, so $R_t(X^s)\equiv t\pmod p$ and $t=p$. Then $R_p(X^s)=p$, which is impossible since $X^s>1$. So $k$ is prime.

Suppose a prime $s\ne k$ divides $g$, and put $X=2^{g/s}$. Then $R_k(X)$ divides $R_k(X^s)=R$, with quotient $Q>1$ a power of $p$, and $X^k\equiv1\pmod p$. From $Q\,R_s(X)=R_s(X^k)\equiv s\pmod p$ we get $s=p$ and $Q=p=s$. But $Q$ is the average of the increasing numbers $X^{(s-1)i}$, $0\le i<k$, with weights $X^i$, so $Q\ge (X^s+1)/(X+1)\ge(2^s+1)/3\ge s$. Equality throughout needs $k=2$, $X=2$ and $s=3$, that is $(k,g)=(2,3)$. $\square$

**Lemma B.**
1. If $M(c)>1$ is a prime power, then $c$ is prime and $M(c)$ is prime.
2. For odd $a\ge3$, $W(a)$ is a prime power only for $a=3$.
3. Let $g=\gcd(a,c)$. Then $\gcd(M(a),M(c))=M(g)$. If $c/g$ is even then $\gcd(W(a),M(c))=W(g)$, and otherwise it is $1$.

*Proof.* (1) Lemma A with $g=1$ shows $c$ is prime. If $M(c)=p^h$ with $h$ even, it would be $1$ modulo $4$. If $h>1$ is odd, $2^c=p^h+1$ has the odd factor $(p^h+1)/(p+1)>1$. (2) $W(a)$ is divisible by $3$ and is $1$ modulo $8$, so it would be $3^h$ with $h$ even. Then $3^{h/2}\pm1$ are powers of two, so they are $2$ and $4$. (3) The first part is the Euclidean algorithm. A common divisor of $W(a)$ and $M(c)$ divides $M(\gcd(2a,c))$. If $c/g$ is odd this is $M(g)$, which divides $M(a)=W(a)-2$, so the divisor is $1$. If $c/g$ is even, it is $M(2g)=M(g)W(g)$, and the divisor is coprime to $M(g)$. Conversely $W(g)$ divides both, since $a/g$ is odd and $2g\mid c$. $\square$

### Which numbers switch

Let $y=2^am$ switch because of $z=2^bn$, so $M(a)m=M(b)n$ with $a>b$.

*Same prime.* Then $m\mid n$, so $M(b)\mid M(a)$ and $b\mid a$. Put $r=a/b$. If $r=2$, then $z-y=n-m=2^bm$ divides $y$, so they conflict and there is no switch. Otherwise Lemma A shows that $r$ is an odd prime and $b$ is a power of $r$, so $a$ is a power of $r$. The order of $2$ modulo $p$ divides $a$. If it were smaller it would divide $b$, so $n/m=R_r(2^b)\equiv r\pmod p$, hence $r=p$ and $R_r(2^b)=r$, which is false. So the order is exactly $a$.

*Different primes.* Then $m=M(b)/M(g)$ and $n=M(a)/M(g)$ with $g=\gcd(a,b)$. By Lemma A, $b/g$ and $a/g$ are primes, and they are different. So $g=1$, apart from the exceptional case $g=3$, $b=6$, $a=9$. There $m=9$, $n=73$ and $n-m=64$ divides $y$, so there is no switch. With $g=1$, Lemma B shows $m=M(b)$ and $n=M(a)$ are primes with $a,b$ prime. The pair $a=3$, $b=2$ gives $24$ and $28$, which conflict. So $a\ge5$, and the order of $2$ modulo $m$ is $b$.

In summary, if $y=2^ap^e$ switches, then $a\ge3$ is odd, and one of these holds:

- (i) $p^e=3$ and $a\ge5$ is prime;
- (ii) the order $s$ of $2$ modulo $p$ is odd, where $s=a$ for the same prime and $s=b<a$ with $a,b$ prime for different primes. Such a $p$ divides no $W(j)$, since $s\mid2j$ would give $s\mid j$.

### No bad collisions

**Two switched numbers** never share a target. If their primes differ, one of the primes has odd order and would divide some $W(j)$. If they agree and the order is odd, the power of $p$ in the target gives $m$ and then $a$. For $p=3$ both have $m=3$.

**A switched and an unswitched number.** Suppose $W(a)p^e=M(c)q^f$, where $2^ap^e$ is switched and $2^cq^f$ has its original target.

*Case (i).* Here $3\,W(a)=M(c)q^f$, so $c\le a$. As $a$ is prime, $\gcd(W(a),M(c))$ is $1$ or $3$, so $M(c)$ divides $9$ and is $1$ or $3$. Then $W(a)$ is a prime power, against Lemma B.

*Case (ii), $q=p$.* Since $p\nmid W(a)$, $M(c)=W(a)p^j$ with $j\ge0$. By Lemma B, $2a\mid c$. Now $W(c/2)$ divides $M(c)$ and is prime to $p$, so it divides $W(a)$ and $c=2a$. Then $p^j=M(a)$, so $j=1$ and $e=f+1$. The two numbers $2^ap^{f+1}$ and $2^{2a}p^f$ differ by $2^ap^f$, so they conflict.

*Case (ii), $q\ne p$.* Put $G=\gcd(W(a),M(c))$. Then $M(c)=Gp^e$ and $W(a)=Gq^f$.

- If $G=1$, Lemma B gives $a=3$. This is the same-prime case with $b=1$, so $p=7$, and $M(c)=7^e$ gives $c=3$, $e=1$. The numbers are $56$ and $72$ at the target $63$. The number $56$ switches only because of $98$, so $N\ge98$ and $72$ has been moved to $75$.
- If $G>1$, then $G=W(g)$ with $g=\gcd(a,c)$ and $c/g$ even. $W(c/2)$ divides $M(c)$ and is prime to $p$, so it divides $W(g)$. As $g\le c/2$, we get $g=c/2$ and $M(c/2)=p^e$. By Lemma B, $c/2$ is a prime equal to $s$, and it divides $a$. For different primes, $s=b$ and $a$ are distinct primes, a contradiction. For the same prime, $s=a$, so $W(a)=G$ and $q^f=1$, a contradiction.

**The targets $75$ and $95$.** The smallest switched target with $a\ge5$ is $33\cdot3=99$, and those with $a=3$ are $9\cdot7^e$. So neither is a switched target. The numbers with $D(y)=75$ are $80$ and $100$. The first conflicts with $72$, and the second has been moved to $95$. No number has $D(y)=95$.

So the map is valid on $\mathcal S$ for every $N$, and Theorem 2 follows from the reduction. $\blacksquare$

Consequently a counterexample must also have an even member divisible by two different odd primes. It need not be one of the two numbers in Section 3.

## What is missing

(H) for every conflict-free $X$. The open case is a set that has at least two numbers with a large 2-part, and at least one even member whose odd part has two different prime factors. The excluded numbers in Theorem 1 have density zero, but that does not settle the question: a counterexample could consist mostly of them.
