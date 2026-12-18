# Erdős Problem 635, $t=2$ (partial result)

**The problem is still open.** This page proves the conjectured exact formula in two large cases and for every $N$ up to 160 million.

## The question

Let $A\subseteq\lbrace 1,\dots,N\rbrace$ be a set where no difference $b-a\ge 2$ of two members divides $b$. How large can $A$ be?

This is the case $t=2$ of [Erdős Problem 635](https://www.erdosproblems.com/635). All odd numbers together with $2, 8, 32, \dots$ give a set of size

```math
F(N)=\left\lceil \tfrac N2\right\rceil+\left\lceil \tfrac{\lfloor\log_2 N\rfloor}{2}\right\rceil ,
```

and the conjecture is that this is best possible ([OEIS A403639](https://oeis.org/A403639), and Conjecture 6.1 of [Lopez](https://github.com/jmanuellb/erdos-635-lean)).

## The results

Write each even number as $y=um$, where $u$ is a power of two and $m$ is odd.

1. **Computer proof.** The formula holds for every $N\le 160{,}000{,}000$.
2. **Theorem 1.** For every $N$, $|A|\le F(N)$ if every even member of $A$ that is not a power of two has $u\le y^{1/10}$. This allows almost all even numbers: up to $N$ it excludes only $O(N^{9/10})$ of them.
3. **Theorem 2.** For every $N$, $|A|\le F(N)$ if $m$ is $1$ or a power of a single prime for every even member of $A$.
4. **Corollary.** A counterexample needs $N>160{,}000{,}000$, at least two even non-powers of two with $u>y^{1/10}$, and an even member divisible by two different odd primes.

The proofs are in [PROOF.md](PROOF.md). They have not been refereed and are not in Lean.

**What is missing:** sets that use several numbers with a large power of two. They are rare among all even numbers, but a counterexample could be built mostly from them.

## Earlier work

- [Volokitin](https://github.com/jeckside/erdos-635) (December 2026) proved that the maximum is $N/2$ plus a term of order $\log N$, for all sets and every fixed $t>1$, with a Lean proof. That covers every set but leaves a very large constant.
- [Lopez](https://github.com/jmanuellb/erdos-635-lean) and [Arun](https://github.com/rohanarun/erdos-635-sharper-bound) proved earlier upper bounds for all sets. Arun also confirmed the formula for every $N\le 10{,}000$ and for three larger values up to $10^6$.
- The idea of spreading weights $\log p/\log t$ over prime powers is already in Arun's and Volokitin's work. What seems new here is an arrangement with no loss at all, which gives the exact formula on the sets in Theorem 1.

I found no earlier proof of these partial results as of 18 December 2026. If you know of one, please open an issue.

## What is checked, and how

| Part | Method |
| :--- | :--- |
| Every $N\le 160{,}000{,}000$ | [`construct.cpp`](scripts/construct.cpp) builds the assignment, and the separate program [`replay.cpp`](scripts/replay.cpp) checks every step |
| Theorem 1 | Written proof. [`check_weights.py`](scripts/check_weights.py) tests its key inequality on random numbers, in the worst case, for $N$ up to $10^{15}$ |
| Theorem 2 | Written proof. [`check_prime_powers.py`](scripts/check_prime_powers.py) tests the map for every $N<6000$ and for $N=10^5$ and $10^6$ |

```sh
cd results/erdos-635/scripts
c++ -O3 -std=c++17 construct.cpp -o construct
c++ -O3 -std=c++17 replay.cpp -o replay
./construct 160000000 log | ./replay 160000000    # under a minute, about 2 GB of memory
python3 check_prime_powers.py
python3 check_weights.py 1234567890 30
```
