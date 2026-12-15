# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 460 on the reciprocal subsum for greedy shifts with small prime divisors

## Original statement

    Let $n$ be a positive integer. Start with the offset $a_0=0$, and prescribe $a_1=1$. For each $k\ge 2$, choose the least integer $a_k$ with $a_{k-1}<a_k<n$ such that $\gcd(n-a_k,n-a_i)=1$ for every $0\le i<k$. Stop when no such offset exists. Let $A(n)$ be the set of selected offsets with $0<a<n$.
    
    Define the subsum
    
    $$\sum_{\substack{a\in A(n)\\ \exists\,p\ \mathrm{prime},\ p\le a,\ p\mid n-a}}\frac{1}{a}$$
    
    Does this subsum tend to $+\infty$ as $n\to\infty$?

## Source or original work

    Thomas F. Bloom, Erdős Problems, no. 460. Final sentence of the main statement, the restriction by a prime divisor at most the offset.

## Definitions and assumptions

    A prime equal to $a$ qualifies. When $n-a=1$, there is no such prime. The sum is taken in the real numbers and is zero for an empty set. At $n=1$, the prescribed offset $1$ lies outside the summation range. In the index's final sentence, use the same selected offset for the summation index and the prime-divisibility test. This reading follows the cited Lean declaration.
