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

## Source attribution

Authors: Thomas F. Bloom

Location: Thomas F. Bloom, Erdős Problems, no. 460. Final sentence of the main statement, the restriction by a prime divisor at most the offset.

Thomas F. Bloom edits the index and supplies the wording used here. The exact proposer and first date of this formulation remain unverified. Erdős and Graham attribute the historical question to work of Roger B. Eggleton, Paul Erdős and John L. Selfridge. Page 91 of their book gives three divergence questions using different initial data and coprimality tests, with the upper endpoint left unstated. The Formal Conjectures transcription fixes the same-offset reading for this target.

Previous manuscript commit: `2f8ba4ee59fed2c4023139cb18e9e2fea6e58428`

## 中文题名

Erdős 第 460 题中差值含小素因子的贪心偏移量倒数子和

## 中文题面

取正整数 $n$。置偏移量 $a_0=0$，并预先选定 $a_1=1$。对每个 $k\ge 2$，在满足 $a_{k-1}<a_k<n$ 的整数中，选取使所有 $0\le i<k$ 都有 $\gcd(n-a_k,n-a_i)=1$ 的最小 $a_k$。没有符合条件的偏移量时停止。记 $A(n)$ 为所选偏移量中满足 $0<a<n$ 的集合。

定义子和

$$\sum_{\substack{a\in A(n)\\ \exists\,p\ \text{为素数},\ p\le a,\ p\mid n-a}}\frac{1}{a}$$

当 $n\to\infty$ 时，这个子和是否趋于 $+\infty$？

## 中文假设

允许素数等于 $a$。当 $n-a=1$ 时，没有符合条件的素数。倒数和取实数值，空和为零。当 $n=1$ 时，预先选定的偏移量 $1$ 在求和范围外。索引末句的求和指标和素数整除条件取同一个已选偏移量。该读法与所引 Lean 声明一致。

## 中文来源说明

Thomas F. Bloom，Erdős 问题索引第 460 题。主陈述末句，按是否存在不超过偏移量的素因子限制求和中的第一问。

## Mathematical value

The target isolates the contribution of selected offsets whose translates have a prime divisor at most the offset, under the finite greedy rule that compares against zero.

## 中文价值说明

固定保留零偏移互素测试的有限贪心规则，单独考察对应差值含不超过偏移量的素因子的各项。
