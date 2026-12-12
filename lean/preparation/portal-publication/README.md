# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arbitrarily long arithmetic progressions of Fibonacci prefix lengths with integral arithmetic means

## Original statement

    Does $A$ contain arbitrarily long arithmetic progressions? For every positive integer $k$, do there exist integers $a \ge 2$ and $d \ge 1$ such that $a+jd\in A$ for every integer $j$ with $0\le j<k$?

## Source or original work

    Sagar Mandal and Mohan posed this question on page five of Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure, arXiv version one, 2026. Their answer appears in the third part of Theorem One dot Twenty-Two, with proof on page twenty-seven.

## Definitions and assumptions

    Let $(F_n)_{n\ge 0}$ be the Fibonacci sequence with $F_0=0$, $F_1=1$, and $F_{n+2}=F_{n+1}+F_n$ for $n\ge 0$. Define $A=\{n\in\mathbb Z:n\ge 2,\ n\mid\sum_{i=1}^{n}F_i\}$.

## Source attribution

Authors: Sagar Mandal, Mohan

Location: Page five, Question One dot Twenty-One, the sentence asking about arbitrarily long arithmetic progressions

Sagar Mandal and Mohan posed the question and answered it affirmatively in the third part of Theorem One dot Twenty-Two. They constructed infinitely many progressions of every length at least three.

Previous manuscript commit: `86068cd1e65afcdc22ab9d09a36e9ca6ed50ee5c`

## 中文题名

斐波那契前缀算术平均值为整数的长度能否组成任意长的等差数列

## 中文题面

集合 $A$ 是否含有任意长的等差数列？具体地说，对每个正整数 $k$，是否存在整数 $a\ge 2$ 和 $d\ge 1$，使每个满足 $0\le j<k$ 的整数 $j$ 都有 $a+jd\in A$？
