# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Infinitely many strongly pseudoperfect squares (McCormack–Zelinsky, Question 41)

## Original statement

    Are there infinitely many positive integers $n$ that are both perfect squares and strongly pseudoperfect?
    
    Write $D(n)$ for the set of positive divisors of $n$. A positive integer $n$ is pseudoperfect if some subset $S_0$ of its positive proper divisors satisfies $\sum_{d\in S_0} d=n$. It is strongly pseudoperfect if it is pseudoperfect and there is a set $S_1\subseteq D(n)$ with $\sum_{d\in S_1} d=2n$ such that $d\in S_1\iff n/d\in S_1$ for every $d\in D(n)$.

## Source or original work

    Tim McCormack and Joshua Zelinsky, Weighted Versions of the Arithmetic-Mean-Geometric Mean Inequality and Zaremba’s Function, arXiv:2312.11661v4 (14 September 2026), §4, p. 18, Question 41. The same question appeared as Question 42 in versions 1–3.

## Definitions and assumptions

    A perfect square has the form $n=m^2$ with $m\in\mathbb{Z}_{>0}$. Each selected divisor is counted once. The strong definition permits either $n\in S_1$ or $n\notin S_1$.
