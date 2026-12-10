# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schulte’s OEIS A347293 conjecture on weighted shifted-product gcd sums

## Original statement

    Let $\varphi$ be Euler's totient function, let $\mu$ be the Möbius function, and put $s(n)=n^2$. For arithmetic functions $g$ and $h$, define their Dirichlet convolution by
    $$
    (g*h)(n)=\sum_{d\mid n} g(d)h(n/d),
    $$
    where the sum runs over the positive divisors of $n$. Write $\cdot$ for pointwise multiplication.
    
    For an arithmetic function $f$ and a positive integer $n$, set
    $$
    a_f(n)=\sum_{i=1}^{n}\sum_{k=1}^{n}
     f\!\left(\gcd\!\left(1+(i-1)(k-1),n\right)\right).
    $$
    Prove that for every $f$ and every $n\ge 1$,
    $$
    a_f(n)=\bigl(s*[\varphi\cdot(\mu*f)]\bigr)(n).
    $$

## Source or original work

    Werner Schulte, The On-Line Encyclopedia of Integer Sequences, entry A347293, second paragraph of Comments. The entry is dated January 23, 2022.

## Definitions and assumptions

    Let $R$ be any commutative ring with identity and let $f\colon\mathbb{Z}_{>0}\to R$ be any function. Integer-valued coefficients are mapped to $R$ by the canonical map. The OEIS entry leaves the codomain implicit. The ring-valued formulation is equivalent to the usual complex-valued identity since testing that identity on the indicator function of each singleton shows equality of the integer coefficients of each function value.
