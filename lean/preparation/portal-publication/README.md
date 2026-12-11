# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture 31 on the Christoffel–Darboux Determinant

## Original statement

    For each nonnegative integer $n$, form the Christoffel–Darboux quotient
    $$Q_n(x,y)=\frac{P_{n+1}(x;2,a,b)P_n(y;2,a,b)-P_n(x;2,a,b)P_{n+1}(y;2,a,b)}{x-y}.$$
    This denotes polynomial division in the two variables. The numerator vanishes when $x=y$, so the quotient is a polynomial. Let $D_n(2,a,b)$ be the $(n+1)\times(n+1)$ matrix with entry $[x^iy^j]Q_n(x,y)$ in row $i$ and column $j$, for $0\le i,j\le n$.
    
    Barry conjectures that for every $n\ge 0$ and every $a,b\in\mathbb Z$,
    $$\det D_n(2,a,b)=a^{\binom{n+1}{2}}(a+b)^n(a+2b)^{\binom n2}.$$

## Source or original work

    Paul Barry, A Note on a Family of Generalized Pascal Matrices Defined by Riordan Arrays, Journal of Integer Sequences, volume sixteen, article thirteen point five point four, published in May two thousand thirteen. Conjecture Thirty-One in Section Six on printed page nineteen. The Riordan array and its column convention are defined on printed pages one and three.

## Definitions and assumptions

    Let $a,b\in\mathbb Z$. Use a formal variable $t$ and the Riordan array $M^{(2)}(a,b)=(g(t),f(t))$, where
    $$g(t)=\frac{1}{1-at},\qquad f(t)=\frac{t(1+bt)}{(1-at)^2}.$$
    The columns are indexed starting at zero. For nonnegative integers $r,k$, the entry in row $r$ and column $k$ is
    $$T^{(2)}_{r,k}(a,b)=[t^r]\,g(t)f(t)^k.$$
    Define the row polynomial
    $$P_r(x;2,a,b)=\sum_{k=0}^{r} T^{(2)}_{r,k}(a,b)x^k.$$
    There are no nonvanishing conditions on $a$, $b$, $a+b$, or $a+2b$.
