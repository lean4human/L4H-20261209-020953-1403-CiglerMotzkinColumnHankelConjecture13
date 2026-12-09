# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1.3 on Hankel series of Motzkin-triangle columns

## Original statement

    Let $k\ge 1$ be an integer and $t$ an indeterminate. For $n\ge0$, let $M_{n,k}(t)$ be the weight sum of paths from $(0,0)$ to $(n,k)$ that stay at nonnegative height. Up-steps $(1,1)$ and down-steps $(1,-1)$ have weight $1$, horizontal steps $(1,0)$ have weight $t$, and a path has the product of its step weights.
    
    For each nonnegative integer shift $m$, put
    $$
    d_m^{(k)}(n,t)=\det\bigl(M_{m+i+j,k}(t)\bigr)_{0\le i,j<n},
    \qquad
    D_m^{(k)}(x,t)=\sum_{n\ge0}d_m^{(k)}(n,t)x^n.
    $$
    The empty determinant is $1$. Let $L_0(t)=2$, $L_1(t)=t$ and $L_{r+2}(t)=tL_{r+1}(t)-L_r(t)$. With $e_k=(-1)^{\binom{k+1}{2}}$, set
    $$
    A_{k,0}(x,t)=1-e_kx^{k+1},\qquad
    A_{k,r}(x,t)=1-e_k L_r(t)x^{k+1}+x^{2(k+1)}\quad(r>0).
    $$
    For every such $k,m$, the conjecture asserts the existence of $r_m^{(k)}(x,t)\in\mathbb Z[t][x]$ with
    $$
    D_m^{(k)}(x,t)=
    \frac{r_m^{(k)}(x,t)}
         {\displaystyle\prod_{j=0}^{\lfloor m/2\rfloor}
           A_{k,(k+1)(m-2j)}(x,t)^{1+j(m-j)}},
    \qquad
    \deg_x r_m^{(k)}
    =\binom{m+1}{3}+k\left(\binom m1+\binom m2+\binom m3\right).
    $$

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022). §1, p. 7, Conjecture 1.3, Eq. (1.30). See (1.28) for the factors and (1.23) for the column range.

## Definitions and assumptions

    The quotient is a formal power series in $x$ over $\mathbb Z[t]$. Every denominator factor has constant term $1$, so multiplying by the denominator is equivalent to the stated quotient identity. The numerator has the stated exact degree in $x$ with $t$ indeterminate. The middle factor for even $m$ uses $A_{k,0}$, and $m=0$ gives the known identity (1.26) with numerator $1$. The sign in (1.28) is written as $-e_k$, using $\binom{k+1}{2}-\binom{k-1}{2}=2k-1$.
