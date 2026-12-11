# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alex’s formula for four-column ternary arrays

## Original statement

    For each positive integer $n$, let $a(n)$ be one quarter of the number of labelled $(n+1)\times 4$ arrays with entries in $\{0,1,2\}$ for which every consecutive $2\times 2$ subarray has four pairwise distinct signed clockwise edge differences. For a subarray with top row $p,q$ and bottom row $r,s$, these differences are $q-p,\ s-q,\ r-s,\ p-r$.
    
    Prove that for every positive integer $n$, the count satisfies
    $$a(n)=2^{n/2-2}\bigl[(2\sqrt{2}-3)(-1)^{n+1}+3+2\sqrt{2}\bigr]+2.$$

## Source or original work

    Alex asked on Math Stack Exchange whether his empirical formula agrees with the definition of OEIS A209722. Andrew later gave a counting proof in a separate answer.

## Definitions and assumptions

    Compute the edge differences in $\mathbb{Z}$. Count each labelled array once, divide the total by four, and interpret the formula in $\mathbb{R}$.
