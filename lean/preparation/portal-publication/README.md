# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229532 recurrence for width-six three-colourings with one defect

## Original statement

    Let $a(n)$ count the row-major canonical colourings of the $n\times 6$ strip described below with exactly one defect. Does Hardin’s empirical recurrence hold in $\mathbb{Z}$ for every integer $n\ge 20$?
    
    $$
    \begin{aligned}
    a(n) &= 36a(n-1) -436a(n-2) +1854a(n-3) +340a(n-4) \\
    &\quad -19128a(n-5) +23849a(n-6) +56184a(n-7) -108224a(n-8) \\
    &\quad -40816a(n-9) +160400a(n-10) -34136a(n-11) -83203a(n-12) \\
    &\quad +42628a(n-13) +6468a(n-14) -6334a(n-15) +204a(n-16) \\
    &\quad +240a(n-17) -25a(n-18).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229532 (entry dated 25 September 2013). OEIS A229532, FORMULA (%F), the “Empirical” recurrence for n > 19. NAME (%N) defines the count and OFFSET (%O) is 1,1.

## Definitions and assumptions

    For each positive integer $n$, use cells $(i,j)$ with $0\le i<n$ and $0\le j<6$ and the palette $\{0,1,2\}$. The bonds join $(i,j)$ to $(i,j+1)$, $(i,j)$ to $(i+1,j+1)$, and $(i,j+1)$ to $(i+1,j)$ whenever both cells exist. All boundaries are open and the bond list contains only these three types. A bond is a defect if its two colours agree. In row-major order (first by $i$, then by $j$), every colour smaller than the colour of a cell must occur at an earlier cell.
