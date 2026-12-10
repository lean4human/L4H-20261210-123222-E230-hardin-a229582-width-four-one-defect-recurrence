# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for width-four one-defect three-colourings (OEIS A229582)

## Original statement

    For each positive integer $n$, let $a(n)$ count the arrays with $n$ rows and four columns and entries in $\{0,1,2\}$ that satisfy both conditions below.
    
    - Exactly one bond has equal colours at its two endpoints. The bonds join $(i,j)$ to $(i,j+1)$ within a row and $(i,j+1)$ to $(i+1,j)$ across successive rows, whenever both endpoints lie in the array.
    - Scan the array in row-major order, from left to right in each row and from top to bottom across rows. Whenever a colour occurs, all smaller colours must already have occurred. Some colours may be unused.
    
    Is it true that for every integer $n\ge 4$,
    $$
    a(n)=18a(n-1)-81a(n-2)?
    $$

## Source or original work

    R. H. Hardin, OEIS A229582 (entry dated 26 September 2013), bibkey hardin2013a229582. The first FORMULA line states the empirical recurrence. The sequence heading (NAME) and OFFSET define the count and its indexing.

## Definitions and assumptions

    The sequence starts at $n=1$. Row and column indices start at zero. The recurrence is interpreted in $\mathbb{Z}$.
