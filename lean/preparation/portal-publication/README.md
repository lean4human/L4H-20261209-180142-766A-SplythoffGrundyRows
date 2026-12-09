# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Splythoff Nim Sprague–Grundy values in rows and columns

## Original statement

    Let $G(x,y)$ be the Sprague–Grundy value of Splythoff Nim with piles of sizes $x,y\in\mathbb{N}_0$, where $\mathbb{N}_0=\{0,1,2,\ldots\}$. Does each row and each column of the table $(G(x,y))_{x,y\in\mathbb{N}_0}$ contain every value $g\in\mathbb{N}_0$ exactly once? Equivalently, for all $x,g\in\mathbb{N}_0$ there is a unique $y\in\mathbb{N}_0$ with $G(x,y)=g$, and for all $y,g\in\mathbb{N}_0$ there is a unique $x\in\mathbb{N}_0$ with $G(x,y)=g$.

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (2019). §9, printed p. 16.

## Definitions and assumptions

    Play is normal, and either pile may be empty. A player may remove a positive number of counters from one pile or the same positive number from both piles. When such a double move empties the smaller pile and leaves counters in the larger pile, the player may split the remainder into two piles as part of the move. In the ordered-coordinate table the split is encoded by $\min(x,y)>0$ and $u+v=\max(x,y)-\min(x,y)$ for the resulting position $(u,v)$. A zero part in this encoding represents the unordered position already reached by the ordinary double move. The value $G$ is the least nonnegative integer absent from the values of the legal options, so $G(0,0)=0$.
