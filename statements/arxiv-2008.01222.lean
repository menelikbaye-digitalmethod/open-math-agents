import Mathlib

/-!
# Quadratic polynomials with a newly reducible second iterate

arXiv 2008.01222 (Newly reducible polynomial iterates) calls `f ∈ K[x]` a polynomial with a
newly reducible `n`-th iterate when the iterate `f^(n-1)` is irreducible over `K` but `f^n` is
not, and poses the problem of characterizing, for given `d, n > 1`, the fields `K` having a
polynomial of degree `d` with a newly reducible `n`-th iterate. Theorem 1.3 (1) of the paper
(Proposition 3.2) answers this for `d = n = 2` over fields of characteristic not `2`: such a
quadratic exists if and only if `K ≠ K²`, that is, `K` has an element that is not a square.
This file states that characterization.

Here `f^n` is the `n`-fold composition `f ∘ f ∘ ⋯ ∘ f`, so `f^1 = f`.
-/

namespace OMA.S_arxiv_2008_01222

open Polynomial

/-- The `n`-th iterate `f ∘ ⋯ ∘ f` of a polynomial, with `iter f 0 = X`. -/
noncomputable def iter {K : Type} [Field K] (f : K[X]) (n : ℕ) : K[X] :=
  (fun p => f.comp p)^[n] X

/-- `f` has a newly reducible `n`-th iterate over `K`: `f^(n-1)` is irreducible, `f^n` is not. -/
def HasNewlyReducibleIterate {K : Type} [Field K] (f : K[X]) (n : ℕ) : Prop :=
  Irreducible (iter f (n - 1)) ∧ ¬ Irreducible (iter f n)

/-- Over a field `K` of characteristic not `2`, some quadratic polynomial has a newly reducible
second iterate if and only if some element of `K` is not a square. -/
theorem main : ∀ (K : Type) [Field K], ringChar K ≠ 2 →
    ((∃ f : K[X], f.natDegree = 2 ∧ HasNewlyReducibleIterate f 2) ↔ ∃ k : K, ¬ IsSquare k) := by
  sorry

end OMA.S_arxiv_2008_01222
