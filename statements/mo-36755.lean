import Mathlib

/-!
# Alternating bilinear forms over local rings

Source: https://mathoverflow.net/questions/36755
Credit: @lucataco

The question (asked by Vipul Naik) recalls that an alternating bilinear form on a vector space
over a field has a basis made of degenerate vectors together with a symplectic basis of a
complement: the basis vectors of the symplectic part come in pairs, each pair spans a hyperbolic
plane on which the form has matrix `[[0, 1], [-1, 0]]`, and the planes are orthogonal. It then
asks for the analogue over a local ring, with the example `R = Z/p^k Z`. In the words of the
question:

  Suppose M is a finitely generated R-module and b is an alternating (not necessarily
  nondegenerate) bilinear form on M. [...] What I seem to have got is that there is a generating
  set that includes some degenerate vectors, and other pairs of vectors such that the form looks
  as follows on the plane spanned by these: `[[0, p^r], [-p^r, 0]]` where `0 ≤ r ≤ k - 1`.
  Moreover, it seems that the number of times each r occurs should be independent of the choice
  of basis. [...] Is the result stated above correct? What is a precise and correct formulation
  of this result? [...] Is the result valid, and how is it best interpreted, when M is not a free
  R-module? In that case, the generating set in terms of which we are writing the matrix is not
  a freely generating set.

Status on the page: there is no answer. Two comments point to the literature for special cases:
BCnrd mentions the structure theorem for alternating forms on finite free modules over a
principal ideal domain in Lang's Algebra, and Victor Protsak mentions Milnor and Husemoller for
the nondegenerate (inner product) case over a local or Dedekind ring. Neither treats modules that
are not free.

What is stated here. The ring is `ZMod (p ^ k)` with `p` prime and `k ≥ 1` (the ring `Z/p^k Z` of
the question; `k ≥ 1` is implied by the question, which calls it a local ring and lets `r` range
over `0 ≤ r ≤ k - 1`). `M` is any finitely generated module over it and `b` any alternating
bilinear form on `M` (`LinearMap.BilinForm` with `LinearMap.BilinForm.IsAlt`, that is,
`b x x = 0` for every `x`).

`IsSympGen p k b d e f r` encodes the generating set described in the question, as three finite
families: degenerate vectors `d i` (vectors with `b (d i) x = 0` for every `x` in `M`, as in the
field case where they span the radical) and pairs `(e j, f j)` with exponents `r j ≤ k - 1` such
that the form has matrix `[[0, p ^ r j], [-p ^ r j, 0]]` on the pair, distinct pairs being
orthogonal to each other (the question's own description of a symplectic basis: each pair
making a hyperbolic plane and the hyperbolic planes orthogonal); all these vectors together
generate `M`.

`main` is the conjunction of
1. existence: such a generating family exists for every finitely generated `M`, free or not, and
   when `M` is free the family can be chosen linearly independent, that is, it is a basis of `M`;
2. invariance: for any two such generating families of the same form `b` (bases or not), each
   exponent `m` occurs the same number of times among the `r j` of one as among those of the
   other.

Not stated here: the open-ended parts of the question (what the right analogue is over a general
local ring, and the request for a standard reference).
-/

universe u

namespace OMA.S_mo_36755

/-- The generating set of the question for an alternating form `b` on a module `M` over
`ZMod (p ^ k)`: degenerate vectors `d i`, and pairs `(e j, f j)` on which `b` has matrix
`[[0, p ^ r j], [-p ^ r j, 0]]` with `r j ≤ k - 1`, distinct pairs being orthogonal; together
these vectors generate `M`. -/
def IsSympGen (p k : ℕ) {M : Type u} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    (b : LinearMap.BilinForm (ZMod (p ^ k)) M) {s t : ℕ}
    (d : Fin s → M) (e f : Fin t → M) (r : Fin t → ℕ) : Prop :=
  Submodule.span (ZMod (p ^ k)) (Set.range d ∪ Set.range e ∪ Set.range f) = ⊤ ∧
  (∀ (i : Fin s) (x : M), b (d i) x = 0) ∧
  (∀ j : Fin t, r j < k) ∧
  (∀ j : Fin t, b (e j) (e j) = 0 ∧ b (e j) (f j) = (p : ZMod (p ^ k)) ^ r j ∧
    b (f j) (e j) = -(p : ZMod (p ^ k)) ^ r j ∧ b (f j) (f j) = 0) ∧
  (∀ j l : Fin t, j ≠ l →
    b (e j) (e l) = 0 ∧ b (e j) (f l) = 0 ∧ b (f j) (e l) = 0 ∧ b (f j) (f l) = 0)

theorem main : ∀ (p k : ℕ), p.Prime → 1 ≤ k → ∀ (M : Type u) [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Module.Finite (ZMod (p ^ k)) M]
    (b : LinearMap.BilinForm (ZMod (p ^ k)) M), b.IsAlt →
    (∃ (s t : ℕ) (d : Fin s → M) (e f : Fin t → M) (r : Fin t → ℕ),
        IsSympGen p k b d e f r ∧
        (Module.Free (ZMod (p ^ k)) M →
          LinearIndependent (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)))) ∧
    (∀ (s t : ℕ) (d : Fin s → M) (e f : Fin t → M) (r : Fin t → ℕ)
        (s' t' : ℕ) (d' : Fin s' → M) (e' f' : Fin t' → M) (r' : Fin t' → ℕ),
        IsSympGen p k b d e f r → IsSympGen p k b d' e' f' r' →
        ∀ m : ℕ, (Finset.univ.filter (fun j : Fin t => r j = m)).card =
          (Finset.univ.filter (fun j : Fin t' => r' j = m)).card) := by
  sorry

end OMA.S_mo_36755
