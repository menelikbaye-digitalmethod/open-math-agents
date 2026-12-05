import Mathlib

/-!
# Subspaces of 𝔽₂^N containing many pairs of far apart vectors

Source: https://mathoverflow.net/questions/466107
Credit: @JeremyDevs

Question (MathOverflow 466107, 2024). Let `S` be a subset of vectors in `𝔽₂^{3n}` having Hamming
weight `n`. Suppose that `S` contains `m` pairs of vectors having disjoint supports. Then, is
`|Span(S)| ≥ m · (2/3)^{3n}`?

`main` states that the answer is yes.

Conventions:
* Vectors are functions `Fin (3 * n) → ZMod 2`; the Hamming weight of `v` is the number of
  coordinates `i` with `v i ≠ 0`, and the support of `v` is the set of such coordinates.
* `m` is the number of unordered pairs `{v, w}` of two distinct vectors of `S` whose supports are
  disjoint (`pairCount S`, counted as 2-element subsets of `S`).
* `Span(S)` is the `ZMod 2`-linear span of `S`, and `|Span(S)|` its number of elements.
-/

namespace OMA.S_mo_466107

/-- The number of 2-element subsets `{v, w}` of `S` such that `v` and `w` have disjoint
supports. -/
noncomputable def pairCount {N : ℕ} (S : Finset (Fin N → ZMod 2)) : ℕ :=
  ((S.powersetCard 2).filter
    (fun T => ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, v i = 0 ∨ w i = 0)).card

/-- If every vector of `S ⊆ 𝔽₂^{3n}` has Hamming weight `n` and `S` contains `m` pairs of
vectors with disjoint supports, then `|Span(S)| ≥ m · (2/3)^{3n}`. -/
theorem main : ∀ (n : ℕ) (S : Finset (Fin (3 * n) → ZMod 2)),
    (∀ v ∈ S, (Finset.univ.filter (fun i => v i ≠ 0)).card = n) →
    (Nat.card (Submodule.span (ZMod 2) (S : Set (Fin (3 * n) → ZMod 2))) : ℝ) ≥
      (pairCount S : ℝ) * (2 / 3) ^ (3 * n) := by
  sorry

end OMA.S_mo_466107
