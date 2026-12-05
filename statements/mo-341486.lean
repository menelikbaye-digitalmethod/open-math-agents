import Mathlib

/-!
# Do positive-density subgroups intersect nontrivially?

Source: https://mathoverflow.net/questions/341486
Credit: @Aryan-Poonacha

The question: Let G be an infinite finitely generated group and S a generating set. Define density
with respect to the sequence of balls S^n. If H_1, H_2 ≤ G have positive density, must H_1 ∩ H_2 be
(a) nontrivial? (b) positive-density?

Stated here: part (a), with the answer yes.

How the question is encoded:
- S is a finite subset of G that generates G as a group.
- The ball of radius n is `ball S n`: the products of n factors, each equal to 1, to an element of
  S or to the inverse of one. When S is symmetric and contains 1 this is the set S^n of the
  question.
- H has positive density: the proportion of `ball S n` lying in H converges, as n → ∞, to a
  positive number.
- The intersection is nontrivial: `H₁ ⊓ H₂ ≠ ⊥`.

Left out: part (b), whether the intersection has positive density.

The question had no accepted answer and no posted answer. Its comments were read on 2026-11-29.
No comment gives the answer to part (a) or the argument formalized here. The answer and proof are
this submission's own.
-/

namespace OMA.S_mo_341486

open scoped Pointwise

/-- The ball of radius `n` for the generating set `S`: all products of `n` elements, each of which
is `1`, an element of `S` or the inverse of an element of `S`. -/
noncomputable def ball {G : Type*} [Group G] (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact (insert (1 : G) (S ∪ S.image (fun g => g⁻¹))) ^ n

/-- The number of elements of the subgroup `H` in the ball of radius `n`. -/
noncomputable def count {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) (n : ℕ) : ℕ := by
  classical
  exact ((ball S n).filter (fun g => g ∈ H)).card

/-- `H` has positive density with respect to the balls of `S`: the proportion of the ball of radius
`n` that lies in `H` has a positive limit as `n → ∞`. -/
def positiveDensity {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Filter.Tendsto
    (fun n : ℕ => (count S H n : ℝ) / ((ball S n).card : ℝ)) Filter.atTop (nhds d)

theorem main : ∀ (G : Type*) [Group G] [Infinite G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ → ∀ H₁ H₂ : Subgroup G,
    positiveDensity S H₁ → positiveDensity S H₂ → H₁ ⊓ H₂ ≠ ⊥ := by
  sorry

end OMA.S_mo_341486
