import FormalConjectures.GreensOpenProblems.«75»

/-!
Credit: @LordMike

Green's problem 75 (Kupitz's question with an unspecified constant): every finite planar set X
with at least two points has a line through two of its points whose sides differ by at most C.
Split on whether X is collinear. A collinear set has a line through two of its points with no
point on either side (imbalance 0). The remaining case, a set not contained in a line, is the
open question.
-/

namespace OMA.R_Green75_green_75_variants_exists_constant_R1

open scoped Finset
open Green75

/-- The collinear case: some line through two points of X contains all of X. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ ∀ x ∈ X, cross p q x = 0) →
      ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ C

/-- The open case: X is not contained in a line through two of its points. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    ¬ (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ ∀ x ∈ X, cross p q x = 0) →
      ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ C

theorem main : H1 → H2 → type_of% @Green75.green_75.variants.exists_constant := by
  rintro ⟨C₁, h1⟩ ⟨C₂, h2⟩
  refine ⟨max C₁ C₂, fun X hX => ?_⟩
  by_cases hc : ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ ∀ x ∈ X, cross p q x = 0
  · obtain ⟨p, hp, q, hq, hpq, hi⟩ := h1 X hX hc
    exact ⟨p, hp, q, hq, hpq, hi.trans (by exact_mod_cast le_max_left C₁ C₂)⟩
  · obtain ⟨p, hp, q, hq, hpq, hi⟩ := h2 X hX hc
    exact ⟨p, hp, q, hq, hpq, hi.trans (by exact_mod_cast le_max_right C₁ C₂)⟩

end OMA.R_Green75_green_75_variants_exists_constant_R1
