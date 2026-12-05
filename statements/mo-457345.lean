import Mathlib

/-! Source: https://mathoverflow.net/questions/457345 -/

namespace OMA.S_mo_457345

open Set
open scoped NNReal

def RegularFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → E) : Prop :=
  (∀ x, F (0, x) = x) ∧
  (∀ s t x, F (s + t, x) = F (s, F (t, x))) ∧
  ∃ b : E → E, ContDiff ℝ 1 b ∧
    ∀ t x, HasDerivAt (fun r => F (r, x)) (b (F (t, x))) t

def IsSemigroupOn {E : Type} (T : ℝ) (F : ℝ × E → E) : Prop :=
  (∀ t : ℝ, t ∈ Icc 0 T → Function.Bijective (fun x => F (t, x))) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ T →
    ∀ x, F (s + t, x) = F (s, F (t, x)))

/-- Even allowing a uniform multiplicative increase, can the Lipschitz extension
be chosen to be invertible and to satisfy the semigroup law? -/
theorem main : ∃ C : ℝ≥0, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : ℝ) (U : Set E) (L : ℝ≥0) (F : ℝ × E → E),
      0 < T → RegularFlow F → LipschitzOnWith L F (Icc 0 T ×ˢ U) →
      ∃ G : ℝ × E → E, EqOn G F (Icc 0 T ×ˢ U) ∧ IsSemigroupOn T G ∧
        LipschitzOnWith (C * L) G (Icc 0 T ×ˢ (univ : Set E)) := by sorry

end OMA.S_mo_457345
