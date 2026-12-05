import OMAStatements.S_mo_203178

namespace OMA.R_mo_203178_R1
open OMA.S_mo_203178
open Finset
def H1 : Prop := ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 1≤a → ∀ u : ℝ → ℝ, regular u →
  ends a (u 0) (u 1) ≤ K * bulk a u
def H2 : Prop := ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 1≤a → ∀ x y : ℝ, ∃ u : ℝ → ℝ,
  regular u ∧ u 0=x ∧ u 1=y ∧ bulk a u ≤ K*ends a x y
def H3 : Prop := (∀ a u, 0 ≤ bulk a u) ∧ (∀ a x y, 0 ≤ a → 0 ≤ ends a x y)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_203178.main := by
  rintro ⟨L,hL,h⟩ ⟨M,hM,g⟩ ⟨hb,he⟩
  refine ⟨max L M, lt_of_lt_of_le hL (le_max_left _ _), ?_⟩
  intro n a ha
  constructor
  · intro u hu
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h _ (ha j) _ (hu j)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb _ _))
  · intro x y
    choose u hu h0 h1 hg using fun j => g _ (ha j) (x j) (y j)
    refine ⟨u, fun j => ⟨hu j,h0 j,h1 j⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hg j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (he _ _ _ (by linarith [ha j])))

end OMA.R_mo_203178_R1
