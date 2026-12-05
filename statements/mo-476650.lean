import Mathlib

namespace OMA.S_mo_476650

def diagonal {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : SchauderBasis ℝ X) : Submodule ℝ (X →L[ℝ] X) where
  carrier := {T | ∀ n : ℕ, ∃ a : ℝ, T (b n) = a • b n}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro T S hT hS
    change (∀ n, ∃ a : ℝ, T (b n) = a • b n) at hT
    change (∀ n, ∃ a : ℝ, S (b n) = a • b n) at hS
    intro n
    obtain ⟨a, ha⟩ := hT n
    obtain ⟨c, hc⟩ := hS n
    exact ⟨a + c, by simp [ha, hc, add_smul]⟩
  smul_mem' := by
    intro r T hT
    change (∀ n, ∃ a : ℝ, T (b n) = a • b n) at hT
    intro n
    obtain ⟨a, ha⟩ := hT n
    exact ⟨r * a, by simp [ha, mul_smul]⟩

/-- MathOverflow 476650, Question 1. If the bounded diagonal operators form a
space Banach-isomorphic to the bounded sequence space, do all the basis
expansions converge unconditionally? -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (b : SchauderBasis ℝ X),
      Nonempty (diagonal b ≃L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) →
        ∀ x : X, HasSum (fun n : ℕ => b.coord n x • b n) x := by
  sorry

end OMA.S_mo_476650
