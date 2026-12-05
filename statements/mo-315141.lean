import Mathlib

namespace OMA.S_mo_315141

noncomputable def e : ℕ → ℕ → ℝ :=
  fun t y => if t = y then 1 else 0

noncomputable def MemLInfL1 (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t : ℕ, (∑' y : ℕ, ‖f t y‖) ≤ C

noncomputable def MemLInfL1Swap (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ y : ℕ, (∑' t : ℕ, ‖f t y‖) ≤ C

noncomputable def MemLpLqFinite (f : ℕ → ℕ → ℝ) (p q : ℝ) : Prop :=
  Summable (fun t : ℕ =>
    Real.rpow (∑' y : ℕ, Real.rpow ‖f t y‖ q) (p / q))

noncomputable def MemLpLInf (f : ℕ → ℕ → ℝ) (p : ℝ) : Prop :=
  Summable (fun t : ℕ =>
    Real.rpow (sSup (Set.range (fun y : ℕ => ‖f t y‖))) p)

theorem main :
    MemLInfL1 e ∧
    MemLInfL1Swap e ∧
    (∀ p q : ℝ, 1 ≤ p → 1 ≤ q → ¬ MemLpLqFinite e p q) ∧
    (∀ p : ℝ, 1 ≤ p → ¬ MemLpLInf e p) := by
  sorry

end OMA.S_mo_315141
