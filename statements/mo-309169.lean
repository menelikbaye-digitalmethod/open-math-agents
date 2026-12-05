import Mathlib

/-!
# Is the subgroup growth of SL₃(ℤ) roughly increasing?

Source: https://mathoverflow.net/questions/309169
Credit: @petepp2

For a group `G` let `a_n(G)` be the number of subgroups of index exactly `n`. A sequence `x_n` is
roughly increasing if there is `C > 1` with `x_{Cn} ≥ x_n` for all `n`. Is `a_n(SL₃(ℤ))` roughly
increasing?

Since `C n` need not be an integer, we read `x_{Cn}` as `x_{⌈Cn⌉}`. We state the positive answer.
-/

namespace OMA.S_mo_309169

/-- The number of subgroups of index exactly `n` in `SL₃(ℤ)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) // H.index = n}

/-- MathOverflow 309169: `a_n(SL₃(ℤ))` is roughly increasing. -/
theorem main : ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n → a n ≤ a ⌈C * n⌉₊ := by
  sorry

end OMA.S_mo_309169
