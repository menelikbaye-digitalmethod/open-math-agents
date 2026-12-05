import OMAReductions.R_Erdos962_erdos_962_R1

/-! Diagonalise: `ε n = 1 / D n` with `D n` the largest `d ≤ n` for which the exponent
`1/2 + 1/d` already works at `n`; `D n → ∞` by the hypothesis. -/

open Filter Real

namespace E962H1

noncomputable def P (n d : ℕ) : Prop :=
  Real.log (Erdos962.k n : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

end E962H1

open E962H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1.H1 := by
  intro h
  have hP : ∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, P n d := by
    intro d hd
    filter_upwards [h d hd, eventually_ge_atTop 1] with n hn hn1
    unfold P
    by_cases hk : Erdos962.k n = 0
    · rw [hk, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) _
    · exact hn _ (Nat.findGreatest_of_ne_zero rfl hk)
  let D : ℕ → ℕ := fun n => Nat.findGreatest (fun d => 1 ≤ d ∧ P n d) n
  have hD : ∀ d0 : ℕ, 1 ≤ d0 → ∀ᶠ n : ℕ in atTop, d0 ≤ D n := by
    intro d0 hd0
    filter_upwards [hP d0 hd0, eventually_ge_atTop d0] with n hn hnd
    exact Nat.le_findGreatest hnd ⟨hd0, hn⟩
  refine ⟨fun n => 1 / (D n : ℝ), ?_, ?_⟩
  · intro δ hδ
    obtain ⟨d0, hd0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [hD (d0 + 1) (by omega)] with n hn
    have hpos : (0 : ℝ) < D n := by exact_mod_cast (show 0 < D n by omega)
    rw [abs_of_pos (by positivity), div_lt_iff₀ hpos]
    have : (d0 : ℝ) + 1 ≤ D n := by exact_mod_cast hn
    rw [div_lt_iff₀ hδ] at hd0
    nlinarith
  · filter_upwards [hD 1 le_rfl] with n hn
    have hne : D n ≠ 0 := by omega
    exact (Nat.findGreatest_of_ne_zero rfl hne).2
