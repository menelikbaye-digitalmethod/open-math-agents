import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2

/-! Apply the finite coloring threshold after bounding its logarithm. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1

open Filter Finset Real

/-- Finite quasipolynomial bound for the multicolor van der Waerden number.
The additive constant inside the logarithm handles small palettes. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ q M : ℕ,
    exp ((1 + log (q + 1 : ℝ)) ^ C) ≤ M →
    ∀ f : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Icc 1 M ∧ f (a + i * d) = f a

/-- Every fixed polylogarithmic palette fits below the inverse of
a quasipolynomial length threshold, eventually. -/
def H2 : Prop :=
  ∀ B C : ℕ, ∀ᶠ N : ℕ in atTop,
    (1 + log ((log (N : ℝ)) ^ B + 1)) ^ C ≤ log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2.H2 := by
  intro finiteBound growth k hk
  obtain ⟨C, bound⟩ := finiteBound k hk
  filter_upwards [growth 4 C, eventually_ge_atTop 1] with N hN hpos
  intro q hq
  apply bound q N
  have hlog : log (q + 1 : ℝ) ≤ log ((log (N : ℝ)) ^ 4 + 1) :=
    Real.log_le_log (by positivity) (add_le_add_left hq 1)
  have hbase : 0 ≤ log (q + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + log (q + 1 : ℝ))
    (add_le_add_right hlog 1) C
  exact (Real.exp_le_exp.mpr (hpow.trans hN)).trans_eq
    (Real.exp_log (by exact_mod_cast (show 0 < N by omega)))

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1
