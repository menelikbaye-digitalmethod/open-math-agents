import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2
-- Credit: @Carson1903

/-!
# Asymptotic split by k = 4 vs k >= 5 for stretched-exponential interval AP bounds

We reduce the uniform-in-M (`2 <= M`) stretched-exponential progression-existence step
`R1.H2.R3.H1.R1.H1.R1.H1` to two asymptotic (`∀ᶠ M in atTop`) hypotheses:
- `H1`: eventual stretched-exponential 4-AP threshold on `[1, M]` (the `U^3` regime);
- `H2`: eventual stretched-exponential k-AP threshold on `[1, M]` for each `k >= 5`
  (the higher-order `U^(k-1)` regime).

The glue absorbs all finitely many scales `2 <= M < M₀` into the leading constant
`C' = max C (exp (c * log M₀ ^ ε))`, where `C' * M * exp (-c * log M ^ ε) >= M >= |S|`
makes the threshold vacuous below `M₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2

open Filter Real

/-- Eventual stretched-exponential 4-AP existence threshold on `[1, M]`. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S

/-- Eventual stretched-exponential k-AP existence threshold on `[1, M]` for all `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

lemma lift_eventually_to_all {k : ℕ}
    (h : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
        C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (M : ℕ) (S : Finset ℕ), 2 ≤ M → S ⊆ Finset.Icc 1 M →
        C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let M₁ := max M₀ 2
  let C' : ℝ := max C (Real.exp (c * Real.log (M₁ : ℝ) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c, ε, hC', hc, hε, ?_⟩
  intro M S hM2 hS hcard
  by_cases hge : M₁ ≤ M
  · have hM₀M : M₀ ≤ M := (le_max_left M₀ 2).trans hge
    apply hM₀ M hM₀M S hS
    have hCle : C ≤ C' := le_max_left _ _
    have hmul : C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) ≤
        C' * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
      gcongr
    exact lt_of_le_of_lt hmul hcard
  · exfalso
    have hMlt : M ≤ M₁ := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (M₁ : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast hMlt)
    have hpow_le : Real.log (M : ℝ) ^ ε ≤ Real.log (M₁ : ℝ) ^ ε :=
      Real.rpow_le_rpow (Real.log_nonneg hM1) hlog_le hε.le
    have hprod_ge : (1 : ℝ) ≤ C' * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
      have h1 : Real.exp (c * Real.log (M : ℝ) ^ ε) ≤ Real.exp (c * Real.log (M₁ : ℝ) ^ ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hc.le)
      have h2 : Real.exp (c * Real.log (M₁ : ℝ) ^ ε) ≤ C' := le_max_right _ _
      have h3 : Real.exp (c * Real.log (M : ℝ) ^ ε) * Real.exp (-c * Real.log (M : ℝ) ^ ε) = 1 := by
        rw [← Real.exp_add]
        have : c * Real.log (M : ℝ) ^ ε + -c * Real.log (M : ℝ) ^ ε = 0 := by ring
        rw [this, Real.exp_zero]
      calc (1 : ℝ)
          = Real.exp (c * Real.log (M : ℝ) ^ ε) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := h3.symm
        _ ≤ C' * Real.exp (-c * Real.log (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    have hS_le : (S.card : ℝ) ≤ (M : ℝ) := by
      have h1 : S.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hS
      rw [Nat.card_Icc] at h1
      have h2 : S.card ≤ M := by omega
      exact_mod_cast h2
    have hM_le : (M : ℝ) ≤ C' * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (C' * Real.exp (-c * Real.log (M : ℝ) ^ ε)) :=
            mul_le_mul_of_nonneg_left hprod_ge hMpos.le
        _ = C' * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by ring
    linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hk
  rcases eq_or_lt_of_le hk with rfl | h5
  · exact lift_eventually_to_all h1
  · exact lift_eventually_to_all (h2 k h5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2
