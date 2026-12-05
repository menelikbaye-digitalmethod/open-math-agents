import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1
import Mathlib

/-!
# CramerConjecture.cramer_conjecture.variants.limsup_eq_one.R1.H1.R1.H1: integer ratios give every ε

Take k > 1/ε. Eventually k g ≤ (k + 1) L with L = (log p_n)^2 ≥ 0, so g / L ≤ (1 + 1/k) ≤ 1 + ε
(and g / 0 = 0 when L = 0).
-/

theorem OMA.solution :
    OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h (k0 + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hb := hN n hn
  unfold CramerConjecture.cramerRatio
  have hk : (0 : ℝ) < ((k0 + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 ≤ ε * ((k0 + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hε] at hk0
    push_cast; linarith
  set L := Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2 with hL
  have hL0 : 0 ≤ L := sq_nonneg _
  rcases hL0.lt_or_eq with hLp | hLz
  · rw [div_le_iff₀ hLp]
    have hg0 : (0 : ℝ) ≤ (primeGap n : ℝ) := Nat.cast_nonneg _
    nlinarith
  · rw [← hLz, div_zero]; linarith
