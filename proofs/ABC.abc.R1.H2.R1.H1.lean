import OMAReductions.R_ABC_abc_R1_H2_R1
import Mathlib

/-!
# ABC.abc.R1.H2.R1.H1: integer moment bounds give every real exponent

Take m ≥ 1 with 1/m < ε. From (2X)^m ≤ r^(2m+2), 2X ≤ r^(2 + 2/m) ≤ r^(2 + 2ε) = (r^(1+ε))^2, as r ≥ 1.
-/

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m := m0 + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hm0R : (0 : ℝ) < m := by positivity
  have hmε : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm0R]
    rw [div_lt_iff₀ hε] at hm0
    have : (m0 : ℝ) < m := by rw [hmdef]; push_cast; linarith
    nlinarith
  obtain ⟨B, hB⟩ := h m hm
  refine ⟨B, fun X z Y hz hXz hBr heq hroots => ?_⟩
  have hb := hB X z Y hz hXz hBr heq hroots
  set r := ABC.radical z with hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : (0 : ℝ) < r := by linarith
  have hR : ((2 * (X : ℝ))) ^ m ≤ (r : ℝ) ^ (2 * m + 2) := by exact_mod_cast hb
  have hY : ((r : ℝ) ^ (2 + 2 / (m : ℝ))) ^ m = (r : ℝ) ^ (2 * m + 2) := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ (2 + 2 / (m : ℝ))), ← Real.rpow_mul hr0.le,
      ← Real.rpow_natCast (r : ℝ) (2 * m + 2)]
    congr 1
    push_cast
    field_simp
  rw [← hY] at hR
  have h1 : 2 * (X : ℝ) ≤ (r : ℝ) ^ (2 + 2 / (m : ℝ)) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp hR
  have h2 : (r : ℝ) ^ (2 + 2 / (m : ℝ)) ≤ (r : ℝ) ^ (2 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by
      have : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
      linarith)
  have h3 : ((r : ℝ) ^ (1 + ε)) ^ 2 = (r : ℝ) ^ (2 + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  rw [h3]
  linarith
