import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2
import Mathlib

-- READY step Erdos1072.erdos_1072.variants.littleo.R2.H1 | PR 115257 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s7x

theorem log_lt_log2_succ (x : ℕ) (hx : 0 < x) :
    Real.log (x : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
  have h1 : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  have h2 : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast h1
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h3 := Real.log_lt_log hx' h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h5 : (0 : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) := by positivity
  push_cast at h3 h5 ⊢
  nlinarith

end LB3s7x

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h (⌈1 / ε⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun x hx => ?_⟩
  have hxN : x ≥ N := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hN x hxN
  set c := ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard with hc
  set L := Nat.log 2 x + 1 with hL
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlog : Real.log x < L := LB3s7x.log_lt_log2_succ x (by omega)
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2)
  have hb' : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * c * L ≤ x := by exact_mod_cast hb
  have hM : 1 / ε ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hcn : (0 : ℝ) ≤ c := by positivity
  have hLpos : (0 : ℝ) ≤ L := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcn, abs_of_nonneg (by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ hlogpos]
  have h1 : (c : ℝ) * Real.log x ≤ c * L := mul_le_mul_of_nonneg_left hlog.le hcn
  have h2 : (1 / ε) * (c * L) ≤ x := by
    calc (1 / ε) * (c * L) ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * (c * L) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * c * L := by ring
      _ ≤ x := hb'
  have h3 : c * L ≤ ε * x := by
    have := mul_le_mul_of_nonneg_left h2 hε.le
    calc c * (L : ℝ) = ε * ((1 / ε) * (c * L)) := by field_simp
      _ ≤ ε * x := this
  linarith
