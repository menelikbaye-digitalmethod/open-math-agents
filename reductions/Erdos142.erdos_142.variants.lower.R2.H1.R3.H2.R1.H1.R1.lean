import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1
import Mathlib

/-!
# The quasipolynomial bound for four-term progressions from powers of two

The step asks for constants `1 < A`, `0 < c` with
`r 4 N ≤ N * exp (-c * (log log N) ^ A)` for all large `N`. The function `r k N` is
monotone in `N`: a progression-free subset of `{1, ..., M}` is a progression-free subset
of `{1, ..., N}` when `M ≤ N` (`H1`, proved in a companion pull request). Given `N`, take
the power of two `2 ^ m` with `N < 2 ^ m ≤ 2 * N`. Then `r 4 N ≤ r 4 (2 ^ m)`, and a bound
of the same shape at `2 ^ m` transfers to `N`: the factor `2 ^ m / N ≤ 2` and the change
from `log log (2 ^ m)` to `log log N` are absorbed by halving the constant `c`.
`H2` is the remaining core: the same bound along the powers of two, `N = 2 ^ m`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1

open Erdos142 Filter Real

/-- Monotonicity of `r k N` in the interval length `N`. -/
def H1 : Prop :=
  ∀ k M N : ℕ, M ≤ N → r k M ≤ r k N

/-- The quasipolynomial bound for four-term progressions along the powers of two. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    (r 4 (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ m)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1.H1 := by
  intro hmono ⟨A, c, hA, hc, hev⟩
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hev
  set X : ℝ := max 1 (2 * Real.log 2 / c) with hX
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually (eventually_ge_atTop X), eventually_ge_atTop (2 ^ M0),
    eventually_ge_atTop 2] with N hLX hNM0 hN2
  set m : ℕ := Nat.log 2 N + 1 with hm
  have hNlt : N < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpow_le : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hm_ge : M0 ≤ m := by
    have : M0 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNM0
    omega
  have hb := hM0 m hm_ge
  have hr : (r 4 N : ℝ) ≤ (r 4 (2 ^ m) : ℝ) := by exact_mod_cast hmono 4 N (2 ^ m) hNlt.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h2m : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by
    have : 2 ^ m ≤ 2 * N := by rw [hm, pow_succ]; omega
    exact_mod_cast this
  have hNle : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hNlt.le
  set L : ℝ := Real.log (Real.log (N : ℝ)) with hL
  set Lm : ℝ := Real.log (Real.log ((2 : ℝ) ^ m)) with hLm
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLX
  have hL0 : 0 ≤ L := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hLLm : L ≤ Lm := by
    apply Real.log_le_log hlogN
    exact Real.log_le_log hNpos hNle
  have hpowA : L ^ A ≤ Lm ^ A := Real.rpow_le_rpow hL0 hLLm (by linarith)
  have hexp1 : Real.exp (-c * Lm ^ A) ≤ Real.exp (-c * L ^ A) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hLA : L ≤ L ^ A := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hA.le
    simpa [Real.rpow_one] using this
  have hlog2 : Real.log 2 ≤ c / 2 * L ^ A := by
    have h1 : 2 * Real.log 2 / c ≤ L := le_trans (le_max_right _ _) hLX
    have h2 : 2 * Real.log 2 ≤ c * L := by
      rw [div_le_iff₀ hc] at h1
      linarith
    nlinarith
  have hsplit : Real.exp (-c * L ^ A) = Real.exp (-(c / 2) * L ^ A) * Real.exp (-(c / 2) * L ^ A) := by
    rw [← Real.exp_add]
    ring_nf
  have htwo : 2 * Real.exp (-(c / 2) * L ^ A) ≤ 1 := by
    have h : Real.exp (Real.log 2) ≤ Real.exp (c / 2 * L ^ A) := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_log (by norm_num)] at h
    have hpos := Real.exp_pos (c / 2 * L ^ A)
    have hinv : Real.exp (-(c / 2) * L ^ A) = (Real.exp (c / 2 * L ^ A))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv]
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact h
  have hE := Real.exp_pos (-(c / 2) * L ^ A)
  calc (r 4 N : ℝ) ≤ (r 4 (2 ^ m) : ℝ) := hr
    _ ≤ (2 : ℝ) ^ m * Real.exp (-c * Lm ^ A) := by exact_mod_cast hb
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * L ^ A) :=
        mul_le_mul h2m hexp1 (Real.exp_pos _).le (by positivity)
    _ = (N : ℝ) * (2 * Real.exp (-(c / 2) * L ^ A)) * Real.exp (-(c / 2) * L ^ A) := by
        rw [hsplit]
        ring
    _ ≤ (N : ℝ) * 1 * Real.exp (-(c / 2) * L ^ A) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        exact mul_le_mul_of_nonneg_left htwo hNpos.le
    _ = (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
        rw [mul_one]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1
