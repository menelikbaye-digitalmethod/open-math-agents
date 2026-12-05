import OMAStatements.S_mo_429192
import Mathlib

/-!
Proof of mo-429192. With `a_n = 1/((n+2)(n+1)^(s-1)) = ((n+1)/(n+2)) / (n+1)^s` and
`b_n = 1/((n+2)(n+1)^s)`, `a_n + b_n = 1/(n+1)^s`; both series are dominated by
`∑ 1/|(n+1)^s|`, so `F(s) + F(s+1) = ζ(s)` for `Re s > 1`. `F(2) = ∑ 1/((n+1)(n+2)) = 1` by
telescoping, and `F(n+1) = ζ(n) - F(n)` gives the alternating formula by induction.
-/

open OMA.S_mo_429192

namespace OMA.P_mo_429192

theorem summable_g {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
  have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  simpa [Nat.cast_add] using this

theorem a_eq (s : ℂ) (n : ℕ) :
    1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1)) =
      (((n : ℂ) + 1) / ((n : ℂ) + 2)) * (1 / ((n : ℂ) + 1) ^ s) := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  have h2 : ((n : ℂ) + 2) ≠ 0 := by norm_cast
  rw [Complex.cpow_sub _ _ h1, Complex.cpow_one]
  have h3 : ((n : ℂ) + 1) ^ s ≠ 0 := by simp [h1]
  field_simp

theorem coef_norm (n : ℕ) : ‖((n : ℂ) + 1) / ((n : ℂ) + 2)‖ ≤ 1 := by
  have e : ((n : ℂ) + 1) / ((n : ℂ) + 2) = (((n + 1 : ℝ) / (n + 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_one (by positivity)]
  linarith

theorem summable_F {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) := by
  refine Summable.of_norm_bounded (summable_g hs).norm fun n => ?_
  rw [a_eq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coef_norm n)

theorem summable_F1 {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1))) := by
  have : 1 < (s + 1).re := by simp; linarith
  exact summable_F this

theorem zeta_eq {s : ℂ} (hs : 1 < s.re) : riemannZeta s = F s + F (s + 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  unfold F
  rw [← (summable_F hs).tsum_add (summable_F1 hs)]
  refine tsum_congr fun n => ?_
  rw [a_eq, add_sub_cancel_right]
  have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  have h2 : ((n : ℂ) + 2) ≠ 0 := by norm_cast
  have h3 : ((n : ℂ) + 1) ^ s ≠ 0 := by simp [h1]
  field_simp
  ring

theorem partial_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℂ) / (((n : ℂ) + 2) * ((n : ℂ) + 1)) = 1 - 1 / ((N : ℂ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show ((N + 1 : ℕ) : ℂ) + 1 = (N : ℂ) + 2 by push_cast; ring]
    have h1 : ((N : ℂ) + 1) ≠ 0 := by norm_cast
    have h2 : ((N : ℂ) + 2) ≠ 0 := by norm_cast
    field_simp
    ring

theorem F_two : F (2 : ℕ) = 1 := by
  unfold F
  have e : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (((2 : ℕ) : ℂ) - 1)) =
      1 / (((n : ℂ) + 2) * ((n : ℂ) + 1)) := by
    intro n
    have : ((2 : ℕ) : ℂ) - 1 = 1 := by push_cast; ring
    rw [this, Complex.cpow_one]
  simp_rw [e]
  have hsum : Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1))) := by
    have := summable_F (s := 2) (by simp)
    refine this.congr fun n => ?_
    have : (2 : ℂ) - 1 = 1 := by ring
    rw [this, Complex.cpow_one]
  have ht := hsum.hasSum.tendsto_sum_nat
  simp_rw [partial_sum] at ht
  have hl : Filter.Tendsto (fun N : ℕ => 1 - 1 / ((N : ℂ) + 1)) Filter.atTop (nhds 1) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
  exact tendsto_nhds_unique ht hl

end OMA.P_mo_429192

open OMA.P_mo_429192 in
theorem OMA.solution : type_of% @OMA.S_mo_429192.main := by
  refine ⟨fun s hs => zeta_eq hs, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [F_two]; simp
  | succ n hn ih =>
    have hz := zeta_eq (s := (n : ℂ)) (by simp; exact_mod_cast hn)
    have e : F ((n + 1 : ℕ) : ℂ) = riemannZeta n - F n := by
      push_cast; rw [hz]; ring
    rw [e, ih, Finset.sum_Ico_succ_top hn]
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hs : ∀ k : ℕ, (-1 : ℂ) ^ (n + 1 + k + 1) = -((-1 : ℂ) ^ (n + k + 1)) := by
      intro k; ring
    simp_rw [hs]
    simp only [neg_mul, Finset.sum_neg_distrib]
    have : (-1 : ℂ) ^ (n + n + 1) = -(((-1 : ℂ) ^ n) ^ 2) := by ring
    rw [this, hsq]
    ring
