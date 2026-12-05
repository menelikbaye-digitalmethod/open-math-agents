import OMAReductions.R_OeisA71532_conjecture3_R1

/-!
# Separate dyadic endpoints from oscillation within each shell

For the convergence step of A071532, first restrict the normalized sums to
indices that are powers of two. The other hypothesis controls the raw
increment from the left endpoint of each dyadic shell, in units of log² n.
The two logarithmic normalizations agree asymptotically because the shell
endpoint is at most a factor of two from n.
-/

namespace OMA.R_OeisA71532_conjecture3_R1_H1_R1

open Filter Topology OeisA71532

/-- Normalized convergence is determined by dyadic endpoints and the raw
oscillation within one dyadic shell. -/
private theorem tendsto_of_dyadic_shells (a : ℕ → ℝ) (C : ℝ)
    (h : Tendsto (fun k : ℕ => a (2 ^ k) / Real.log ((2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 C))
    (osc : Tendsto (fun n : ℕ => (a n - a (2 ^ n.log2)) / Real.log (n : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => a n / Real.log (n : ℝ) ^ 2) atTop (𝓝 C) := by
  let p (n : ℕ) := 2 ^ n.log2
  have top : Tendsto Nat.log2 atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2 ^ k : ℕ)] with n hn
    have hp : 0 < (2 ^ k : ℕ) := by positivity
    exact (Nat.le_log2 (Nat.ne_of_gt (hp.trans_le hn))).mpr hn
  have ends :
      Tendsto (fun n : ℕ => a (p n) / Real.log (p n : ℝ) ^ 2) atTop (𝓝 C) := h.comp top
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have upper : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hi
  have gap :
      Tendsto (fun n : ℕ => (Real.log (n : ℝ) - Real.log (p n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have le : p n ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp le_rfl
      have hp : 0 < p n := by dsimp [p]; positivity
      have l : Real.log (p n : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast le)
      have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      exact div_nonneg (sub_nonneg.mpr l) (Real.log_nonneg hn'.le)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have bound : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega)
      rw [pow_succ'] at bound
      have hpos : (0 : ℝ) < n := by positivity
      have lc : Real.log (n : ℝ) ≤ Real.log (2 * (p n : ℝ)) := by
        apply Real.log_le_log hpos
        exact_mod_cast bound.le
      have hp : (p n : ℝ) ≠ 0 := by dsimp [p]; positivity
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp] at lc
      have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg hn'.le)
  have scale :
      Tendsto (fun n : ℕ => Real.log (p n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have tmp : Tendsto (fun n : ℕ => 1 -
        (Real.log (n : ℝ) - Real.log (p n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub gap
    apply tmp.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    rw [sub_div, div_self ne, sub_sub_cancel]
  have res :
      Tendsto (fun n : ℕ => a (p n) / Real.log (p n : ℝ) ^ 2 *
          (Real.log (p n : ℝ) / Real.log (n : ℝ)) ^ 2 +
        (a n - a (p n)) / Real.log (n : ℝ) ^ 2) atTop (𝓝 C) := by
    simpa only [one_pow, mul_one, add_zero] using (ends.mul (scale.pow 2)).add osc
  apply res.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have h₁ : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hp2 : 2 ≤ p n := by
    have l : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
    simpa [p] using Nat.pow_le_pow_right (by decide : 0 < 2) l
  have h₂ : Real.log (p n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < p n by omega))).ne'
  rw [div_pow, sub_div]
  field_simp
  linarith

/-- Convergence of the normalized sums on powers of two. -/
def H1 : Prop :=
  ∃ C : ℝ, Tendsto (fun k : ℕ =>
    (a (2 ^ k) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 C)

/-- The raw increment from the start of the current dyadic shell is negligible. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => ((a n : ℝ) - (a (2 ^ n.log2) : ℝ)) / Real.log (n : ℝ) ^ 2)
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_OeisA71532_conjecture3_R1.H1 := by
  rintro ⟨C, hC⟩ hosc
  exact ⟨C, tendsto_of_dyadic_shells (fun n => (a n : ℝ)) C hC hosc⟩

end OMA.R_OeisA71532_conjecture3_R1_H1_R1
