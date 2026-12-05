import OMAStatements.S_mo_432359
import Mathlib

namespace MO432359
open OMA.S_mo_432359
open scoped NNReal BigOperators Nat

private noncomputable def coeff (n : ℕ) : ℝ :=
  (if n % 2 = 0 then 1 else if n % 4 = 1 then 2 else 0) / n !

private theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split_ifs <;> positivity

private theorem coeff_bound (n : ℕ) : coeff n ≤ 2 / (n ! : ℝ) := by
  unfold coeff
  split_ifs <;> gcongr <;> norm_num

private theorem series (z : ℂ) :
    HasSum (fun n : ℕ => (coeff n : ℂ) * z^n) (Complex.exp z + Complex.sin z) := by
  rw [Complex.sin, Complex.exp_eq_exp_ℂ]
  have h := (NormedSpace.expSeries_div_hasSum_exp z).add
    ((((NormedSpace.expSeries_div_hasSum_exp (-z * Complex.I)).sub
      (NormedSpace.expSeries_div_hasSum_exp (z * Complex.I))).mul_right Complex.I).div_const 2)
  apply h.congr_fun
  intro n
  have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hnI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, hI]; norm_num
  have he : (-z * Complex.I)^n = (-Complex.I)^n * z^n := by rw [neg_mul, ← mul_neg, mul_comm z, mul_pow]
  rw [he, mul_pow, pow_eq_pow_mod n hI, pow_eq_pow_mod n hnI]
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;>
    have hm2 : n % 2 = (n % 4) % 2 := by omega
  all_goals
    simp [coeff, hm2, hm, Complex.ofReal_div, pow_succ]
    ring <;> norm_num [Complex.I_sq] <;> ring

private theorem upper (z : ℂ) (hz : ‖z‖ = 1) : objective z ≤ objective 1 := by
  have hh (n : ℕ) : ‖(coeff n : ℂ) * z^n‖ = coeff n := by
    simp [norm_pow, hz, abs_of_nonneg (coeff_nonneg n)]
  have h₁ := Complex.hasSum_re (series 1)
  have hc : HasSum coeff (Complex.exp 1 + Complex.sin 1).re := by
    simpa only [one_pow, mul_one, Complex.ofReal_re] using h₁
  have hn := norm_tsum_le_tsum_norm
    (show Summable (fun n => ‖(coeff n : ℂ) * z^n‖) by simpa only [hh] using hc.summable)
  rw [(series z).tsum_eq] at hn
  simp_rw [hh] at hn
  rw [hc.tsum_eq] at hn
  exact hn.trans (Complex.re_le_norm _)

private theorem endpoint_values :
    objective (-1) = Real.sin 1 - Real.exp (-1) ∧ objective 1 = Real.exp 1 + Real.sin 1 := by
  have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 by norm_num)
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
  have hn : Real.exp (-1) + Real.sin (-1) ≤ 0 := by rw [Real.sin_neg]; linarith
  have hp : 0 ≤ Real.exp 1 + Real.sin 1 := by linarith [Real.exp_pos 1]
  constructor
  · unfold objective
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, ← Complex.ofReal_sin,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hn, Real.sin_neg]
    ring
  · unfold objective
    change ‖Complex.exp ((1 : ℝ) : ℂ) + Complex.sin ((1 : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sin, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hp]

private theorem net_certificate (X : Type) [MetricSpace X] (K : Set X)
    (hK : IsCompact K) (hne : K.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset X, s.Nonempty ∧ (↑s : Set X) ⊆ K ∧
      (∀ x ∈ K, ∃ y ∈ s, dist x y < δ) ∧
      ∀ (L : ℝ≥0) (f : X → ℝ), LipschitzOnWith L f K →
      ∃ lo ∈ s, ∃ hi ∈ s, (∀ y ∈ s, f lo ≤ f y ∧ f y ≤ f hi) ∧
        ∀ x ∈ K, f lo - L * δ ≤ f x ∧ f x ≤ f hi + L * δ := by
  obtain ⟨t, htK, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded δ hδ
  let s := htf.toFinset
  have hcover (x : X) (hx : x ∈ K) : ∃ y ∈ s, dist x y < δ := by
    have := hcov hx
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨y, hy, hxy⟩ := this
    exact ⟨y, by simpa [s] using hy, hxy⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, _⟩ := hcover x₀ hx₀
  have hs : s.Nonempty := ⟨y₀, hy₀⟩
  refine ⟨s, hs, by simpa [s] using htK, hcover, ?_⟩
  intro L f hf
  obtain ⟨lo, hlo, hmin⟩ := Finset.exists_min_image s f hs
  obtain ⟨hi, hhi, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨lo, hlo, hi, hhi, fun y hy => ⟨hmin y hy, hmax y hy⟩, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  have hyK : y ∈ K := htK (by simpa [s] using hy)
  have hd := hf.dist_le_mul x hx y hyK
  rw [Real.dist_eq, abs_le] at hd
  have hl : (L : ℝ) * dist x y ≤ L * δ :=
    mul_le_mul_of_nonneg_left hxy.le L.coe_nonneg
  constructor <;> linarith [hmin y hy, hmax y hy]

private theorem lipschitz_modulus (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (f : E → ℂ) (L : ℝ≥0) (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hf : ∀ x ∈ K, ‖fderiv ℝ f x‖₊ ≤ L) :
    LipschitzOnWith L (fun x => ‖f x‖) K := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hb := (hK.lipschitzOnWith_of_nnnorm_fderiv_le hd hf).dist_le_mul x hx y hy
  exact (dist_norm_norm_le (f x) (f y)).trans (by simpa [dist_eq_norm] using hb)

private theorem unit_norm_sub_one_sq (w : ℂ) (hw : ‖w‖ = 1) :
    ‖w - 1‖^2 = 2 * (1 - w.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    hw, Complex.normSq_one]
  simp
  ring

private theorem power_diff (w : ℂ) (hw : ‖w‖ = 1) (m : ℕ) :
    ‖w^m - 1‖ ≤ m * ‖w - 1‖ := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [show w^(m+1) - 1 = (w^m - 1)*w + (w - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(w^m - 1)*w‖ + ‖w - 1‖ := norm_add_le _ _
      _ ≤ (m+1 : ℕ) * ‖w - 1‖ := by
        rw [norm_mul, hw, mul_one, Nat.cast_succ, add_mul, one_mul]
        gcongr

private theorem re_power_diff (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    |(z^m).re - ((-1 : ℂ)^m).re| ≤ (m : ℝ)^2 * (1 + z.re) := by
  let w := -z
  have hw : ‖w‖ = 1 := by simpa [w] using hz
  have hwp : ‖w^m‖ = 1 := by simp [norm_pow, hw]
  have hh := power_diff w hw m
  have hs : ‖w^m - 1‖^2 ≤ ((m : ℝ)*‖w - 1‖)^2 := by
    gcongr
  rw [mul_pow, unit_norm_sub_one_sq _ hwp, unit_norm_sub_one_sq _ hw] at hs
  have hrew : (w^m).re ≤ 1 := (Complex.re_le_norm _).trans_eq hwp
  have hp : z^m = (-1 : ℂ)^m * w^m := by rw [← mul_pow]; simp [w]
  have he : (z^m).re - ((-1 : ℂ)^m).re = (-1 : ℝ)^m * ((w^m).re - 1) := by
    have hneg : (-1 : ℂ)^m = (((-1 : ℝ)^m : ℝ) : ℂ) := by norm_cast
    rw [hp, hneg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_sub, mul_one]
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonpos (by linarith)]
  change 2 * (1 - (w^m).re) ≤ (m : ℝ)^2 * (2 * (1 - -z.re)) at hs
  linarith

private theorem tail_coeff_bound (n : ℕ) :
    coeff (n+5) * (n+4 : ℝ)^2 ≤ (1/3 : ℝ) * (1/2 : ℝ)^n := by
  have hf : (6 : ℝ) * 2^n ≤ ( (n+3)! : ℝ) := by
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n hn =>
      rw [show n+1+3 = (n+3)+1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hx : (2 : ℝ) ≤ ((n+3+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n+3+1)
      calc
        _ = 2 * (6 * 2^n) := by ring
        _ ≤ 2 * ((n+3)! : ℝ) := by gcongr
        _ ≤ _ := by gcongr
  have hfact (k : ℕ) : 0 < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc
    _ ≤ (2 / ((n+5)! : ℝ)) * (n+4 : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (coeff_bound _) (sq_nonneg _)
    _ ≤ 2 / ((n+3)! : ℝ) := by
      rw [show n+5 = (n+3)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      apply (le_div_iff₀ (hfact _)).2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (show 0 ≤ ((n+3)! : ℝ) by positivity)]
    _ ≤ 2 / (6 * (2 : ℝ)^n) := by gcongr
    _ = _ := by rw [div_pow]; ring

private theorem projected_coeff {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    (((coeff (m+1) : ℂ) * z^(m+1)) * star z).re = coeff (m+1) * (z^m).re := by
  rw [pow_succ, mul_assoc, mul_assoc, Complex.star_def, Complex.mul_conj',
    hz, Complex.ofReal_one, one_pow, mul_one, Complex.mul_re]
  simp

private theorem projected_series {z : ℂ} (hz : ‖z‖ = 1) :
    ((Complex.exp z + Complex.sin z) * star z).re =
      2 + (3/2 : ℝ) * z.re + (z^3).re / 24 + ∑' n : ℕ, coeff (n+5) * (z^(n+4)).re := by
  have hs := Complex.hasSum_re ((series z).mul_right (star z))
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 5]
  have h₀ : ((((coeff 0 : ℂ) * z^0) * star z)).re = z.re := by simp [coeff]
  have h₁ : coeff 1 = 2 := by norm_num [coeff, Nat.factorial]
  have h₂ : coeff 2 = 1/2 := by norm_num [coeff, Nat.factorial]
  have h₃ : coeff 3 = 0 := by norm_num [coeff, Nat.factorial]
  have h₄ : coeff 4 = 1/24 := by norm_num [coeff, Nat.factorial]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀]
  rw [show (∑' n : ℕ, (((coeff (n+5) : ℂ) * z^(n+5)) * star z).re) =
      ∑' n : ℕ, coeff (n+5) * (z^(n+4)).re by
    apply tsum_congr
    intro n
    exact projected_coeff hz (n+4)]
  rw [projected_coeff hz 0, projected_coeff hz 1, projected_coeff hz 2, projected_coeff hz 3]
  norm_num [h₁, h₂, h₃, h₄]
  ring

private theorem projected_tail_summable {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun n : ℕ => coeff (n+5) * (z^(n+4)).re) := by
  have hs := Complex.hasSum_re ((series z).mul_right (star z))
  exact (summable_nat_add_iff 5).mpr hs.summable |>.congr
    fun n => projected_coeff hz (n+4)

private theorem lower (z : ℂ) (hz : ‖z‖ = 1) :
    objective (-1) ≤ objective z := by
  have hneg : ‖(-1 : ℂ)‖ = 1 := by norm_num
  have hcre : 0 ≤ 1 + z.re := by
    have h := Complex.abs_re_le_norm z
    rw [hz, abs_le] at h
    linarith [h.1]
  have htail :
      (∑' n : ℕ, coeff (n+5) * ((-1 : ℂ)^(n+4)).re) -
        (∑' n : ℕ, coeff (n+5) * (z^(n+4)).re) ≤ (2/3 : ℝ) * (1 + z.re) := by
    let g (n : ℕ) : ℝ := (1/3 : ℝ) * (1/2 : ℝ)^n * (1 + z.re)
    have hgs : HasSum g ((2/3 : ℝ) * (1 + z.re)) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
      have hh := (h.mul_left (1/3 : ℝ)).mul_right (1 + z.re)
      rw [show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num, show (1/3 : ℝ) * 2 = 2/3 by norm_num] at hh
      exact hh
    rw [← (projected_tail_summable hneg).tsum_sub (projected_tail_summable hz), ← hgs.tsum_eq]
    refine ((projected_tail_summable hneg).sub (projected_tail_summable hz)).tsum_le_tsum ?_ hgs.summable
    intro n
    have hh := re_power_diff z hz (n+4)
    push_cast at hh
    have hp := coeff_nonneg (n+5)
    calc
      _ = coeff (n+5) * (((-1 : ℂ)^(n+4)).re - (z^(n+4)).re) := by ring
      _ ≤ coeff (n+5) * |(z^(n+4)).re - ((-1 : ℂ)^(n+4)).re| := by
        gcongr
        linarith [neg_abs_le ((z^(n+4)).re - ((-1 : ℂ)^(n+4)).re)]
      _ ≤ coeff (n+5) * ((n+4 : ℝ)^2 * (1 + z.re)) :=
        mul_le_mul_of_nonneg_left hh hp
      _ = (coeff (n+5) * (n+4 : ℝ)^2) * (1 + z.re) := by ring
      _ ≤ g n := mul_le_mul_of_nonneg_right (tail_coeff_bound n) hcre
  have hc3 : -(1 : ℝ) ≤ (z^3).re := by
    have hh := Complex.abs_re_le_norm (z^3)
    rw [norm_pow, hz, one_pow, abs_le] at hh
    exact hh.1
  have hproj :
      ((Complex.exp (-1) + Complex.sin (-1)) * star (-1 : ℂ)).re ≤
        ((Complex.exp z + Complex.sin z) * star z).re := by
    rw [projected_series hz, projected_series hneg]
    rw [show ((-1 : ℂ)^3).re = -1 by norm_num [Complex.neg_re],
      show (-1 : ℂ).re = -1 by simp]
    linarith
  have hend :
      ((Complex.exp (-1) + Complex.sin (-1)) * star (-1 : ℂ)).re = objective (-1) := by
    rw [endpoint_values.1]
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, ← Complex.ofReal_sin,
      ← Complex.ofReal_add, show star (((-1 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) by simp,
      ← Complex.ofReal_mul, Complex.ofReal_re, Real.sin_neg]
    ring
  rw [hend] at hproj
  refine hproj.trans ((Complex.re_le_norm _).trans_eq ?_)
  simp [objective, hz]

end MO432359

theorem OMA.solution : type_of% @OMA.S_mo_432359.main := by
  exact ⟨⟨MO432359.endpoint_values.1, MO432359.endpoint_values.2,
    fun z hz => ⟨MO432359.lower z hz, MO432359.upper z hz⟩⟩,
    MO432359.net_certificate, MO432359.lipschitz_modulus⟩
