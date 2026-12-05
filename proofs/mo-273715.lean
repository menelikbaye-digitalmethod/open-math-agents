import OMAStatements.S_mo_273715
import Mathlib

namespace MO273715

open OMA.S_mo_273715

/-! ### Section 1: Elementary rational bounds on `Real.log` via the `atanh` series -/

private lemma hasDerivAt_log_atanh {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    hd1.fun_div hd2 h2.ne'
  have hlog := hq.log (div_pos h1 h2).ne'
  convert hlog using 1
  field_simp [h1.ne', h2.ne', h12]
  ring

private lemma log_one_add_div_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (2 * t ^ 6 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have ht0 : -1 < t := by linarith [ht.1]
    have h1 := hasDerivAt_log_atanh ht0 ht1
    have ha : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv (by norm_num)
    have hc : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t :=
      ((hasDerivAt_pow 5 t).div_const (5 : ℝ)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
        (2 * (1 + t ^ 2 + t ^ 4)) t :=
      ((ha.fun_add hb).fun_add hc).const_mul 2
    refine (h1.fun_sub h2).congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    field_simp [hne]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
      exact div_nonneg (by positivity) hden.le
  have h0u := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0u
  dsimp only [f] at h0u
  linarith

private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - u ^ 2))) - Real.log ((1 + t) / (1 - t))
  have hu_den : 0 < 1 - u ^ 2 := by nlinarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 6 * (1 / (1 - u ^ 2) - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have ht0 : -1 < t := by linarith [ht.1]
    have h1 := hasDerivAt_log_atanh ht0 ht1
    have ha : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv (by norm_num)
    have hc : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t :=
      ((hasDerivAt_pow 5 t).div_const (5 : ℝ)).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun s : ℝ => s ^ 7 / (7 * (1 - u ^ 2))) (t ^ 6 / (1 - u ^ 2)) t :=
      ((hasDerivAt_pow 7 t).div_const (7 * (1 - u ^ 2))).congr_deriv (by
        norm_num; field_simp [hu_den.ne'])
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - u ^ 2))))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - u ^ 2))) t :=
      (((ha.fun_add hb).fun_add hc).fun_add hd).const_mul 2
    refine (h2.fun_sub h1).congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    field_simp [hu_den.ne', hne]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
      have hle : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hdiff : 0 ≤ 1 / (1 - u ^ 2) - 1 / (1 - t ^ 2) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hu_den hle)
      exact mul_nonneg (by positivity) hdiff
  have h0u := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0u
  dsimp only [g] at h0u
  linarith

private lemma log_rat_ge {x : ℝ} (hx : 1 ≤ x) :
    2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3 + ((x - 1) / (x + 1)) ^ 5 / 5) ≤ Real.log x := by
  have hx0 : 0 < x + 1 := by linarith
  have hu0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx0.le
  have hu1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx0]; linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hx0.ne']; ring
  conv_rhs => rw [← heq]
  exact log_one_add_div_one_sub_ge hu0 hu1

private lemma log_rat_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3 +
      ((x - 1) / (x + 1)) ^ 5 / 5 + ((x - 1) / (x + 1)) ^ 7 / (7 * (1 - ((x - 1) / (x + 1)) ^ 2))) := by
  have hx0 : 0 < x + 1 := by linarith
  have hu0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx0.le
  have hu1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx0]; linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hx0.ne']; ring
  conv_lhs => rw [← heq]
  exact log_one_add_div_one_sub_le hu0 hu1

/-! ### Section 2: Binary entropy, Gibbs inequality, and log-sum inequality -/

private noncomputable def binEnt (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

private lemma binEnt_symm (t : ℝ) : binEnt (1 - t) = binEnt t := by
  simp [binEnt, add_comm]

private lemma binEnt_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ binEnt t :=
  add_nonneg (Real.negMulLog_nonneg ht0 ht1) (Real.negMulLog_nonneg (by linarith) (by linarith))

private lemma entropy_fin2 (p : Fin 2 → ℝ) (hp : IsMass p) : entropy p = binEnt (p 0) := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hp1 : p 1 = 1 - p 0 := by linarith
  simp [entropy, binEnt, Fin.sum_univ_two, hp1]

private lemma gibbs_bin {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    binEnt x ≤ -x * Real.log r - (1 - x) * Real.log (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  by_cases h0 : x = 0
  · subst h0
    simp only [binEnt, Real.negMulLog_zero, sub_zero, Real.negMulLog_one, add_zero, neg_zero,
      zero_mul, one_mul, zero_sub]
    have : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1r.le (by linarith)
    linarith
  · by_cases h1 : x = 1
    · subst h1
      simp only [binEnt, Real.negMulLog_one, sub_self, Real.negMulLog_zero, add_zero, zero_mul,
        sub_zero]
      have : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
      linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have h1xpos : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 h1]
      have hl1 : Real.log (r / x) ≤ r / x - 1 := Real.log_le_sub_one_of_pos (div_pos hr0 hxpos)
      have hl2 : Real.log ((1 - r) / (1 - x)) ≤ (1 - r) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1r h1xpos)
      rw [Real.log_div hr0.ne' hxpos.ne'] at hl1
      rw [Real.log_div h1r.ne' h1xpos.ne'] at hl2
      have hm1 : x * (Real.log r - Real.log x) ≤ r - x := by
        have := mul_le_mul_of_nonneg_left hl1 hxpos.le
        have hEq : x * (r / x - 1) = r - x := by field_simp [hxpos.ne']
        linarith
      have hm2 : (1 - x) * (Real.log (1 - r) - Real.log (1 - x)) ≤ (1 - r) - (1 - x) := by
        have := mul_le_mul_of_nonneg_left hl2 h1xpos.le
        have hEq : (1 - x) * ((1 - r) / (1 - x) - 1) = (1 - r) - (1 - x) := by
          field_simp [h1xpos.ne']
        linarith
      simp only [binEnt, Real.negMulLog]
      linarith

private lemma binEnt_le_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEnt x ≤ Real.log 2 := by
  have h := gibbs_bin hx0 hx1 (r := 1 / 2) (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv] at h
  linarith

private lemma log_sum_bin {a A B : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    binEnt a + a * Real.log A + (1 - a) * Real.log B ≤ Real.log (A + B) := by
  have hAB : 0 < A + B := by linarith
  have hr0 : 0 < A / (A + B) := div_pos hA hAB
  have hr1 : A / (A + B) < 1 := by rw [div_lt_one hAB]; linarith
  have h1r : 1 - A / (A + B) = B / (A + B) := by field_simp [hAB.ne']; ring
  have hg := gibbs_bin ha0 ha1 hr0 hr1
  rw [h1r, Real.log_div hA.ne' hAB.ne', Real.log_div hB.ne' hAB.ne'] at hg
  linarith

private lemma divergence_fin2_nonneg {q p : Fin 2 → ℝ}
    (hq : IsMass q) (hp : IsMass p) (hsupp : ∀ x, p x = 0 → q x = 0) :
    0 ≤ divergence q p := by
  have hterm : ∀ x : Fin 2, q x - p x ≤ q x * (Real.log (q x) - Real.log (p x)) := by
    intro x
    have hqx : 0 ≤ q x := hq.1 x
    have hpx : 0 ≤ p x := hp.1 x
    by_cases hq0 : q x = 0
    · simp [hq0, hpx]
    · have hqpos : 0 < q x := lt_of_le_of_ne hqx (Ne.symm hq0)
      have hpne : p x ≠ 0 := fun hp0 => hq0 (hsupp x hp0)
      have hppos : 0 < p x := lt_of_le_of_ne hpx (Ne.symm hpne)
      have hl := Real.log_le_sub_one_of_pos (div_pos hppos hqpos)
      rw [Real.log_div hppos.ne' hqpos.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl hqpos.le
      have hEq : q x * (p x / q x - 1) = p x - q x := by field_simp [hqpos.ne']
      linarith
  have hsum : (∑ x : Fin 2, (q x - p x)) ≤ divergence q p :=
    Finset.sum_le_sum fun x _ => hterm x
  have hzero : (∑ x : Fin 2, (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
  linarith

private lemma gain_fin2_le_log_two {p : Fin 2 → Fin 2 → ℝ} {post : Fin 2 → ℝ} {q : Fin 2 → Fin 2 → ℝ}
    (hp : ∀ y, IsMass (p y)) (hpost : IsMass post) (hq : Allowed p q) :
    gain p post q ≤ Real.log 2 := by
  have hmarg : IsMass (fun x => ∑ y : Fin 2, post y * q y x) := by
    refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hpost.1 y) ((hq y).1.1 x), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hq _).1.2, mul_one]
    exact hpost.2
  have hH : entropy (fun x => ∑ y : Fin 2, post y * q y x) ≤ Real.log 2 := by
    rw [entropy_fin2 _ hmarg]
    have h0 : 0 ≤ ∑ y : Fin 2, post y * q y 0 := hmarg.1 0
    have h1_nonneg : 0 ≤ ∑ y : Fin 2, post y * q y 1 := hmarg.1 1
    have hsum : (∑ y : Fin 2, post y * q y 0) + (∑ y : Fin 2, post y * q y 1) = 1 := by
      simpa [Fin.sum_univ_two] using hmarg.2
    exact binEnt_le_log_two h0 (by linarith)
  have hD : 0 ≤ ∑ y : Fin 2, post y * divergence (q y) (p y) :=
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (hpost.1 y) (divergence_fin2_nonneg (hq y).1 (hp y) (hq y).2)
  dsimp only [gain]
  linarith

/-! ### Section 3: The BSC(1/16) counterexample and the `aMinus` upper bound -/

private noncomputable def prior₀ : Fin 2 → ℝ := fun _ => 1 / 2

private noncomputable def p₀ : Fin 2 → Fin 2 → ℝ := fun y x => if y = x then 15 / 16 else 1 / 16

private noncomputable def budget₀ : ℝ := Real.log 2 - binEnt (1 / 8)

private lemma prior₀_mass : IsMass prior₀ := by
  refine ⟨fun _ => by norm_num [prior₀], ?_⟩
  simp only [prior₀, Fin.sum_univ_two]
  norm_num

private lemma p₀_mass : ∀ y : Fin 2, IsMass (p₀ y) := by
  intro y
  fin_cases y <;>
  · refine ⟨fun x => by fin_cases x <;> norm_num [p₀], ?_⟩
    simp only [p₀, Fin.sum_univ_two]
    norm_num

private lemma entropy_prior₀ : entropy prior₀ = Real.log 2 := by
  rw [entropy_fin2 prior₀ prior₀_mass]
  simp only [prior₀, binEnt, Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

private lemma log_2_bounds : (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_8_div_7_bounds : (0.133530 : ℝ) < Real.log (8 / 7) ∧ Real.log (8 / 7) < 0.133532 := by
  have hge := log_rat_ge (x := (8 : ℝ) / 7) (by norm_num)
  have hle := log_rat_le (x := (8 : ℝ) / 7) (by norm_num)
  constructor <;> linarith

private lemma binEnt_one_eighth_bounds : (0.376768 : ℝ) < binEnt (1 / 8) ∧ binEnt (1 / 8) < 0.376773 := by
  have hEq : binEnt (1 / 8) = 3 / 8 * Real.log 2 + 7 / 8 * Real.log (8 / 7) := by
    have h78 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
    have hl1 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hl2 : Real.log (7 / 8 : ℝ) = -Real.log (8 / 7) := by
      have : (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    simp only [binEnt, Real.negMulLog, h78, hl1, hl2]
    ring
  rw [hEq]
  have ⟨h2l, h2u⟩ := log_2_bounds
  have ⟨h87l, h87u⟩ := log_8_div_7_bounds
  constructor <;> linarith

private lemma budget₀_pos : 0 < budget₀ := by
  dsimp only [budget₀]
  linarith [log_2_bounds.1, binEnt_one_eighth_bounds.2]

private noncomputable def aux₀_post (u y : Fin 2) : ℝ := if u = y then 1 / 8 else 7 / 8

private lemma aux₀_post_mass (u : Fin 2) : IsMass (aux₀_post u) := by
  fin_cases u <;>
  · refine ⟨fun y => by fin_cases y <;> norm_num [aux₀_post], ?_⟩
    simp only [aux₀_post, Fin.sum_univ_two]
    norm_num

private noncomputable def aux₀ : Auxiliary prior₀ where
  size := 2
  weight := fun _ => 1 / 2
  posterior := aux₀_post
  weight_mass := by
    refine ⟨fun _ => by norm_num, ?_⟩
    simp only [Fin.sum_univ_two]; norm_num
  posterior_mass := aux₀_post_mass
  barycenter := by
    intro y
    fin_cases y <;>
    · simp only [Fin.sum_univ_two, aux₀_post, prior₀]; norm_num

private lemma rate_aux₀ : rate aux₀ = budget₀ := by
  dsimp only [rate, budget₀]
  rw [entropy_prior₀]
  have he0 : entropy (aux₀_post 0) = binEnt (1 / 8) := by
    rw [entropy_fin2 _ (aux₀_post_mass 0)]
    simp [aux₀_post]
  have he1 : entropy (aux₀_post 1) = binEnt (1 / 8) := by
    rw [entropy_fin2 _ (aux₀_post_mass 1)]
    have h78 : aux₀_post 1 0 = 1 - 1 / 8 := by simp [aux₀_post]; norm_num
    rw [h78]
    exact binEnt_symm (1 / 8)
  change Real.log 2 - ∑ u : Fin 2, (1 / 2 : ℝ) * entropy (aux₀_post u) = Real.log 2 - binEnt (1 / 8)
  simp only [Fin.sum_univ_two, he0, he1]
  ring

private lemma rpow_three_seven_eighths_ge : (2614 / 1000 : ℝ) ≤ (3 : ℝ) ^ (7 / 8 : ℝ) := by
  have h1 : (2614 / 1000 : ℝ) ^ (8 : ℕ) ≤ ((3 : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (7 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]
    have h7 : (7 / 8 : ℝ) * (8 : ℕ) = (7 : ℕ) := by norm_num
    rw [h7, Real.rpow_natCast]
    norm_num
  have hpos2 : (0 : ℝ) ≤ (3 : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hlt
  push Not at hlt
  have h2 := pow_lt_pow_left₀ hlt hpos2 (by norm_num : (8 : ℕ) ≠ 0)
  linarith

private lemma rpow_three_one_eighth_ge : (1147 / 1000 : ℝ) ≤ (3 : ℝ) ^ (1 / 8 : ℝ) := by
  have h1 : (1147 / 1000 : ℝ) ^ (8 : ℕ) ≤ ((3 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]
    have h1' : (1 / 8 : ℝ) * (8 : ℕ) = 1 := by norm_num
    rw [h1', Real.rpow_one]
    norm_num
  have hpos2 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hlt
  push Not at hlt
  have h2 := pow_lt_pow_left₀ hlt hpos2 (by norm_num : (8 : ℕ) ≠ 0)
  linarith

private lemma minus_aux₀_le (q : Fin 2 → Fin 2 → ℝ) (hq : Allowed p₀ q) :
    (∑ u : Fin aux₀.size, aux₀.weight u * gain p₀ (aux₀.posterior u) q) ≤ 5024 / 10000 := by
  change (∑ u : Fin 2, (1 / 2 : ℝ) * gain p₀ (aux₀_post u) q) ≤ 5024 / 10000
  set a : ℝ := q 0 0
  set b : ℝ := q 1 1
  have ha0 : 0 ≤ a := (hq 0).1.1 0
  have ha1 : a ≤ 1 := by
    have hsum := (hq 0).1.2; simp only [Fin.sum_univ_two] at hsum; linarith [(hq 0).1.1 1]
  have hb0 : 0 ≤ b := (hq 1).1.1 1
  have hb1 : b ≤ 1 := by
    have hsum := (hq 1).1.2; simp only [Fin.sum_univ_two] at hsum; linarith [(hq 1).1.1 0]
  have hq01 : q 0 1 = 1 - a := by
    have hsum := (hq 0).1.2; simp only [Fin.sum_univ_two] at hsum; linarith
  have hq10 : q 1 0 = 1 - b := by
    have hsum := (hq 1).1.2; simp only [Fin.sum_univ_two] at hsum; linarith
  have hmarg0 : IsMass (fun x => ∑ y : Fin 2, aux₀_post 0 y * q y x) := by
    refine ⟨fun x => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((aux₀_post_mass 0).1 y) ((hq y).1.1 x), ?_⟩
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hq _).1.2, mul_one]
    exact (aux₀_post_mass 0).2
  have hmarg1 : IsMass (fun x => ∑ y : Fin 2, aux₀_post 1 y * q y x) := by
    refine ⟨fun x => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((aux₀_post_mass 1).1 y) ((hq y).1.1 x), ?_⟩
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hq _).1.2, mul_one]
    exact (aux₀_post_mass 1).2
  have hH0 : entropy (fun x => ∑ y : Fin 2, aux₀_post 0 y * q y x) ≤
      -(1 / 8 * a + 7 / 8 * (1 - b)) * Real.log (1 / 4) -
      (1 - (1 / 8 * a + 7 / 8 * (1 - b))) * Real.log (3 / 4) := by
    rw [entropy_fin2 _ hmarg0]
    have hx0 : 0 ≤ 1 / 8 * a + 7 / 8 * (1 - b) := by linarith
    have hx1 : 1 / 8 * a + 7 / 8 * (1 - b) ≤ 1 := by linarith
    have hg := gibbs_bin hx0 hx1 (r := 1 / 4) (by norm_num) (by norm_num)
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34] at hg
    have hm0 : (∑ y : Fin 2, aux₀_post 0 y * q y 0) = 1 / 8 * a + 7 / 8 * (1 - b) := by
      simp [Fin.sum_univ_two, aux₀_post, a, hq10]
    rwa [hm0]
  have hH1 : entropy (fun x => ∑ y : Fin 2, aux₀_post 1 y * q y x) ≤
      -(7 / 8 * a + 1 / 8 * (1 - b)) * Real.log (3 / 4) -
      (1 - (7 / 8 * a + 1 / 8 * (1 - b))) * Real.log (1 / 4) := by
    rw [entropy_fin2 _ hmarg1]
    have hx0 : 0 ≤ 7 / 8 * a + 1 / 8 * (1 - b) := by linarith
    have hx1 : 7 / 8 * a + 1 / 8 * (1 - b) ≤ 1 := by linarith
    have hg := gibbs_bin hx0 hx1 (r := 3 / 4) (by norm_num) (by norm_num)
    have h14 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h14] at hg
    have hm1 : (∑ y : Fin 2, aux₀_post 1 y * q y 0) = 7 / 8 * a + 1 / 8 * (1 - b) := by
      simp [Fin.sum_univ_two, aux₀_post, a, hq10]
    rwa [hm1]
  let A : ℝ := (15 / 16) / ((3 : ℝ) ^ (7 / 8 : ℝ) / 4)
  let B : ℝ := (1 / 16) / ((3 : ℝ) ^ (1 / 8 : ℝ) / 4)
  have h378 : 0 < (3 : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h318 : 0 < (3 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hApos : 0 < A := div_pos (by norm_num) (by positivity)
  have hBpos : 0 < B := div_pos (by norm_num) (by positivity)
  have h14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
  have h34 : Real.log (3 / 4 : ℝ) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have hlogA : Real.log A = Real.log (15 / 16) - (1 / 8 * Real.log (1 / 4) + 7 / 8 * Real.log (3 / 4)) := by
    dsimp only [A]
    rw [Real.log_div (by norm_num) (by positivity), Real.log_div h378.ne' (by norm_num),
      Real.log_rpow (by norm_num), h14, h34]
    ring
  have hlogB : Real.log B = Real.log (1 / 16) - (1 / 8 * Real.log (3 / 4) + 7 / 8 * Real.log (1 / 4)) := by
    dsimp only [B]
    rw [Real.log_div (by norm_num) (by positivity), Real.log_div h318.ne' (by norm_num),
      Real.log_rpow (by norm_num), h14, h34]
    ring
  have hD0 : divergence (q 0) (p₀ 0) =
      -binEnt a - a * Real.log (15 / 16) - (1 - a) * Real.log (1 / 16) := by
    simp only [divergence, Fin.sum_univ_two, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      a, hq01, binEnt, Real.negMulLog]
    ring
  have hD1 : divergence (q 1) (p₀ 1) =
      -binEnt b - b * Real.log (15 / 16) - (1 - b) * Real.log (1 / 16) := by
    simp only [divergence, Fin.sum_univ_two, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      b, hq10, binEnt, Real.negMulLog]
    ring
  have hLHS : (∑ u : Fin 2, (1 / 2 : ℝ) * gain p₀ (aux₀_post u) q) =
      1 / 2 * entropy (fun x => ∑ y : Fin 2, aux₀_post 0 y * q y x) +
      1 / 2 * entropy (fun x => ∑ y : Fin 2, aux₀_post 1 y * q y x) -
      1 / 2 * divergence (q 0) (p₀ 0) - 1 / 2 * divergence (q 1) (p₀ 1) := by
    rw [Fin.sum_univ_two]
    dsimp only [gain]
    have hdiv_sum :
        (∑ y : Fin 2, aux₀_post 0 y * divergence (q y) (p₀ y)) +
        (∑ y : Fin 2, aux₀_post 1 y * divergence (q y) (p₀ y)) =
        divergence (q 0) (p₀ 0) + divergence (q 1) (p₀ 1) := by
      simp only [Fin.sum_univ_two, aux₀_post, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    linarith
  have hLS_a := log_sum_bin ha0 ha1 hApos hBpos
  have hLS_b := log_sum_bin hb0 hb1 hApos hBpos
  rw [hlogA, hlogB] at hLS_a hLS_b
  have hcomb : (∑ u : Fin 2, (1 / 2 : ℝ) * gain p₀ (aux₀_post u) q) ≤ Real.log (A + B) := by
    rw [hLHS, hD0, hD1]
    linarith [hH0, hH1, hLS_a, hLS_b]
  have hAB_le : A + B ≤ 16526 / 10000 := by
    have hA_le : A ≤ (15 / 16) / ((2614 / 1000 : ℝ) / 4) := by
      dsimp only [A]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (div_le_div_of_nonneg_right rpow_three_seven_eighths_ge (by norm_num))
    have hB_le : B ≤ (1 / 16) / ((1147 / 1000 : ℝ) / 4) := by
      dsimp only [B]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (div_le_div_of_nonneg_right rpow_three_one_eighth_ge (by norm_num))
    linarith
  have hlog_ub : Real.log (16526 / 10000 : ℝ) ≤ 5024 / 10000 := by
    have hle := log_rat_le (x := (16526 : ℝ) / 10000) (by norm_num)
    linarith
  exact hcomb.trans ((Real.log_le_log (by linarith) hAB_le).trans hlog_ub)

private lemma aMinus_le_ub : aMinus prior₀ p₀ budget₀ ≤ 5024 / 10000 := by
  have hbdd : BddBelow {s | ∃ aux : Auxiliary prior₀, rate aux ≤ budget₀ ∧ s = sSup (minusValues p₀ aux)} := by
    refine ⟨0, ?_⟩
    rintro s ⟨aux, _, rfl⟩
    have hp_allow : Allowed p₀ p₀ := fun y => ⟨p₀_mass y, fun _ h => h⟩
    have hmem : (∑ u, aux.weight u * gain p₀ (aux.posterior u) p₀) ∈ minusValues p₀ aux :=
      ⟨p₀, hp_allow, rfl⟩
    have hba : BddAbove (minusValues p₀ aux) := by
      refine ⟨Real.log 2, ?_⟩
      rintro v ⟨q, hq, rfl⟩
      calc ∑ u, aux.weight u * gain p₀ (aux.posterior u) q
          ≤ ∑ u, aux.weight u * Real.log 2 :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (gain_fin2_le_log_two p₀_mass (aux.posterior_mass u) hq)
                (aux.weight_mass.1 u)
        _ = (∑ u, aux.weight u) * Real.log 2 := (Finset.sum_mul _ _ _).symm
        _ = Real.log 2 := by rw [aux.weight_mass.2, one_mul]
    have hnonneg : 0 ≤ ∑ u, aux.weight u * gain p₀ (aux.posterior u) p₀ := by
      refine Finset.sum_nonneg fun u _ => mul_nonneg (aux.weight_mass.1 u) ?_
      dsimp only [gain]
      have hdiv0 : ∀ y : Fin 2, divergence (p₀ y) (p₀ y) = 0 := fun y => by
        simp [divergence]
      simp_rw [hdiv0, mul_zero, Finset.sum_const_zero, sub_zero]
      have hmarg : IsMass (fun x => ∑ y : Fin 2, aux.posterior u y * p₀ y x) := by
        refine ⟨fun x => Finset.sum_nonneg fun y _ =>
          mul_nonneg ((aux.posterior_mass u).1 y) ((p₀_mass y).1 x), ?_⟩
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p₀_mass _).2, mul_one]
        exact (aux.posterior_mass u).2
      rw [entropy_fin2 _ hmarg]
      have h0 : 0 ≤ ∑ y : Fin 2, aux.posterior u y * p₀ y 0 := hmarg.1 0
      have h1_nn : 0 ≤ ∑ y : Fin 2, aux.posterior u y * p₀ y 1 := hmarg.1 1
      have hsum : (∑ y : Fin 2, aux.posterior u y * p₀ y 0) +
          (∑ y : Fin 2, aux.posterior u y * p₀ y 1) = 1 := by
        simpa [Fin.sum_univ_two] using hmarg.2
      exact binEnt_nonneg h0 (by linarith)
    exact hnonneg.trans (le_csSup hba hmem)
  have hmem0 : sSup (minusValues p₀ aux₀) ∈
      {s | ∃ aux : Auxiliary prior₀, rate aux ≤ budget₀ ∧ s = sSup (minusValues p₀ aux)} :=
    ⟨aux₀, rate_aux₀.le, rfl⟩
  have hsup_le : sSup (minusValues p₀ aux₀) ≤ 5024 / 10000 := by
    refine csSup_le ?_ ?_
    · exact ⟨_, p₀, fun y => ⟨p₀_mass y, fun _ h => h⟩, rfl⟩
    · rintro v ⟨q, hq, rfl⟩
      exact minus_aux₀_le q hq
  exact (csInf_le hbdd hmem0).trans hsup_le

/-! ### Section 4: 1-variable calculus lower bound for `aPlus` -/

private noncomputable def q₁ : Fin 2 → Fin 2 → ℝ := fun y x =>
  if y = 0 then (if x = 0 then 31 / 32 else 1 / 32)
  else (if x = 0 then 1 / 8 else 7 / 8)

private noncomputable def q₂ : Fin 2 → Fin 2 → ℝ := fun y x =>
  if y = 0 then (if x = 0 then 7 / 8 else 1 / 8)
  else (if x = 0 then 1 / 32 else 31 / 32)

private lemma q₁_allowed : Allowed p₀ q₁ := by
  intro y
  fin_cases y <;>
  · refine ⟨⟨fun x => by fin_cases x <;> norm_num [q₁], ?_⟩, ?_⟩
    · simp only [q₁, Fin.sum_univ_two]; norm_num
    · intro x hx; fin_cases x <;> norm_num [p₀] at hx

private lemma q₂_allowed : Allowed p₀ q₂ := by
  intro y
  fin_cases y <;>
  · refine ⟨⟨fun x => by fin_cases x <;> norm_num [q₂], ?_⟩, ?_⟩
    · simp only [q₂, Fin.sum_univ_two]; norm_num
    · intro x hx; fin_cases x <;> norm_num [p₀] at hx

private noncomputable def D₁ : ℝ := divergence (q₁ 0) (p₀ 0)
private noncomputable def D₂ : ℝ := divergence (q₁ 1) (p₀ 1)

private lemma D₁_eq : D₁ = 31 / 32 * Real.log (31 / 30) - 1 / 32 * Real.log 2 := by
  dsimp only [D₁, divergence]
  simp only [Fin.sum_univ_two, q₁, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have h1 : Real.log (31 / 32 : ℝ) - Real.log (15 / 16 : ℝ) = Real.log (31 / 30 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  have h2 : Real.log (1 / 32 : ℝ) - Real.log (1 / 16 : ℝ) = -Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have : (1 / 32 : ℝ) / (1 / 16) = (2 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv]
  rw [h1, h2]; ring

private lemma D₂_eq : D₂ = 1 / 8 * Real.log 2 - 7 / 8 * Real.log (15 / 14) := by
  dsimp only [D₂, divergence]
  simp only [Fin.sum_univ_two, q₁, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have h1 : Real.log (1 / 8 : ℝ) - Real.log (1 / 16 : ℝ) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  have h2 : Real.log (7 / 8 : ℝ) - Real.log (15 / 16 : ℝ) = -Real.log (15 / 14 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have : (7 / 8 : ℝ) / (15 / 16) = (15 / 14 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv]
  rw [h1, h2]; ring

private lemma D₁_bounds : (0.010103 : ℝ) < D₁ ∧ D₁ < 0.010106 := by
  rw [D₁_eq]
  have hge := log_rat_ge (x := (31 : ℝ) / 30) (by norm_num)
  have hle := log_rat_le (x := (31 : ℝ) / 30) (by norm_num)
  have ⟨h2l, h2u⟩ := log_2_bounds
  constructor <;> linarith

private lemma D₂_bounds : (0.026273 : ℝ) < D₂ ∧ D₂ < 0.026276 := by
  rw [D₂_eq]
  have hge := log_rat_ge (x := (15 : ℝ) / 14) (by norm_num)
  have hle := log_rat_le (x := (15 : ℝ) / 14) (by norm_num)
  have ⟨h2l, h2u⟩ := log_2_bounds
  constructor <;> linarith

private lemma gain_q₁_eq (post : Fin 2 → ℝ) (hpost : IsMass post) :
    gain p₀ post q₁ = binEnt (1 / 8 + 27 / 32 * post 0) - post 0 * D₁ - (1 - post 0) * D₂ := by
  have hp1 : post 1 = 1 - post 0 := by
    have hsum := hpost.2; simp only [Fin.sum_univ_two] at hsum; linarith
  have hmarg : IsMass (fun x => ∑ y : Fin 2, post y * q₁ y x) := by
    refine ⟨fun x => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hpost.1 y) ((q₁_allowed y).1.1 x), ?_⟩
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (q₁_allowed _).1.2, mul_one]
    exact hpost.2
  dsimp only [gain]
  rw [entropy_fin2 _ hmarg]
  have hm0 : (∑ y : Fin 2, post y * q₁ y 0) = 1 / 8 + 27 / 32 * post 0 := by
    simp only [Fin.sum_univ_two, q₁, ↓reduceIte, Fin.isValue, Fin.reduceEq, hp1]
    ring
  rw [hm0]
  simp only [Fin.sum_univ_two, hp1]
  change binEnt (1 / 8 + 27 / 32 * post 0) - (post 0 * D₁ + (1 - post 0) * D₂) = _
  ring

private lemma gain_q₂_eq (post : Fin 2 → ℝ) (hpost : IsMass post) :
    gain p₀ post q₂ = binEnt (1 / 8 + 27 / 32 * (1 - post 0)) - (1 - post 0) * D₁ - post 0 * D₂ := by
  have hp1 : post 1 = 1 - post 0 := by
    have hsum := hpost.2; simp only [Fin.sum_univ_two] at hsum; linarith
  have hmarg : IsMass (fun x => ∑ y : Fin 2, post y * q₂ y x) := by
    refine ⟨fun x => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hpost.1 y) ((q₂_allowed y).1.1 x), ?_⟩
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (q₂_allowed _).1.2, mul_one]
    exact hpost.2
  dsimp only [gain]
  rw [entropy_fin2 _ hmarg]
  have hm0 : (∑ y : Fin 2, post y * q₂ y 0) = 1 - (1 / 8 + 27 / 32 * (1 - post 0)) := by
    simp only [Fin.sum_univ_two, q₂, ↓reduceIte, Fin.isValue, Fin.reduceEq, hp1]
    ring
  rw [hm0, binEnt_symm]
  have hdiv0 : divergence (q₂ 0) (p₀ 0) = D₂ := by
    dsimp only [D₂, divergence]
    simp only [Fin.sum_univ_two, q₁, q₂, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  have hdiv1 : divergence (q₂ 1) (p₀ 1) = D₁ := by
    dsimp only [D₁, divergence]
    simp only [Fin.sum_univ_two, q₁, q₂, p₀, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  simp only [Fin.sum_univ_two, hp1, hdiv0, hdiv1]
  ring

private noncomputable def phi (t : ℝ) : ℝ :=
  binEnt (1 / 8 + 27 / 32 * t) - t * D₁ - (1 - t) * D₂ - 1 / 2 * binEnt t

private noncomputable def phi' (t : ℝ) : ℝ :=
  27 / 32 * Real.log ((7 / 8 - 27 / 32 * t) / (1 / 8 + 27 / 32 * t)) -
    (D₁ - D₂) - 1 / 2 * Real.log ((1 - t) / t)

private noncomputable def Qpoly (t : ℝ) : ℝ :=
  1 / 2 * (1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) - (27 / 32) ^ 2 * t * (1 - t)

private lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log ((1 - x) / x)) x := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x := by
    have hmul : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(1 * Real.log x + x * x⁻¹)) x :=
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0.ne')).fun_neg
    have hfn : Real.negMulLog = fun t : ℝ => -(t * Real.log t) := by
      ext t; simp [Real.negMulLog]
    rw [hfn]
    exact hmul.congr_deriv (by field_simp [hx0.ne']; ring)
  have h2 : HasDerivAt (fun t => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hlog : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := hsub.log h1x.ne'
    have hmul : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t)))
        (-((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)))) x :=
      (hsub.fun_mul hlog).fun_neg
    have hfn : (fun t : ℝ => Real.negMulLog (1 - t)) = fun t : ℝ => -((1 - t) * Real.log (1 - t)) := by
      ext t; simp [Real.negMulLog]; ring
    rw [hfn]
    exact hmul.congr_deriv (by field_simp [h1x.ne']; ring)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [Real.log_div h1x.ne' hx0.ne']
  ring

private lemma hasDerivAt_phi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt phi (phi' t) t := by
  have hm0 : 0 < 1 / 8 + 27 / 32 * t := by linarith
  have hm1 : 1 / 8 + 27 / 32 * t < 1 := by linarith
  have hlin : HasDerivAt (fun s : ℝ => 1 / 8 + 27 / 32 * s) (27 / 32) t := by
    simpa using ((hasDerivAt_id' t).const_mul (27 / 32 : ℝ)).const_add (1 / 8 : ℝ)
  have hcomp : HasDerivAt (fun s => binEnt (1 / 8 + 27 / 32 * s))
      (Real.log ((1 - (1 / 8 + 27 / 32 * t)) / (1 / 8 + 27 / 32 * t)) * (27 / 32)) t := by
    simpa [Function.comp_def] using (hasDerivAt_binEnt hm0 hm1).comp t hlin
  have ht1' : t < 1 := by linarith
  have hb : HasDerivAt (fun s => 1 / 2 * binEnt s) (1 / 2 * Real.log ((1 - t) / t)) t :=
    (hasDerivAt_binEnt ht0 ht1').const_mul (1 / 2)
  have hd1 : HasDerivAt (fun s => s * D₁) D₁ t := by simpa using (hasDerivAt_id' t).mul_const D₁
  have hd2 : HasDerivAt (fun s => (1 - s) * D₂) (-D₂) t := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    simpa using hsub.mul_const D₂
  refine (((hcomp.fun_sub hd1).fun_sub hd2).fun_sub hb).congr_deriv ?_
  dsimp only [phi']
  have h78 : (1 : ℝ) - (1 / 8 + 27 / 32 * t) = 7 / 8 - 27 / 32 * t := by ring
  rw [h78]; ring

private lemma hasDerivAt_phi' {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt phi'
      (Qpoly t / ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) * t * (1 - t))) t := by
  have hm0 : 0 < 1 / 8 + 27 / 32 * t := by linarith
  have hm1 : 0 < 7 / 8 - 27 / 32 * t := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hd_num : HasDerivAt (fun s : ℝ => 7 / 8 - 27 / 32 * s) (-(27 / 32)) t := by
    simpa using (hasDerivAt_const t (7 / 8 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (27 / 32 : ℝ))
  have hd_den : HasDerivAt (fun s : ℝ => 1 / 8 + 27 / 32 * s) (27 / 32) t := by
    simpa using ((hasDerivAt_id' t).const_mul (27 / 32 : ℝ)).const_add (1 / 8 : ℝ)
  have hlog1 : HasDerivAt (fun s => Real.log ((7 / 8 - 27 / 32 * s) / (1 / 8 + 27 / 32 * s)))
      (-(27 / 32) / ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t))) t :=
    ((hd_num.fun_div hd_den hm0.ne').log (div_pos hm1 hm0).ne').congr_deriv (by
      field_simp [hm0.ne', hm1.ne']; ring)
  have hlog2 : HasDerivAt (fun s => Real.log ((1 - s) / s)) (-1 / (t * (1 - t))) t := by
    have hnum : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    exact ((hnum.fun_div (hasDerivAt_id' t) ht0.ne').log (div_pos h1t ht0).ne').congr_deriv (by
      field_simp [ht0.ne', h1t.ne']; ring)
  refine (((hlog1.const_mul (27 / 32)).fun_sub (hasDerivAt_const t (D₁ - D₂))).fun_sub
    (hlog2.const_mul (1 / 2))).congr_deriv ?_
  dsimp only [Qpoly]
  have hprod : (1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) * t * (1 - t) ≠ 0 := by positivity
  rw [eq_div_iff hprod]
  have h1 : (1 / 8 + 27 / 32 * t) ≠ 0 := hm0.ne'
  have h2 : (7 / 8 - 27 / 32 * t) ≠ 0 := hm1.ne'
  have h3 : t ≠ 0 := ht0.ne'
  have h4 : (1 - t) ≠ 0 := h1t.ne'
  have hterm1 : (27 / 32 * (-(27 / 32) / ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t)))) *
      ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) * t * (1 - t)) =
      -(27 / 32) ^ 2 * t * (1 - t) := by
    have h12 : (1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) ≠ 0 := mul_ne_zero h1 h2
    calc _ = (27 / 32) * ((-(27 / 32) / ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t))) *
            ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t))) * (t * (1 - t)) := by ring
      _ = (27 / 32) * (-(27 / 32)) * (t * (1 - t)) := by rw [div_mul_cancel₀ _ h12]
      _ = -(27 / 32) ^ 2 * t * (1 - t) := by ring
  have hterm2 : (1 / 2 * (-1 / (t * (1 - t)))) *
      ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) * t * (1 - t)) =
      -(1 / 2) * (1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) := by
    have h34 : t * (1 - t) ≠ 0 := mul_ne_zero h3 h4
    calc _ = (1 / 2) * ((-1 / (t * (1 - t))) * (t * (1 - t))) *
            ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t)) := by ring
      _ = (1 / 2) * (-1) * ((1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t)) := by rw [div_mul_cancel₀ _ h34]
      _ = -(1 / 2) * (1 / 8 + 27 / 32 * t) * (7 / 8 - 27 / 32 * t) := by ring
  linarith [hterm1, hterm2]

private lemma continuousOn_phi : ContinuousOn phi (Set.Icc 0 (1 / 2)) := by
  have hbin : Continuous binEnt :=
    Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hcont : Continuous phi := by
    unfold phi
    exact (((hbin.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_const.mul hbin)
  exact hcont.continuousOn

private lemma phi_values_bounds :
    (0.32592 : ℝ) < phi (1 / 10) ∧
    (0 : ℝ) < phi' (1 / 10) ∧ phi' (1 / 10) < 0.039 ∧
    (0.3239 : ℝ) < phi (1 / 2) := by
  have ⟨h2l, h2u⟩ := log_2_bounds
  have ⟨hD1l, hD1u⟩ := D₁_bounds
  have ⟨hD2l, hD2u⟩ := D₂_bounds
  have hlog_54_ge := log_rat_ge (x := (5 : ℝ) / 4) (by norm_num)
  have hlog_54_le := log_rat_le (x := (5 : ℝ) / 4) (by norm_num)
  have hlog_109_ge := log_rat_ge (x := (10 : ℝ) / 9) (by norm_num)
  have hlog_109_le := log_rat_le (x := (10 : ℝ) / 9) (by norm_num)
  have hlog_98_ge := log_rat_ge (x := (9 : ℝ) / 8) (by norm_num)
  have hlog_98_le := log_rat_le (x := (9 : ℝ) / 8) (by norm_num)
  have hlog_8067_ge := log_rat_ge (x := (80 : ℝ) / 67) (by norm_num)
  have hlog_8067_le := log_rat_le (x := (80 : ℝ) / 67) (by norm_num)
  have hlog_320253_ge := log_rat_ge (x := (320 : ℝ) / 253) (by norm_num)
  have hlog_320253_le := log_rat_le (x := (320 : ℝ) / 253) (by norm_num)
  have hlog_3532_ge := log_rat_ge (x := (35 : ℝ) / 32) (by norm_num)
  have hlog_3532_le := log_rat_le (x := (35 : ℝ) / 32) (by norm_num)
  have hlog_3229_ge := log_rat_ge (x := (32 : ℝ) / 29) (by norm_num)
  have hlog_3229_le := log_rat_le (x := (32 : ℝ) / 29) (by norm_num)
  have hlog10 : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    have : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have hlog9 : Real.log (9 : ℝ) = 3 * Real.log 2 + Real.log (9 / 8) := by
    have : (9 : ℝ) = 2 ^ 3 * (9 / 8) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have hlog32067 : Real.log (320 / 67 : ℝ) = 2 * Real.log 2 + Real.log (80 / 67) := by
    have : (320 / 67 : ℝ) = 2 ^ 2 * (80 / 67) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have hlog6435 : Real.log (64 / 35 : ℝ) = Real.log 2 - Real.log (35 / 32) := by
    have : (64 / 35 : ℝ) = 2 / (35 / 32) := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num)]
  have hlog6429 : Real.log (64 / 29 : ℝ) = Real.log 2 + Real.log (32 / 29) := by
    have : (64 / 29 : ℝ) = 2 * (32 / 29) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog25367 : Real.log (253 / 67 : ℝ) = Real.log (320 / 67) - Real.log (320 / 253) := by
    have : (253 / 67 : ℝ) = (320 / 67) / (320 / 253) := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num)]
  have hH_10 : binEnt (1 / 10) = 1 / 10 * Real.log 10 + 9 / 10 * Real.log (10 / 9) := by
    have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    have hl1 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) := by
      have : (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    simp only [binEnt, Real.negMulLog, h910, hl1, hl2]; ring
  have hH_m10 : binEnt (1 / 8 + 27 / 32 * (1 / 10)) =
      67 / 320 * Real.log (320 / 67) + 253 / 320 * Real.log (320 / 253) := by
    have ha : (1 / 8 : ℝ) + 27 / 32 * (1 / 10) = 67 / 320 := by norm_num
    have hb : (1 : ℝ) - 67 / 320 = 253 / 320 := by norm_num
    have hl1 : Real.log (67 / 320 : ℝ) = -Real.log (320 / 67) := by
      have : (67 / 320 : ℝ) = (320 / 67 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have hl2 : Real.log (253 / 320 : ℝ) = -Real.log (320 / 253) := by
      have : (253 / 320 : ℝ) = (320 / 253 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    simp only [ha, binEnt, Real.negMulLog, hb, hl1, hl2]; ring
  have hH_mhalf : binEnt (1 / 8 + 27 / 32 * (1 / 2)) =
      35 / 64 * Real.log (64 / 35) + 29 / 64 * Real.log (64 / 29) := by
    have ha : (1 / 8 : ℝ) + 27 / 32 * (1 / 2) = 35 / 64 := by norm_num
    have hb : (1 : ℝ) - 35 / 64 = 29 / 64 := by norm_num
    have hl1 : Real.log (35 / 64 : ℝ) = -Real.log (64 / 35) := by
      have : (35 / 64 : ℝ) = (64 / 35 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have hl2 : Real.log (29 / 64 : ℝ) = -Real.log (64 / 29) := by
      have : (29 / 64 : ℝ) = (64 / 29 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    simp only [ha, binEnt, Real.negMulLog, hb, hl1, hl2]; ring
  have hH_half : binEnt (1 / 2) = Real.log 2 := by
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp only [binEnt, Real.negMulLog]
    rw [h1, one_div, Real.log_inv]; ring
  have hphi_10 : phi (1 / 10) =
      binEnt (1 / 8 + 27 / 32 * (1 / 10)) - 1 / 10 * D₁ - 9 / 10 * D₂ - 1 / 2 * binEnt (1 / 10) := by
    dsimp only [phi]; ring
  have hphi'_10 : phi' (1 / 10) = 27 / 32 * Real.log (253 / 67) - (D₁ - D₂) - 1 / 2 * Real.log 9 := by
    dsimp only [phi']
    have h1 : (7 / 8 - 27 / 32 * (1 / 10 : ℝ)) / (1 / 8 + 27 / 32 * (1 / 10)) = 253 / 67 := by norm_num
    have h2 : (1 - (1 / 10 : ℝ)) / (1 / 10) = 9 := by norm_num
    rw [h1, h2]
  have hphi_half : phi (1 / 2) =
      binEnt (1 / 8 + 27 / 32 * (1 / 2)) - 1 / 2 * D₁ - 1 / 2 * D₂ - 1 / 2 * binEnt (1 / 2) := by
    dsimp only [phi]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma phi_ge_alpha : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (3218 / 10000 : ℝ) ≤ phi t := by
  have hQ0 : 0 < Qpoly (1 / 10) := by norm_num [Qpoly]
  have hQ1 : Qpoly (1 / 2) < 0 := by norm_num [Qpoly]
  have hQcont : ContinuousOn Qpoly (Set.Icc (1 / 10) (1 / 2)) := by
    unfold Qpoly; fun_prop
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (Qpoly (1 / 2)) (Qpoly (1 / 10)) := ⟨hQ1.le, hQ0.le⟩
  rcases intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2) hQcont hzero_mem with
    ⟨tstar, htstar_mem, hQtstar⟩
  have htstar_gt : 1 / 10 < tstar :=
    lt_of_le_of_ne htstar_mem.1 (fun h => by rw [← h] at hQtstar; linarith)
  have htstar_lt : tstar < 1 / 2 :=
    lt_of_le_of_ne htstar_mem.2 (fun h => by rw [h] at hQtstar; linarith)
  have hident : ∀ s : ℝ, Qpoly s = 7 / 128 - 405 / 1024 * s + 729 / 2048 * s ^ 2 := by
    intro s; dsimp only [Qpoly]; ring
  have hQ_pos_left : ∀ t ∈ Set.Ioo (0 : ℝ) tstar, 0 ≤ Qpoly t := by
    intro t ht
    have hdiff : Qpoly t = Qpoly t - Qpoly tstar := by rw [hQtstar, sub_zero]
    rw [hdiff, hident t, hident tstar]
    have hfact : (7 / 128 - 405 / 1024 * t + 729 / 2048 * t ^ 2) -
        (7 / 128 - 405 / 1024 * tstar + 729 / 2048 * tstar ^ 2) =
        (tstar - t) * (405 / 1024 - 729 / 2048 * (t + tstar)) := by ring
    rw [hfact]
    have h1 : 0 < tstar - t := by linarith [ht.2]
    have h2 : 0 ≤ 405 / 1024 - 729 / 2048 * (t + tstar) := by linarith [ht.2, htstar_lt]
    exact mul_nonneg h1.le h2
  have hQ_neg_right : ∀ t ∈ Set.Ioo tstar (1 / 2), Qpoly t ≤ 0 := by
    intro t ht
    have hdiff : Qpoly t = Qpoly t - Qpoly tstar := by rw [hQtstar, sub_zero]
    rw [hdiff, hident t, hident tstar]
    have hfact : (7 / 128 - 405 / 1024 * t + 729 / 2048 * t ^ 2) -
        (7 / 128 - 405 / 1024 * tstar + 729 / 2048 * tstar ^ 2) =
        -(t - tstar) * (405 / 1024 - 729 / 2048 * (t + tstar)) := by ring
    rw [hfact]
    have h1 : 0 < t - tstar := by linarith [ht.1]
    have h2 : 0 ≤ 405 / 1024 - 729 / 2048 * (t + tstar) := by linarith [ht.2, htstar_lt]
    nlinarith
  have hphi'_mono : MonotoneOn phi' (Set.Ioo 0 tstar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 tstar)
    · exact fun t ht => (hasDerivAt_phi' ht.1 (lt_trans ht.2 htstar_lt)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hasDerivAt_phi' ht.1 (lt_trans ht.2 htstar_lt)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hasDerivAt_phi' ht.1 (lt_trans ht.2 htstar_lt)).deriv]
      have ht0 : 0 < t := ht.1
      have hm0 : 0 < 1 / 8 + 27 / 32 * t := by linarith
      have hm1 : 0 < 7 / 8 - 27 / 32 * t := by linarith [lt_trans ht.2 htstar_lt]
      have h1t : 0 < 1 - t := by linarith [lt_trans ht.2 htstar_lt]
      exact div_nonneg (hQ_pos_left t ht) (by positivity)
  have hphi'_anti : AntitoneOn phi' (Set.Ioo tstar (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo tstar (1 / 2))
    · exact fun t ht => (hasDerivAt_phi' (lt_trans (by linarith) ht.1) ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hasDerivAt_phi' (lt_trans (by linarith) ht.1) ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hasDerivAt_phi' (lt_trans (by linarith) ht.1) ht.2).deriv]
      have ht0 : 0 < t := lt_trans (by linarith) ht.1
      have hm0 : 0 < 1 / 8 + 27 / 32 * t := by linarith
      have hm1 : 0 < 7 / 8 - 27 / 32 * t := by linarith [ht.2]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      exact div_nonpos_of_nonpos_of_nonneg (hQ_neg_right t ht) (by positivity)
  have ⟨hphi10_gt, hphi'10_pos, hphi'10_lt, hphihalf_gt⟩ := phi_values_bounds
  have hleft1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10), (3218 / 10000 : ℝ) ≤ phi t := by
    intro t ht
    let g : ℝ → ℝ := fun s => phi s - phi' (1 / 10) * s
    have hanti : AntitoneOn g (Set.Icc 0 (1 / 10)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 10))
      · exact (continuousOn_phi.mono (Set.Icc_subset_Icc_right (by norm_num))).sub
          (continuousOn_const.mul continuousOn_id)
      · intro s hs
        rw [interior_Icc] at hs
        have hd := (hasDerivAt_phi hs.1 (lt_trans hs.2 (by norm_num))).fun_sub
          ((hasDerivAt_id s).const_mul (phi' (1 / 10)))
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt g (phi' s - phi' (1 / 10)) s := by
          have := (hasDerivAt_phi hs.1 (lt_trans hs.2 (by norm_num))).fun_sub
            ((hasDerivAt_id s).const_mul (phi' (1 / 10)))
          simpa [g] using this
        rw [hd.deriv]
        have hle := hphi'_mono ⟨hs.1, lt_trans hs.2 htstar_gt⟩ ⟨by norm_num, htstar_gt⟩ hs.2.le
        linarith
    have hg := hanti ht (Set.right_mem_Icc.mpr (by norm_num)) ht.2
    dsimp only [g] at hg
    nlinarith [ht.1, hphi10_gt, hphi'10_pos, hphi'10_lt]
  have hleft2 : ∀ t ∈ Set.Icc (1 / 10 : ℝ) tstar, (3218 / 10000 : ℝ) ≤ phi t := by
    intro t ht
    have hmono : MonotoneOn phi (Set.Icc (1 / 10) tstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 10) tstar)
      · exact continuousOn_phi.mono (Set.Icc_subset_Icc (by norm_num) htstar_lt.le)
      · intro s hs
        rw [interior_Icc] at hs
        exact (hasDerivAt_phi (lt_trans (by norm_num) hs.1) (lt_trans hs.2 htstar_lt)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hasDerivAt_phi (lt_trans (by norm_num) hs.1) (lt_trans hs.2 htstar_lt)).deriv]
        have hge := hphi'_mono ⟨by norm_num, htstar_gt⟩ ⟨lt_trans (by norm_num) hs.1, hs.2⟩ hs.1.le
        linarith
    have hp := hmono (Set.left_mem_Icc.mpr htstar_gt.le) ht ht.1
    linarith
  have hphi_tstar : (3218 / 10000 : ℝ) ≤ phi tstar := hleft2 tstar (Set.right_mem_Icc.mpr htstar_gt.le)
  have hright : ∀ t ∈ Set.Icc tstar (1 / 2), (3218 / 10000 : ℝ) ≤ phi t := by
    intro t ht
    by_cases ht_eq0 : t = tstar
    · rwa [ht_eq0]
    by_cases ht_eq1 : t = 1 / 2
    · rw [ht_eq1]; linarith
    have ht_lt_r : t < 1 / 2 := lt_of_le_of_ne ht.2 ht_eq1
    have ht_gt_l : tstar < t := lt_of_le_of_ne ht.1 (Ne.symm ht_eq0)
    by_cases hsign : 0 ≤ phi' t
    · have hmono : MonotoneOn phi (Set.Icc tstar t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc tstar t)
        · exact continuousOn_phi.mono (Set.Icc_subset_Icc (by linarith) ht.2)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hasDerivAt_phi (by linarith [hs.1]) (lt_trans hs.2 ht_lt_r)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hasDerivAt_phi (by linarith [hs.1]) (lt_trans hs.2 ht_lt_r)).deriv]
          have hge := hphi'_anti ⟨hs.1, lt_trans hs.2 ht_lt_r⟩ ⟨ht_gt_l, ht_lt_r⟩ hs.2.le
          linarith
      exact hphi_tstar.trans (hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1)
    · have hanti : AntitoneOn phi (Set.Icc t (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t (1 / 2))
        · exact continuousOn_phi.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hasDerivAt_phi (by linarith [hs.1]) hs.2).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hasDerivAt_phi (by linarith [hs.1]) hs.2).deriv]
          have hle := hphi'_anti ⟨ht_gt_l, ht_lt_r⟩ ⟨lt_trans ht_gt_l hs.1, hs.2⟩ hs.1.le
          linarith
      have hge := hanti (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2) ht.2
      linarith
  intro t ht
  by_cases h1 : t ≤ 1 / 10
  · exact hleft1 t ⟨ht.1, h1⟩
  · by_cases h2 : t ≤ tstar
    · exact hleft2 t ⟨le_of_not_ge h1, h2⟩
    · exact hright t ⟨le_of_not_ge h2, ht.2⟩

private lemma aPlus_ge_lb : (5100 / 10000 : ℝ) ≤ aPlus prior₀ p₀ budget₀ := by
  refine le_csInf ?_ ?_
  · exact ⟨sSup (plusValues p₀ aux₀), aux₀, rate_aux₀.le, rfl⟩
  · rintro s ⟨aux, hrate, rfl⟩
    have hba : BddAbove (plusValues p₀ aux) := by
      refine ⟨Real.log 2, ?_⟩
      rintro v ⟨q, hq, rfl⟩
      calc ∑ u, aux.weight u * gain p₀ (aux.posterior u) (q u)
          ≤ ∑ u, aux.weight u * Real.log 2 :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (gain_fin2_le_log_two p₀_mass (aux.posterior_mass u) (hq u))
                (aux.weight_mass.1 u)
        _ = (∑ u, aux.weight u) * Real.log 2 := (Finset.sum_mul _ _ _).symm
        _ = Real.log 2 := by rw [aux.weight_mass.2, one_mul]
    let qChoice : Fin aux.size → Fin 2 → Fin 2 → ℝ := fun u =>
      if aux.posterior u 0 ≤ 1 / 2 then q₁ else q₂
    have hqAllow : ∀ u, Allowed p₀ (qChoice u) := fun u => by
      dsimp only [qChoice]; split_ifs <;> [exact q₁_allowed; exact q₂_allowed]
    have hmem : (∑ u, aux.weight u * gain p₀ (aux.posterior u) (qChoice u)) ∈ plusValues p₀ aux :=
      ⟨qChoice, hqAllow, rfl⟩
    have hpoint : ∀ u : Fin aux.size,
        3218 / 10000 + 1 / 2 * entropy (aux.posterior u) ≤
          gain p₀ (aux.posterior u) (qChoice u) := by
      intro u
      have hm := aux.posterior_mass u
      have ht0 : 0 ≤ aux.posterior u 0 := hm.1 0
      have ht1 : aux.posterior u 0 ≤ 1 := by
        have hsum := hm.2; simp only [Fin.sum_univ_two] at hsum; linarith [hm.1 1]
      rw [entropy_fin2 _ hm]
      dsimp only [qChoice]
      split_ifs with hle
      · rw [gain_q₁_eq _ hm]
        have hphi := phi_ge_alpha (aux.posterior u 0) ⟨ht0, hle⟩
        dsimp only [phi] at hphi
        linarith
      · rw [gain_q₂_eq _ hm, ← binEnt_symm (aux.posterior u 0)]
        have hphi := phi_ge_alpha (1 - aux.posterior u 0) ⟨by linarith, by linarith⟩
        dsimp only [phi] at hphi
        linarith
    have hsum_ge :
        3218 / 10000 + 1 / 2 * (∑ u, aux.weight u * entropy (aux.posterior u)) ≤
          ∑ u, aux.weight u * gain p₀ (aux.posterior u) (qChoice u) := by
      calc 3218 / 10000 + 1 / 2 * (∑ u, aux.weight u * entropy (aux.posterior u))
          = (∑ u, aux.weight u) * (3218 / 10000) +
              ∑ u, aux.weight u * (1 / 2 * entropy (aux.posterior u)) := by
            rw [aux.weight_mass.2, one_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u, aux.weight u * (3218 / 10000 + 1 / 2 * entropy (aux.posterior u)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ u, aux.weight u * gain p₀ (aux.posterior u) (qChoice u) :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hpoint u) (aux.weight_mass.1 u)
    have hEnt_ge : binEnt (1 / 8) ≤ ∑ u, aux.weight u * entropy (aux.posterior u) := by
      dsimp only [rate, budget₀] at hrate
      rw [entropy_prior₀] at hrate
      linarith
    have hnum : (5100 / 10000 : ℝ) ≤ 3218 / 10000 + 1 / 2 * binEnt (1 / 8) := by
      linarith [binEnt_one_eighth_bounds.1]
    exact (hnum.trans (by linarith)).trans (le_csSup hba hmem)

/-! ### Section 5: Disproof of `OMA.S_mo_273715.main` -/

theorem disproof : ¬ (∀ (X Y : Type) [Fintype X] [Fintype Y] (prior : Y → ℝ) (p : Y → X → ℝ)
    (budget : ℝ), IsMass prior → (∀ y, IsMass (p y)) → 0 < budget →
    aMinus prior p budget = aPlus prior p budget) := by
  intro h
  have heq := h (Fin 2) (Fin 2) prior₀ p₀ budget₀ prior₀_mass p₀_mass budget₀_pos
  linarith [aMinus_le_ub, aPlus_ge_lb]

end MO273715

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273715.main) := MO273715.disproof
