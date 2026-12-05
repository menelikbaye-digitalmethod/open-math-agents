import OMAStatements.S_mo_204500

open Filter MeasureTheory Set Real
open scoped Topology ContDiff

namespace OMA.Mo204500

open OMA.S_mo_204500

/- A nonzero limit of the scaled error gives the sharp power of decay. -/
private theorem conclusions_of_limit (e : ℕ → ℝ) (C : ℝ) (hC : C ≠ 0)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * e n) atTop (𝓝 C)) :
    (∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → |e n| ≤ K / (n : ℝ) ^ (3 : ℕ)) ∧
      ∀ s : ℝ, 3 < s → ¬ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
        |e n| ≤ K / (n : ℝ) ^ s := by
  have ha : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * |e n|) atTop (𝓝 |C|) := by
    simpa only [Function.comp_def, abs_mul, abs_pow, Nat.abs_cast] using
      (continuous_abs.tendsto C).comp h
  have hab : 0 < |C| := abs_pos.mpr hC
  constructor
  · have hb := ha.eventually_lt_const (show |C| < |C| + 1 by linarith)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hb
    let B : ℝ := ∑ i ∈ Finset.range m, (i : ℝ) ^ 3 * |e i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨|C| + 1 + B, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [mul_comm]
    by_cases hmn : m ≤ n
    · have hh := hm n hmn
      exact hh.le.trans (le_add_of_nonneg_right hB)
    · have hh : (n : ℝ) ^ 3 * |e n| ≤ B :=
        Finset.single_le_sum (f := fun i : ℕ => (i : ℝ) ^ 3 * |e i|)
          (fun i (_ : i ∈ Finset.range m) => by positivity)
          (Finset.mem_range.mpr (lt_of_not_ge hmn))
      exact hh.trans (le_add_of_nonneg_left (by positivity))
  · intro s hs
    rintro ⟨K, hK⟩
    have hl := ha.eventually_const_lt (show |C| / 2 < |C| by linarith)
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (s - 3)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    have hg' := (tendsto_atTop.1 hg) (max 1 (K / (|C| / 2) + 1))
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, hln, hgn, hn⟩ := (hl.and (hg'.and h1)).exists
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp : (n : ℝ) ^ s = (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (s - 3) := by
      conv_lhs => rw [show s = 3 + (s - 3) by ring, Real.rpow_add hn0]
      rw [Real.rpow_ofNat]
    have hbound := (le_div_iff₀ (Real.rpow_pos_of_pos hn0 s)).mp (hK n hn)
    rw [hp, ← mul_assoc, mul_comm |e n|] at hbound
    have hlt : K / (|C| / 2) < (n : ℝ) ^ (s - 3) :=
      (show K / (|C| / 2) < K / (|C| / 2) + 1 by linarith).trans_le
        ((le_max_right _ _).trans hgn)
    have hlt' := (div_lt_iff₀ (show 0 < |C| / 2 by positivity)).mp hlt
    have hm := mul_lt_mul_of_pos_right hln (Real.rpow_pos_of_pos hn0 (s - 3))
    rw [mul_comm] at hlt'
    exact (not_lt_of_ge hbound) (hlt'.trans hm)

private theorem nsq_eq_zero_iff (x : Fin 3 → ℝ) : nsq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold nsq at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> assumption
  · rintro rfl
    simp [nsq]

private theorem nsq_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < nsq x :=
  lt_of_le_of_ne (by unfold nsq; positivity) (Ne.symm (mt (nsq_eq_zero_iff x).mp hx))

private theorem laplace_tail (q a b : ℝ) (hq : 0 < q) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => (t - a) * exp (-q * t)) (Ioi b) ∧
    (∫ t in Ioi b, (t - a) * exp (-q * t)) =
      exp (-q * b) * ((b - a) / q + 1 / q ^ 2) := by
  let G : ℝ → ℝ := fun t => -((t - a) / q + 1 / q ^ 2) * exp (-q * t)
  have hd (t : ℝ) : HasDerivAt G ((t - a) * exp (-q * t)) t := by
    have h₁ := (((hasDerivAt_id t).sub_const a).div_const q).add_const (1 / q ^ 2)
    have h₂ := ((hasDerivAt_id t).const_mul (-q)).exp
    convert h₁.neg.mul h₂ using 1
    all_goals first | rfl | (simp [id]; field_simp [hq.ne']; ring)
  have hnon (t : ℝ) (ht : t ∈ Ioi b) : 0 ≤ (t - a) * exp (-q * t) :=
    mul_nonneg (sub_nonneg.mpr (hab.trans ht.le)) (exp_pos _).le
  have h₀ : Tendsto (fun t : ℝ => exp (-q * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have h₁ : Tendsto (fun t : ℝ => t * exp (-q * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq
  have hG : Tendsto G atTop (𝓝 0) := by
    have hrew : G = fun t => -(q⁻¹ * (t * exp (-q * t)) +
        (1 / q ^ 2 - a / q) * exp (-q * t)) := by
      funext t
      dsimp [G]
      ring
    rw [hrew]
    have H := ((h₁.const_mul q⁻¹).add (h₀.const_mul (1 / q ^ 2 - a / q))).neg
    convert H using 1
    simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) hnon hG, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) hnon hG]
  dsimp [G]
  ring

private theorem cutoff_weight_convergence (D : ℝ → ℝ) (hm : Measurable D)
    (hi : IntegrableOn (fun t : ℝ => t * D t) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (((n : ℝ)⁻¹) ^ (2 : ℕ)),
      (t - ((n : ℝ)⁻¹) ^ (2 : ℕ)) * D t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), t * D t)) := by
  let h : ℕ → ℝ := fun n => ((n : ℝ)⁻¹) ^ (2 : ℕ)
  have h₀ : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.pow 2
  have hconv : ∀ n : ℕ,
      (∫ t in Ioi (h n), (t - h n) * D t) =
      ∫ t in Ioi (0 : ℝ), (Ioi (h n)).indicator (fun t => (t - h n) * D t) t := by
    intro n
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by dsimp [h]; positivity))]
  change Tendsto (fun n : ℕ => ∫ t in Ioi (h n), (t - h n) * D t) _ _
  simp_rw [hconv]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖t * D t‖) ?_ hi.norm ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    exact ((measurable_id.sub_const _).mul hm).indicator measurableSet_Ioi
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hn0 : 0 ≤ h n := by dsimp [h]; positivity
    by_cases hnt : t ∈ Ioi (h n)
    · rw [indicator_of_mem hnt, norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hnt.le),
        Real.norm_of_nonneg (mem_Ioi.mp ht).le]
      exact mul_le_mul_of_nonneg_right (sub_le_self t hn0) (norm_nonneg _)
    · rw [indicator_of_notMem hnt, norm_zero]
      exact norm_nonneg _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have H : Tendsto (fun n => (t - h n) * D t) atTop (𝓝 (t * D t)) := by
      simpa only [sub_zero] using (((tendsto_const_nhds (x := t)).sub h₀).mul_const (D t))
    refine H.congr' ?_
    filter_upwards [h₀.eventually_lt_const (mem_Ioi.mp ht)] with n hn
    rw [indicator_of_mem (mem_Ioi.mpr hn)]

/- The transformed quartic terms have a fixed sign at small times. A finite cube of lattice points
bounds the large-time contribution. -/
private theorem poisson_quartic_nonnegative {t : ℝ} (ht : 0 < t) (hT : t ≤ 1 / 2)
    (z : ℤ) :
    0 ≤ 3 / 4 - 3 * (π ^ 2 * (z : ℝ) ^ 2 / t) + (π ^ 2 * (z : ℝ) ^ 2 / t) ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
    norm_num
  have hz' : 1 ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have hh : z ^ 2 ≠ 0 := pow_ne_zero _ hz
      have hp : 0 ≤ z ^ 2 := sq_nonneg z
      omega
    exact_mod_cast this
  have hπ : 3 < π := by linarith [Real.pi_gt_d2]
  have h₀ : (3 : ℝ) ≤ π ^ 2 * (z : ℝ) ^ 2 / t := by
    apply (le_div_iff₀ ht).mpr
    have h₁ : (9 : ℝ) ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hz' (sq_nonneg π)]
  nlinarith [mul_nonneg (show 0 ≤ π ^ 2 * (z : ℝ) ^ 2 / t by positivity) (sub_nonneg.mpr h₀)]

private theorem continuum_tail :
    (∫ t in Ioi (1 / 2 : ℝ), (3 / 4 : ℝ) * π ^ (3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) <
      79 / 10 := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1 / 2)]
  have he : (-5 / 2 : ℝ) + 1 = -(3 / 2) := by norm_num
  rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hp : π < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hπ : 0 < π := Real.pi_pos
  have heq : (3 / 4 : ℝ) * π ^ (3 / 2 : ℝ) *
      (-( (1 / 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ / -(3 / 2)) =
      (2 * π) ^ (3 / 2 : ℝ) / 2 := by
    rw [show (2 * π : ℝ) = π / (1 / 2) by ring, Real.div_rpow hπ.le (by norm_num)]
    ring
  rw [heq]
  have hsq : (((2 * π) ^ (3 / 2 : ℝ)) / 2) ^ (2 : ℕ) = (2 * π) ^ (3 : ℕ) / 4 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * π)]
    norm_num [show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]
  have hcube := pow_lt_pow_left₀ (show 2 * π < (44 / 7 : ℝ) by linarith) (by positivity)
    (show (3 : ℕ) ≠ 0 by decide)
  nlinarith [show 0 ≤ (2 * π) ^ (3 / 2 : ℝ) by positivity]

private theorem exp_neg_half_bound : (6064 / 10000 : ℝ) < exp (-1 / 2) := by
  have h := Real.one_sub_div_pow_le_exp_neg (n := 1024) (t := 1 / 2) (by norm_num)
  refine lt_of_lt_of_le ?_ (by simpa only [neg_div] using h)
  rw [show (1 - 1 / 2 / ((1024 : ℕ) : ℝ)) = 2047 / 2048 by norm_num,
    show (1024 : ℕ) = (16 * 8) * 8 by decide, pow_mul, pow_mul]
  have H₁ : (992216 / 1000000 : ℝ) ≤ (2047 / 2048 : ℝ) ^ 16 := by norm_num
  have H₂ : (939398 / 1000000 : ℝ) ≤ (992216 / 1000000 : ℝ) ^ 8 := by norm_num
  have H₃ : (6064 / 10000 : ℝ) < (939398 / 1000000 : ℝ) ^ 8 := by norm_num
  exact H₃.trans_le (pow_le_pow_left₀ (by norm_num)
    (H₂.trans (pow_le_pow_left₀ (by norm_num) H₁ 8)) 8)

private def intPoint (k : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => k i

private def qInt (k : Fin 3 → ℤ) : ℕ :=
  (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2

private theorem qInt_cast (k : Fin 3 → ℤ) : (qInt k : ℝ) = nsq (intPoint k) := by
  simp [qInt, nsq, intPoint, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private def latticeCube : Fin 7 × Fin 7 × Fin 7 ↪ (Fin 3 → ℤ) where
  toFun k := ![(k.1.val : ℤ) - 3, (k.2.1.val : ℤ) - 3, (k.2.2.val : ℤ) - 3]
  inj' := by
    intro a b h
    have h₀ := congr_fun h 0
    have h₁ := congr_fun h 1
    have h₂ := congr_fun h 2
    simp at h₀ h₁ h₂
    exact Prod.ext (Fin.ext h₀) (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

private noncomputable def lowerTerm (k : Fin 3 → ℤ) : ℝ :=
  (k 0 : ℝ) ^ 4 * (6064 / 10000 : ℝ) ^ qInt k *
    (1 / (2 * qInt k : ℝ) + 1 / (qInt k : ℝ) ^ 2)

private noncomputable def moment (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 4 * exp (-nsq x * t)

private theorem lowerTerm_le_laplace (k : Fin 3 → ℤ) :
    lowerTerm k ≤ ∫ t in Ioi (1 / 2 : ℝ), t * moment t (intPoint k) := by
  by_cases hk : k = 0
  · subst k
    simp [lowerTerm, intPoint, moment]
  have hx : intPoint k ≠ 0 := by
    intro h
    apply hk
    ext i
    have hh : (k i : ℝ) = 0 := congr_fun h i
    exact_mod_cast hh
  have hq : (0 : ℝ) < qInt k := qInt_cast k ▸ nsq_pos hx
  have h := (laplace_tail (qInt k) 0 (1 / 2) hq (by norm_num)).2
  have he (t : ℝ) : t * moment t (intPoint k) =
      (k 0 : ℝ) ^ 4 * ((t - 0) * exp (-qInt k * t)) := by
    simp only [moment, ← qInt_cast, intPoint, sub_zero]
    ring
  simp_rw [he, integral_const_mul, h]
  rw [lowerTerm]
  have he₀ : exp (-(qInt k : ℝ) * (1 / 2)) = exp (-1 / 2) ^ qInt k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he₀]
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 6064 / 10000 by norm_num)
    exp_neg_half_bound.le (qInt k)
  have he₁ : ((1 / 2 : ℝ) - 0) / qInt k + 1 / (qInt k : ℝ) ^ 2 =
      1 / (2 * qInt k : ℝ) + 1 / (qInt k : ℝ) ^ 2 := by ring
  rw [he₁, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

private theorem lattice_tail_integrable_term (k : Fin 3 → ℤ) :
    IntegrableOn (fun t => t * moment t (intPoint k)) (Ioi (1 / 2 : ℝ)) := by
  by_cases hk : k = 0
  · subst k
    simp [moment, intPoint]
  have hx : intPoint k ≠ 0 := by
    intro h
    apply hk
    ext i
    have hh : (k i : ℝ) = 0 := congr_fun h i
    exact_mod_cast hh
  have h := (laplace_tail (nsq (intPoint k)) 0 (1 / 2) (nsq_pos hx) (by norm_num)).1
  have he : (fun t => t * moment t (intPoint k)) =
      (fun t => (k 0 : ℝ) ^ 4 * ((t - 0) * exp (-nsq (intPoint k) * t))) := by
    funext t
    simp [moment, intPoint]
    ring
  rw [he]
  exact h.const_mul _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem cube_certificate : (8 : ℝ) <
    ∑ k : Fin 7 × Fin 7 × Fin 7, lowerTerm (latticeCube k) := by
  let w (a b c : ℕ) : ℝ :=
    let i : ℤ := (a : ℤ) - 3
    let j : ℤ := (b : ℤ) - 3
    let k : ℤ := (c : ℤ) - 3
    let q := i.natAbs ^ 2 + j.natAbs ^ 2 + k.natAbs ^ 2
    (i : ℝ) ^ 4 * (6064 / 10000 : ℝ) ^ q * (1 / (2 * q : ℝ) + 1 / (q : ℝ) ^ 2)
  change 8 < ∑ k : Fin 7 × Fin 7 × Fin 7, w k.1.val k.2.1.val k.2.2.val
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_succ, Fin.val_zero]
  norm_num [w, Int.natAbs]

private theorem lattice_tail_bound
    (hs : ∀ t > 1 / 2, Summable (fun k : Fin 3 → ℤ => moment t (intPoint k)))
    (hi : IntegrableOn (fun t => t * ∑' k : Fin 3 → ℤ, moment t (intPoint k))
      (Ioi (1 / 2 : ℝ))) :
    (8 : ℝ) < ∫ t in Ioi (1 / 2 : ℝ), t * ∑' k : Fin 3 → ℤ, moment t (intPoint k) := by
  refine cube_certificate.trans_le ?_
  calc
    (∑ k : Fin 7 × Fin 7 × Fin 7, lowerTerm (latticeCube k)) ≤
        ∑ k : Fin 7 × Fin 7 × Fin 7, ∫ t in Ioi (1 / 2 : ℝ),
          t * moment t (intPoint (latticeCube k)) :=
      Finset.sum_le_sum fun k _ => lowerTerm_le_laplace _
    _ = ∫ t in Ioi (1 / 2 : ℝ), ∑ k : Fin 7 × Fin 7 × Fin 7,
          t * moment t (intPoint (latticeCube k)) :=
      (integral_finsetSum _ (fun k _ => lattice_tail_integrable_term _)).symm
    _ ≤ _ := by
      refine setIntegral_mono_on (integrable_finsetSum _ (fun k _ =>
        lattice_tail_integrable_term (latticeCube k))) hi measurableSet_Ioi ?_
      intro t ht
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by linarith [mem_Ioi.mp ht])
      calc
        (∑ i, moment t (intPoint (latticeCube i))) =
            ∑ k ∈ Finset.univ.map latticeCube, moment t (intPoint k) := by
          exact (Finset.sum_map _ _ (fun k => moment t (intPoint k))).symm
        _ ≤ _ := (hs t ht).sum_le_tsum _ (fun k _ => by unfold moment; positivity)

private def intTriple : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun k := (k 0, k 1, k 2)
  invFun k := ![k.1, k.2.1, k.2.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem summable_triple {u v w : ℤ → ℝ} (hu : Summable u)
    (hv : Summable v) (hw : Summable w) :
    Summable (fun k : Fin 3 → ℤ => u (k 0) * (v (k 1) * w (k 2))) := by
  exact (intTriple.summable_iff (f := fun k : ℤ × ℤ × ℤ => u k.1 * (v k.2.1 * w k.2.2))).mpr
    (summable_mul_of_summable_norm hu.norm (summable_mul_of_summable_norm hv.norm hw.norm).norm)

private theorem tsum_triple {u v w : ℤ → ℝ} (hu : Summable u)
    (hv : Summable v) (hw : Summable w) :
    (∑' k : Fin 3 → ℤ, u (k 0) * (v (k 1) * w (k 2))) =
      (∑' k, u k) * ((∑' k, v k) * (∑' k, w k)) := by
  rw [tsum_mul_tsum_of_summable_norm hv.norm hw.norm,
    tsum_mul_tsum_of_summable_norm hu.norm (summable_mul_of_summable_norm hv.norm hw.norm).norm]
  exact (intTriple.tsum_eq (fun k : ℤ × ℤ × ℤ => u k.1 * (v k.2.1 * w k.2.2)))

private theorem int_gaussian_summable (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => (k : ℝ) ^ p * exp (-a * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => (n : ℝ) ^ p * exp (-a * (n : ℝ) ^ 2)) := by
    refine (Real.summable_pow_mul_exp_neg_nat_mul p ha).of_nonneg_of_le
      (fun _ => by positivity) (fun n => ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h₀ : n ≤ n ^ 2 := by cases n <;> simp [pow_two]
    have h₁ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h₀
    exact mul_le_mul_of_nonpos_left h₁ (by linarith)
  refine ⟨by simpa using h, ?_⟩
  have H := h.mul_left ((-1 : ℝ) ^ p)
  apply H.congr
  intro n
  push_cast
  rw [neg_pow, neg_sq]
  ring

private theorem moment_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun k : Fin 3 → ℤ => moment t (intPoint k)) := by
  have H := summable_triple (int_gaussian_summable 4 ht) (int_gaussian_summable 0 ht)
    (int_gaussian_summable 0 ht)
  convert H using 1
  funext k
  rw [moment, nsq, show -(intPoint k 0 ^ 2 + intPoint k 1 ^ 2 + intPoint k 2 ^ 2) * t =
    -t * intPoint k 0 ^ 2 + (-t * intPoint k 1 ^ 2 + -t * intPoint k 2 ^ 2) by ring]
  simp [intPoint, exp_add, mul_assoc]

/- Differentiating the Gaussian theta identity twice gives the transformation for the fourth
moment. -/
private noncomputable def theta (p : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) ^ (2 * p) * exp (-t * (k : ℝ) ^ 2)

private theorem theta_deriv (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (theta p) (-theta (p + 1) t) t := by
  let g (k : ℤ) (s : ℝ) := (k : ℝ) ^ (2 * p) * exp (-s * (k : ℝ) ^ 2)
  let g' (k : ℤ) (s : ℝ) := -((k : ℝ) ^ (2 * (p + 1)) * exp (-s * (k : ℝ) ^ 2))
  have hnon (k : ℤ) : 0 ≤ (k : ℝ) ^ (2 * (p + 1)) := by
    rw [pow_mul]
    positivity
  have hd (k : ℤ) (s : ℝ) (_ : s ∈ Ioi (t / 2)) : HasDerivAt (g k) (g' k s) s := by
    have H := ((((hasDerivAt_id s).neg).mul_const ((k : ℝ) ^ 2)).exp).const_mul
      ((k : ℝ) ^ (2 * p))
    convert H using 1
    all_goals first | rfl | (simp [g', id, show 2 * (p + 1) = 2 * p + 2 by omega, pow_add]; ring)
  have hbd (k : ℤ) (s : ℝ) (hs : s ∈ Ioi (t / 2)) :
      ‖g' k s‖ ≤ (k : ℝ) ^ (2 * (p + 1)) * exp (-(t / 2) * (k : ℝ) ^ 2) := by
    change ‖-((k : ℝ) ^ (2 * (p + 1)) * exp (-s * (k : ℝ) ^ 2))‖ ≤ _
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (hnon k) (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hnon k)
    exact mul_le_mul_of_nonneg_right (by linarith [mem_Ioi.mp hs]) (sq_nonneg _)
  have ht' : t ∈ Ioi (t / 2) := by exact mem_Ioi.mpr (by linarith)
  have H := hasDerivAt_tsum_of_isPreconnected
    (int_gaussian_summable (2 * (p + 1)) (by linarith : 0 < t / 2)) isOpen_Ioi
    (convex_Ioi (t / 2)).isPreconnected hd hbd ht' (int_gaussian_summable (2 * p) ht) ht'
  have he : (∑' k, g' k t) = -theta (p + 1) t := by simp [g', theta, tsum_neg]
  rw [← he]
  exact H

private theorem theta_transform {t : ℝ} (ht : 0 < t) :
    theta 0 t = sqrt π * t ^ (-1 / 2 : ℝ) * theta 0 (π ^ 2 / t) := by
  have hπ := Real.pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq (a := t / π) (div_pos ht hπ)
  simp only [theta, mul_zero, pow_zero, one_mul]
  have hl : -π * (t / π) = -t := by field_simp
  have hr : -π / (t / π) = -(π ^ 2 / t) := by field_simp
  rw [hl, hr] at h
  rw [h, Real.div_rpow ht.le hπ.le, neg_div, Real.rpow_neg ht.le]
  simp [Real.sqrt_eq_rpow, div_eq_mul_inv]

private noncomputable def pref (t : ℝ) : ℝ := sqrt π * t ^ (-1 / 2 : ℝ)

private noncomputable def dualTime (t : ℝ) : ℝ := π ^ 2 / t

private theorem pref_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt pref (-pref t / (2 * t)) t := by
  have H := (hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul (sqrt π)
  have he : sqrt π * ((-1 / 2 : ℝ) * t ^ (-1 / 2 - 1 : ℝ)) = -pref t / (2 * t) := by
    rw [Real.rpow_sub_one ht.ne']
    unfold pref
    ring
  rw [← he]
  exact H

private theorem dualTime_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt dualTime (-dualTime t / t) t := by
  have H := (hasDerivAt_const t (π ^ 2)).div (hasDerivAt_id t) ht.ne'
  have he : (0 * id t - π ^ 2 * 1) / id t ^ 2 = -dualTime t / t := by
    simp [dualTime, pow_two, div_div, neg_div]
  rw [← he]
  exact H

private theorem theta_transform_first {t : ℝ} (ht : 0 < t) :
    theta 1 t = pref t / t * (theta 0 (dualTime t) / 2 - dualTime t * theta 1 (dualTime t)) := by
  have hD : 0 < dualTime t := by unfold dualTime; positivity
  have Hd := ((pref_deriv ht).mul ((theta_deriv 0 hD).comp t (dualTime_deriv ht)))
  have He : (fun s => pref s * theta 0 (dualTime s)) =ᶠ[𝓝 t] theta 0 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (theta_transform hs).symm
  have H := (Hd.congr_of_eventuallyEq He.symm).deriv.symm.trans (theta_deriv 0 ht).deriv
  simp only [Function.comp_apply, zero_add] at H
  rw [← neg_inj, ← H]
  field_simp [ht.ne']
  ring

private theorem theta_transform_fourth {t : ℝ} (ht : 0 < t) :
    theta 2 t = pref t / t ^ 2 *
      (3 / 4 * theta 0 (dualTime t) - 3 * dualTime t * theta 1 (dualTime t) +
        dualTime t ^ 2 * theta 2 (dualTime t)) := by
  have hD : 0 < dualTime t := by unfold dualTime; positivity
  have Hd := dualTime_deriv ht
  have h1 := (theta_deriv 0 hD).comp t Hd
  have h2 := (theta_deriv 1 hD).comp t Hd
  have Hp := (pref_deriv ht).div (hasDerivAt_id t) ht.ne'
  have Hr := Hp.mul ((h1.div_const 2).sub (Hd.mul h2))
  have He : (fun s => pref s / s * (theta 0 (dualTime s) / 2 -
      dualTime s * theta 1 (dualTime s))) =ᶠ[𝓝 t] theta 1 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (theta_transform_first hs).symm
  have H := (Hr.congr_of_eventuallyEq He.symm).deriv.symm.trans (theta_deriv 1 ht).deriv
  simp only [Function.comp_apply, id_eq, zero_add, Nat.reduceAdd, Pi.sub_apply, Pi.mul_apply, Pi.div_apply] at H
  rw [← neg_inj]
  rw [← H]
  field_simp
  ring

private theorem nsq_smul (h : ℝ) (x : Fin 3 → ℝ) : nsq (h • x) = h ^ 2 * nsq x := by
  simp [nsq, Pi.smul_apply, smul_eq_mul]
  ring

private theorem angular_le_one (x : Fin 3 → ℝ) : x 0 ^ 4 / nsq x ^ 2 ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    simp [nsq]
  apply (div_le_iff₀ (pow_pos (nsq_pos hx) 2)).mpr
  rw [one_mul, show x 0 ^ 4 = (x 0 ^ 2) ^ 2 by ring]
  apply pow_le_pow_left₀ (sq_nonneg _)
  unfold nsq
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem gaussian_scaled_laplace {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ) :
    IntegrableOn (fun t => (t - h ^ 2) * moment t x) (Ioi (h ^ 2)) ∧
    f (fun y => exp (-nsq y)) (h • x) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * moment t x := by
  by_cases hx : x = 0
  · subst x
    simp [f, moment]
  have hq := nsq_pos hx
  have hx' : h • x ≠ 0 := smul_ne_zero hh.ne' hx
  have H := laplace_tail (nsq x) (h ^ 2) (h ^ 2) hq le_rfl
  have he : (fun t => (t - h ^ 2) * moment t x) =
      (fun t => x 0 ^ 4 * ((t - h ^ 2) * exp (-nsq x * t))) := by
    funext t
    unfold moment
    ring
  rw [he, integral_const_mul, H.2, f, if_neg hx', nsq_smul]
  refine ⟨H.1.const_mul _, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, sub_self, zero_div, zero_add]
  rw [show -(h ^ 2 * nsq x) = -nsq x * h ^ 2 by ring]
  field_simp [hh.ne', hq.ne']

private theorem gaussian_scaled_bound (h : ℝ) (x : Fin 3 → ℝ) :
    0 ≤ f (fun y => exp (-nsq y)) (h • x) ∧
      f (fun y => exp (-nsq y)) (h • x) ≤ exp (-nsq x * h ^ 2) := by
  by_cases hx : h • x = 0
  · simp [f, hx, exp_nonneg]
  rw [f, if_neg hx]
  constructor
  · positivity
  · rw [nsq_smul, show -(h ^ 2 * nsq x) = -nsq x * h ^ 2 by ring]
    simpa only [one_mul, nsq_smul] using mul_le_mul_of_nonneg_right (angular_le_one (h • x))
      (exp_nonneg (-nsq x * h ^ 2))

private theorem gaussian_weight_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Fin 3 → ℝ => exp (-nsq x * a)) := by
  have h : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, exp (-a * x i ^ 2)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ha)
  have he (x : Fin 3 → ℝ) : exp (-nsq x * a) = ∏ i : Fin 3, exp (-a * x i ^ 2) := by
    rw [← exp_sum, Fin.sum_univ_three, nsq]
    congr 1
    ring
  simpa only [he] using h

private theorem gaussian_weight_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin 3 → ℤ => exp (-nsq (intPoint k) * a)) := by
  have h₀ : Summable (fun k : ℤ => exp (-a * (k : ℝ) ^ 2)) := by
    simpa using int_gaussian_summable 0 ha
  have h := summable_triple h₀ h₀ h₀
  apply h.congr
  intro k
  rw [← exp_add, ← exp_add, nsq]
  simp only [intPoint]
  congr 1
  ring

private theorem gaussian_integral_exchange {h : ℝ} (hh : 0 < h) :
    (∫ x, f (fun y => exp (-nsq y)) (h • x)) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * ∫ x, moment t x := by
  let μ : Measure ℝ := volume.restrict (Ioi (h ^ 2))
  let G : (Fin 3 → ℝ) × ℝ → ℝ := fun p => (p.2 - h ^ 2) * moment p.2 p.1
  have hnsq : Continuous nsq := by unfold nsq; fun_prop
  have hG : Continuous G := by unfold G moment; fun_prop
  have he (x : Fin 3 → ℝ) : (∫ t, ‖G (x,t)‖ ∂μ) = f (fun y => exp (-nsq y)) (h • x) := by
    rw [(gaussian_scaled_laplace hh x).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (by unfold moment; positivity))
  have hi : Integrable G (volume.prod μ) := by
    apply (integrable_prod_iff hG.measurable.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun x => (gaussian_scaled_laplace hh x).1), ?_⟩
    simp_rw [he]
    apply (gaussian_weight_integrable (pow_pos hh 2)).mono'
    · apply Measurable.aestronglyMeasurable
      have hf : Measurable (f (fun y => exp (-nsq y))) := by
        unfold f
        exact Measurable.ite (isClosed_singleton.measurableSet) measurable_const (by fun_prop)
      exact hf.comp (by fun_prop)
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (gaussian_scaled_bound h x).1]
        exact (gaussian_scaled_bound h x).2
  calc
    _ = ∫ x, ∫ t, G (x,t) ∂μ := by simp_rw [(gaussian_scaled_laplace hh _).2]; rfl
    _ = ∫ t, (∫ x, G (x,t)) ∂μ :=
      integral_integral_swap (f := fun x t => G (x,t)) hi
    _ = _ := by simp [G, μ, integral_const_mul]

private theorem gaussian_sum_exchange {h : ℝ} (hh : 0 < h) :
    (∑' k : Fin 3 → ℤ, f (fun y => exp (-nsq y)) (h • intPoint k)) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * ∑' k : Fin 3 → ℤ, moment t (intPoint k) := by
  simp_rw [(gaussian_scaled_laplace hh _).2, ← tsum_mul_left]
  apply integral_tsum_of_summable_integral_norm (fun k => (gaussian_scaled_laplace hh _).1)
  have he (k : Fin 3 → ℤ) :
      (∫ t in Ioi (h ^ 2), ‖(t - h ^ 2) * moment t (intPoint k)‖) =
        f (fun y => exp (-nsq y)) (h • intPoint k) := by
    rw [(gaussian_scaled_laplace hh _).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (by unfold moment; positivity))
  simp_rw [he]
  exact (gaussian_weight_summable (pow_pos hh 2)).of_nonneg_of_le
    (fun k => (gaussian_scaled_bound h (intPoint k)).1)
    (fun k => (gaussian_scaled_bound h (intPoint k)).2)

private noncomputable def continuum (t : ℝ) : ℝ := (3 / 4) * π ^ (3 / 2 : ℝ) * t ^ (-7 / 2 : ℝ)

private noncomputable def lattice (t : ℝ) : ℝ := ∑' k : Fin 3 → ℤ, moment t (intPoint k)

private noncomputable def defect (t : ℝ) : ℝ := continuum t - lattice t

private theorem continuum_pref {t : ℝ} (ht : 0 < t) :
    continuum t = 3 / 4 * (pref t) ^ 3 / t ^ 2 := by
  have h₁ : (sqrt π) ^ (3 : ℕ) = π ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    norm_num
  have h₂ : (t ^ (-1 / 2 : ℝ)) ^ (3 : ℕ) = t ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    norm_num
  rw [continuum, pref, mul_pow, h₁, h₂, div_eq_mul_inv, ← mul_assoc]
  have hpow : t ^ (-7 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) * (t ^ (2 : ℕ))⁻¹ := by
    rw [show (-7 / 2 : ℝ) = -3 / 2 + -(2 : ℝ) by norm_num, Real.rpow_add ht,
      Real.rpow_neg ht.le, Real.rpow_ofNat]
  rw [hpow]
  ring

private theorem continuum_mul {t : ℝ} (ht : 0 < t) :
    t * continuum t = (3 / 4) * π ^ (3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ) := by
  have he : t * t ^ (-7 / 2 : ℝ) = t ^ (-5 / 2 : ℝ) := by
    rw [show (-5 / 2 : ℝ) = 1 + (-7 / 2) by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [continuum, ← he]
  ring

private theorem lattice_factor {t : ℝ} (ht : 0 < t) :
    lattice t = theta 2 t * (theta 0 t * theta 0 t) := by
  have h := tsum_triple (int_gaussian_summable 4 ht) (int_gaussian_summable 0 ht)
    (int_gaussian_summable 0 ht)
  rw [lattice]
  unfold theta
  convert h using 1
  apply tsum_congr
  intro k
  rw [moment, nsq, show -(intPoint k 0 ^ 2 + intPoint k 1 ^ 2 + intPoint k 2 ^ 2) * t =
    -t * intPoint k 0 ^ 2 + (-t * intPoint k 1 ^ 2 + -t * intPoint k 2 ^ 2) by ring]
  simp [intPoint, exp_add, mul_assoc]

private theorem theta_zero_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ theta 0 t := by
  simpa [theta] using (int_gaussian_summable 0 ht).sum_le_tsum ({0} : Finset ℤ)
    (fun z _ => by positivity)

set_option maxHeartbeats 1500000 in
private theorem small_time_sign {t : ℝ} (ht : 0 < t) (hT : t ≤ 1 / 2) : defect t ≤ 0 := by
  let d := dualTime t
  have hd : 0 < d := by dsimp [d, dualTime]; positivity
  have hp : 0 ≤ pref t := by unfold pref; positivity
  have h₀ : pref t ≤ theta 0 t := by
    rw [theta_transform ht]
    exact le_mul_of_one_le_right hp (theta_zero_ge_one hd)
  let u (z : ℤ) := (3 / 4 - 3 * (d * (z : ℝ) ^ 2) + (d * (z : ℝ) ^ 2) ^ 2) *
    exp (-d * (z : ℝ) ^ 2)
  have he (z : ℤ) : u z =
      (3 / 4) * ((z : ℝ) ^ 0 * exp (-d * (z : ℝ) ^ 2)) -
      (3 * d) * ((z : ℝ) ^ 2 * exp (-d * (z : ℝ) ^ 2)) +
      d ^ 2 * ((z : ℝ) ^ 4 * exp (-d * (z : ℝ) ^ 2)) := by
    dsimp [u]
    ring
  have hsum : Summable u := by
    change Summable (fun z => u z)
    simp_rw [he]
    exact (((int_gaussian_summable 0 hd).mul_left _).sub
      ((int_gaussian_summable 2 hd).mul_left _)).add ((int_gaussian_summable 4 hd).mul_left _)
  have hu (z : ℤ) : 0 ≤ u z := by
    apply mul_nonneg _ (exp_nonneg _)
    have hdz : d * (z : ℝ) ^ 2 = π ^ 2 * (z : ℝ) ^ 2 / t := by
      unfold d dualTime
      ring
    rw [hdz]
    exact poisson_quartic_nonnegative ht hT z
  have hsum0 : (3 / 4 : ℝ) ≤ ∑' z, u z := by
    simpa [u] using hsum.sum_le_tsum ({0} : Finset ℤ) (fun z _ => hu z)
  have he' : (∑' z, u z) =
      3 / 4 * theta 0 d - 3 * d * theta 1 d + d ^ 2 * theta 2 d := by
    simp_rw [he]
    have h₀s := (int_gaussian_summable 0 hd).mul_left (3 / 4)
    have h₁s := (int_gaussian_summable 2 hd).mul_left (3 * d)
    have h₂s := (int_gaussian_summable 4 hd).mul_left (d ^ 2)
    rw [(h₀s.sub h₁s).tsum_add h₂s, h₀s.tsum_sub h₁s,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rfl
  have h₂ : pref t / t ^ 2 * (3 / 4) ≤ theta 2 t := by
    rw [theta_transform_fourth ht]
    exact mul_le_mul_of_nonneg_left (he' ▸ hsum0) (by positivity)
  have hb₀ : 0 ≤ theta 0 t := hp.trans h₀
  have hb₂ : 0 ≤ pref t / t ^ 2 * (3 / 4) := by positivity
  rw [defect, sub_nonpos, lattice_factor ht, continuum_pref ht]
  calc
    _ = (pref t / t ^ 2 * (3 / 4)) * (pref t * pref t) := by ring
    _ ≤ _ := mul_le_mul h₂ (mul_le_mul h₀ h₀ hp hb₀) (mul_nonneg hp hp) (hb₂.trans h₂)

private theorem continuum_weight_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * continuum t) (Ioi a) := by
  have H := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1) ha).const_mul
    ((3 / 4 : ℝ) * π ^ (3 / 2 : ℝ))
  exact IntegrableOn.congr_fun H (fun t ht => (continuum_mul (ha.trans ht)).symm) measurableSet_Ioi

private theorem defect_negative
    (hi : IntegrableOn (fun t => t * defect t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), t * defect t) < -(2 / 25) := by
  have hs : IntegrableOn (fun t => t * defect t) (Ioc 0 (1 / 2)) :=
    hi.mono_set Ioc_subset_Ioi_self
  have hl : IntegrableOn (fun t => t * defect t) (Ioi (1 / 2)) :=
    hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have hs0 : (∫ t in Ioc (0 : ℝ) (1 / 2), t * defect t) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioc
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (small_time_sign ht.1 ht.2)
  have hC := continuum_weight_integrable (by norm_num : (0 : ℝ) < 1 / 2)
  have hL : IntegrableOn (fun t => t * lattice t) (Ioi (1 / 2)) := by
    have H := hC.sub hl
    have he : (fun t : ℝ => t * continuum t - t * defect t) = fun t => t * lattice t := by
      funext t
      unfold defect
      ring
    change IntegrableOn (fun t => t * continuum t - t * defect t) _ at H
    simpa only [he] using H
  have hCbound : (∫ t in Ioi (1 / 2 : ℝ), t * continuum t) < 79 / 10 := by
    convert continuum_tail using 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      continuum_mul ((by norm_num : (0 : ℝ) < 1 / 2).trans ht))
  have hLbound : (8 : ℝ) < ∫ t in Ioi (1 / 2 : ℝ), t * lattice t :=
    lattice_tail_bound (fun t ht => moment_summable (by linarith)) hL
  have hsplit : (∫ t in Ioi (1 / 2 : ℝ), t * defect t) =
      (∫ t in Ioi (1 / 2 : ℝ), t * continuum t) -
      (∫ t in Ioi (1 / 2 : ℝ), t * lattice t) := by
    simpa only [defect, mul_sub] using integral_sub hC hL
  have hd : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2)) :=
    disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
    setIntegral_union hd measurableSet_Ioi hs hl, hsplit]
  linarith

private theorem continuum_integral {t : ℝ} (ht : 0 < t) :
    (∫ x, moment t x) = continuum t := by
  let g : Fin 3 → ℝ → ℝ := ![fun x => x ^ 4 * exp (-t * x ^ 2),
    fun x => exp (-t * x ^ 2), fun x => exp (-t * x ^ 2)]
  have he (x : Fin 3 → ℝ) : moment t x = ∏ i : Fin 3, g i (x i) := by
    rw [Fin.prod_univ_three, moment, nsq, show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * t =
      -t * x 0 ^ 2 + (-t * x 1 ^ 2 + -t * x 2 ^ 2) by ring, exp_add, exp_add]
    change x 0 ^ 4 * _ = (x 0 ^ 4 * exp (-t * x 0 ^ 2)) *
      exp (-t * x 1 ^ 2) * exp (-t * x 2 ^ 2)
    ring
  simp_rw [he, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  change ((∫ x : ℝ, x ^ 4 * exp (-t * x ^ 2)) * (∫ x : ℝ, exp (-t * x ^ 2)) *
    (∫ x : ℝ, exp (-t * x ^ 2))) = continuum t
  have HG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) two_pos (by norm_num) ht
  have g25 : Gamma (5 / 2 : ℝ) = 3 / 4 * sqrt π := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hf : (∫ x : ℝ, x ^ 4 * exp (-t * x ^ 2)) = (3 / 4) * sqrt π * t ^ (-5 / 2 : ℝ) := by
    calc
      _ = ∫ x : ℝ, |x| ^ (4 : ℝ) * exp (-t * |x| ^ (2 : ℝ)) := by
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        rw [Real.rpow_ofNat, Real.rpow_ofNat, sq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
        ring
      _ = _ := by
        change (∫ x : ℝ, (fun y : ℝ => y ^ (4 : ℝ) * exp (-t * y ^ (2 : ℝ))) |x|) = _
        rw [integral_comp_abs (f := fun y : ℝ => y ^ (4 : ℝ) * exp (-t * y ^ (2 : ℝ))), HG]
        norm_num [g25]
        ring
  rw [hf, integral_gaussian, mul_assoc ((3 / 4) * sqrt π * t ^ (-5 / 2 : ℝ)),
    ← sq, sq_sqrt (div_nonneg Real.pi_pos.le ht.le), continuum]
  have hπ : sqrt π * π = π ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  rw [show (-7 / 2 : ℝ) = -5 / 2 - 1 by norm_num, Real.rpow_sub_one ht.ne', ← hπ]
  ring

private theorem lattice_weight_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * lattice t) (Ioi a) := by
  have hbase := (laplace_tail (1 / 2) 0 a (by norm_num) ha.le).1
  have H := hbase.mul_const (lattice (a / 2))
  refine H.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold lattice moment
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))] with t ht
    have ht0 : 0 < t := ha.trans ht
    have hl0 : 0 ≤ lattice t := by
      unfold lattice
      exact tsum_nonneg fun _ => by unfold moment; positivity
    rw [Real.norm_of_nonneg (mul_nonneg ht0.le hl0), sub_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht0.le
    unfold lattice
    rw [← tsum_mul_left]
    refine (moment_summable ht0).tsum_le_tsum ?_
      ((moment_summable (by linarith : 0 < a / 2)).mul_left _)
    intro k
    by_cases hk : k = 0
    · subst k
      simp [moment, intPoint]
    have hk' : intPoint k ≠ 0 := by
      intro h
      apply hk
      ext i
      have hh : (k i : ℝ) = 0 := congr_fun h i
      exact_mod_cast hh
    have hq : 1 ≤ nsq (intPoint k) := by
      rw [← qInt_cast]
      have hq0 : 0 < (qInt k : ℝ) := qInt_cast k ▸ nsq_pos hk'
      have hn : 1 ≤ qInt k := by
        exact Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hq0)
      exact_mod_cast hn
    rw [moment, moment, ← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h₁ : t / 2 ≤ t - a / 2 := by linarith [mem_Ioi.mp ht]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ nsq (intPoint k) by linarith)
    have h₃ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ t / 2)
    linarith [h₃.trans h₂]

/- The Laplace representation expresses the scaled Gaussian error as a weighted integral of the
difference of the two moments. -/
private theorem gaussian_error_identity {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * err (fun x => exp (-nsq x)) n =
      ∫ t in Ioi (((n : ℝ)⁻¹) ^ (2 : ℕ)), (t - ((n : ℝ)⁻¹) ^ (2 : ℕ)) * defect t := by
  let h := (n : ℝ)⁻¹
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := inv_pos.mpr hn0
  have ha : 0 < h ^ 2 := pow_pos hh 2
  have hM : IntegrableOn (fun t => (t - h ^ 2) * continuum t) (Ioi (h ^ 2)) := by
    apply (continuum_weight_integrable ha).mono'
    · unfold continuum
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := h ^ 2))] with t ht
      have hnon : 0 ≤ continuum t := by
        have ht0 : 0 < t := ha.trans ht
        unfold continuum
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hnon)]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) hnon
  have hL : IntegrableOn (fun t => (t - h ^ 2) * lattice t) (Ioi (h ^ 2)) := by
    apply (lattice_weight_integrable ha).mono'
    · unfold lattice moment
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := h ^ 2))] with t ht
      have hnon : 0 ≤ lattice t := tsum_nonneg fun _ => by unfold moment; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hnon)]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) hnon
  have hscale := Measure.integral_comp_smul_of_nonneg volume (f (fun x => exp (-nsq x))) h (hR := hh.le)
  have hC : (n : ℝ) ^ 3 * (∫ x, f (fun y => exp (-nsq y)) x) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * continuum t := by
    rw [show (n : ℝ) ^ 3 = (h ^ 3)⁻¹ by simp [h, inv_pow]]
    simp only [show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp [Module.finrank_fintype_fun_eq_card]] at hscale
    rw [← smul_eq_mul, ← hscale, gaussian_integral_exchange hh]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [continuum_integral (ha.trans ht)])
  have hS (k : Fin 3 → ℤ) : (fun i => (k i : ℝ) / n) = h • intPoint k := by
    funext i
    simp [h, intPoint, div_eq_mul_inv, mul_comm]
  unfold err
  simp_rw [hS]
  rw [mul_sub, ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ hn0.ne'), one_mul, hC,
    gaussian_sum_exchange hh]
  simpa only [defect, mul_sub, lattice] using (integral_sub hM hL).symm

private abbrev X := Fin 3 → ℝ
private abbrev L := Fin 3 → ℤ

private theorem dimX : Module.finrank ℝ X = 3 := by
  simp [Module.finrank_fintype_fun_eq_card]

private theorem sq_norm_le_nsq (x : X) : ‖x‖ ^ 2 ≤ nsq x := by
  have hn : 0 ≤ nsq x := by unfold nsq; positivity
  have h : ‖x‖ ≤ sqrt (nsq x) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have hs : (x i) ^ 2 ≤ nsq x := by
      fin_cases i
      · change x 0 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · change x 1 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · change x 2 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [sq_sqrt hn, sq_abs (x i), abs_nonneg (x i), sqrt_nonneg (nsq x)]
  simpa only [sq_sqrt hn] using pow_le_pow_left₀ (norm_nonneg x) h 2

private noncomputable def den (x : X) : ℝ :=
  nsq x + expNegInvGlue (1 - 2 * nsq x)

private theorem den_pos (x : X) : 0 < den x := by
  unfold den
  by_cases hx : x = 0
  · subst x
    simp [nsq, expNegInvGlue.pos_of_pos]
  · exact add_pos_of_pos_of_nonneg (nsq_pos hx) (expNegInvGlue.nonneg _)

private theorem den_eq (x : X) (hx : (1 / 2 : ℝ) ≤ nsq x) : den x = nsq x := by
  simp [den, expNegInvGlue.zero_of_nonpos (show 1 - 2 * nsq x ≤ 0 by linarith)]

private theorem nsq_smooth : ContDiff ℝ ∞ nsq := by unfold nsq; fun_prop

private theorem den_smooth : ContDiff ℝ ∞ den := by
  unfold den
  have h := nsq_smooth
  exact h.add (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul h)))

private theorem iterated_affine {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : F → G) (hH : ContDiff ℝ ∞ H) (a : F) (e : E →L[ℝ] F) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (fun y => H (a + e y)) x =
      (iteratedFDeriv ℝ j H (a + e x)).compContinuousLinearMap (fun _ => e) := by
  have h : ContDiff ℝ ∞ (fun z => H (a + z)) := hH.comp (contDiff_const.add contDiff_id)
  rw [show (fun y => H (a + e y)) = (fun z => H (a + z)) ∘ e by rfl,
    e.iteratedFDeriv_comp_right h x (ENat.natCast_le_of_coe_top_le_withTop le_rfl j), iteratedFDeriv_comp_add_left]

private theorem iterated_affine_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : F → ℝ) {s : Set F} (ho : IsOpen s)
    (hH : ContDiffOn ℝ ∞ H s) (a : F) (e : E →L[ℝ] F) (j : ℕ) (x : E) (hx : a + e x ∈ s) :
    iteratedFDeriv ℝ j (fun y => H (a + e y)) x =
      (iteratedFDeriv ℝ j H (a + e x)).compContinuousLinearMap (fun _ => e) := by
  let t := (a + ·) ⁻¹' s
  have ht : IsOpen t := ho.preimage (continuous_const.add continuous_id)
  have he : IsOpen (e ⁻¹' t) := ht.preimage e.continuous
  have hd : ContDiffOn ℝ ∞ (fun z => H (a + z)) t :=
    hH.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hx' : e x ∈ t := hx
  have hh := e.iteratedFDerivWithin_comp_right hd ht.uniqueDiffOn he.uniqueDiffOn hx'
    (i := j) (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  rw [iteratedFDerivWithin_of_isOpen j he hx', iteratedFDerivWithin_of_isOpen j ht hx',
    iteratedFDeriv_comp_add_left] at hh
  exact hh

/- A smooth family that is even in a parameter and vanishes at parameter zero is quadratically
small on compact sets. -/
private theorem quadratic_parameter (H : ℝ × X → ℝ) (hs : ContDiff ℝ ∞ H)
    (hz : ∀ x, H (0, x) = 0) (he : ∀ t x, H (-t, x) = H (t, x)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ j (fun y => H (t, y)) x‖ ≤ B * t ^ 2 := by
  let e : X →L[ℝ] ℝ × X := ContinuousLinearMap.inr ℝ ℝ X
  let T := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (ι := Fin j) (fun _ => e)
  let D := fun p : ℝ × X => T (iteratedFDeriv ℝ j H p)
  have hd : ContDiff ℝ ∞ D :=
    T.contDiff.comp (hs.iteratedFDeriv_right (by
      change ((⊤ : ℕ∞) : ℕ∞ω) + (j : ℕ∞) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      rw [← WithTop.coe_add, top_add]))
  have hD (t : ℝ) (x : X) : D (t, x) = iteratedFDeriv ℝ j (fun y => H (t, y)) x := by
    have hh := iterated_affine H hs (t, (0 : X)) e j x
    simpa [D, T, e] using hh.symm
  have hDz (x : X) : D (0, x) = 0 := by
    rw [hD, show (fun y => H (0, y)) = fun _ => 0 from funext hz]
    cases j <;> simp
  have hDe (t : ℝ) (x : X) : D (-t, x) = D (t, x) := by
    rw [hD, hD, show (fun y => H (-t, y)) = fun y => H (t, y) from funext (he t)]
  let v : ℝ × X := (1, 0)
  let D₁ := fun p => fderiv ℝ D p v
  let D₂ := fun p => fderiv ℝ D₁ p v
  have hd₁ : ContDiff ℝ ∞ D₁ := (hd.fderiv_right (by simp)).clm_apply contDiff_const
  have hd₂ : Continuous D₂ := ((hd₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have deriv_D (t : ℝ) (x : X) : HasDerivAt (fun a => D (a, x)) (D₁ (t, x)) t := by
    have hlin : HasDerivAt (fun a : ℝ => (a, x)) v t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
  have deriv_D₁ (t : ℝ) (x : X) : HasDerivAt (fun a => D₁ (a, x)) (D₂ (t, x)) t := by
    have hlin : HasDerivAt (fun a : ℝ => (a, x)) v t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd₁.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
  have hd₁z (x : X) : D₁ (0, x) = 0 := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hb : HasDerivAt (fun a => D (a, x)) (D₁ (0, x)) (-(0 : ℝ)) := by simpa using deriv_D 0 x
    have h : HasDerivAt (fun a => D (-a, x)) (-D₁ (0, x)) 0 := by
      simpa only [Function.comp_def, neg_one_smul] using hb.scomp_of_eq (0 : ℝ) hn rfl
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun a => (hDe a x).symm)
    have heq := (deriv_D 0 x).unique h'
    have htwo : (2 : ℝ) • D₁ (0, x) = 0 := by
      rw [two_smul, eq_neg_iff_add_eq_zero.mp heq]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : X) 1)).exists_bound_of_continuousOn
    (f := D₂) hd₂.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht x hx => ?_⟩
  have hb (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) : ‖D₂ (a, x)‖ ≤ max B 0 :=
    (hB (a, x) ⟨⟨ha.1, ha.2.le⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩).trans
      (le_max_left _ _)
  have hb₁ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : ‖D₁ (a, x)‖ ≤ max B 0 * a := by
    simpa [hd₁z x] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun a _ => (deriv_D₁ a x).hasDerivWithinAt) hb a ha
  have hb₂ (a : ℝ) (ha : a ∈ Ico (0 : ℝ) t) : ‖D₁ (a, x)‖ ≤ max B 0 * t :=
    (hb₁ a ⟨ha.1, ha.2.le.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left ha.2.le (le_max_right _ _))
  rw [← hD]
  simpa [hDz x, pow_two, mul_assoc] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun a _ => (deriv_D a x).hasDerivWithinAt) hb₂ t ⟨ht.1, le_rfl⟩

private noncomputable def remainder (Ψ : X → ℝ) (x : X) : ℝ :=
  (x 0 ^ 4 / nsq x ^ 2) * (Ψ x - exp (-nsq x))

private theorem remainder_eq (Ψ : X → ℝ) (x : X) :
    remainder Ψ x = f Ψ x - f (fun y => exp (-nsq y)) x := by
  by_cases hx : x = 0
  · subst x
    simp [remainder, f]
  · simp [remainder, f, hx, mul_sub]

private theorem remainder_smoothAt (Ψ : X → ℝ) (hs : ContDiff ℝ ∞ Ψ) {x : X}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (remainder Ψ) x := by
  unfold remainder
  have hd := nsq_smooth.contDiffAt (x := x)
  exact ((contDiffAt_apply ℝ ℝ (0 : Fin 3) x).pow 4 |>.div (hd.pow 2)
    (pow_ne_zero _ (nsq_pos hx).ne')).mul (hs.contDiffAt.sub hd.neg.exp)

private theorem remainder_measurable (Ψ : X → ℝ) (hs : ContDiff ℝ ∞ Ψ) :
    Measurable (remainder Ψ) := by
  unfold remainder nsq
  have := hs.continuous
  fun_prop

private theorem remainder_bounds (Ψ : X → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x : X, ‖remainder Ψ x‖ ≤ B * ‖x‖ ^ 2) ∧
      (∀ x : X, x ≠ 0 →
        ‖iteratedFDeriv ℝ 4 (remainder Ψ) x‖ ≤ B / ‖x‖ ^ 2 ∧
        (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 (remainder Ψ) x‖ ≤ B / ‖x‖ ^ 4)) := by
  let A (y : X) := y 0 ^ 4 / den y ^ 2
  have ha : ContDiff ℝ ∞ A := (by fun_prop : ContDiff ℝ ∞ (fun y : X => y 0 ^ 4)).div
    (den_smooth.pow 2) (fun y => pow_ne_zero _ (den_pos y).ne')
  let H (p : ℝ × X) := A p.2 * (Ψ (p.1 • p.2) - exp (-nsq (p.1 • p.2)))
  have hh : ContDiff ℝ ∞ H := by
    have hi : ContDiff ℝ ∞ (fun p : ℝ × X => p.1 • p.2) := by fun_prop
    exact (ha.comp contDiff_snd).mul ((hs.comp hi).sub ((nsq_smooth.comp hi).neg.exp))
  have hz (y : X) : H (0, y) = 0 := by simp [H, h0, nsq]
  have he (t : ℝ) (y : X) : H (-t, y) = H (t, y) := by
    have h : nsq ((-t) • y) = nsq (t • y) := by rw [nsq_smul, nsq_smul, neg_sq]
    simp only [H, h, hr _ _ h]
  let J (p : ℝ × X) := -A p.2 * expNegInvGlue (p.1 ^ 2 / den p.2)
  have hj : ContDiff ℝ ∞ J := (ha.comp contDiff_snd).neg.mul
    (expNegInvGlue.contDiff.comp ((contDiff_fst.pow 2).div (den_smooth.comp contDiff_snd)
      (fun p => (den_pos p.2).ne')))
  have hjz (y : X) : J (0, y) = 0 := by simp [J]
  have hje (t : ℝ) (y : X) : J (-t, y) = J (t, y) := by simp [J]
  obtain ⟨B₀, hB₀, hb₀⟩ := quadratic_parameter H hh hz he 0
  obtain ⟨B₁, hB₁, hb₁⟩ := quadratic_parameter H hh hz he 4
  obtain ⟨B₂, hB₂, hb₂⟩ := quadratic_parameter J hj hjz hje 4
  let B := B₀ + B₁ + B₂ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have near (x : X) (hx : x ≠ 0) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun y => H (‖x‖, y)) (‖x‖⁻¹ • x)‖ =
        ‖x‖ ^ i * ‖iteratedFDeriv ℝ i (remainder Ψ) x‖ := by
    let r := ‖x‖
    let y := r⁻¹ • x
    have hr0 : 0 < r := norm_pos_iff.mpr hx
    have hy : ‖y‖ = 1 := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      exact inv_mul_cancel₀ hr0.ne'
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hns : 1 / 2 < nsq y := by nlinarith [sq_norm_le_nsq y]
    have heq : (fun z => H (r, z)) =ᶠ[𝓝 y] (fun z => remainder Ψ (r • z)) := by
      filter_upwards [nsq_smooth.continuous.continuousAt.eventually_const_lt hns] with z hz
      have hh := den_eq z hz.le
      simp only [H, A, hh, remainder, nsq_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hr0.ne']
    rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
    have Hscale : iteratedFDeriv ℝ i (fun z => remainder Ψ (r • z)) y =
        r ^ i • iteratedFDeriv ℝ i (remainder Ψ) (r • y) := by
      let e : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
      have h := iterated_affine_on (remainder Ψ) (s := ({0} : Set X)ᶜ)
        isOpen_compl_singleton (fun z hz => (remainder_smoothAt Ψ hs hz).contDiffWithinAt)
        (0 : X) e i y (by simpa [e, hxy] using hx)
      have h' : iteratedFDeriv ℝ i (fun z => remainder Ψ (r • z)) y =
          (iteratedFDeriv ℝ i (remainder Ψ) (r • y)).compContinuousLinearMap (fun _ => e) := by
        simpa [e] using h
      rw [h']
      ext v
      change iteratedFDeriv ℝ i (remainder Ψ) (r • y) (fun j => r • v j) =
        r ^ i • iteratedFDeriv ℝ i (remainder Ψ) (r • y) v
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Hscale, hxy, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hr0]
  have far (x : X) (hx : 1 < ‖x‖) :
      ‖iteratedFDeriv ℝ 4 (fun y => J (‖x‖⁻¹, y)) (‖x‖⁻¹ • x)‖ =
        ‖x‖ ^ 4 * ‖iteratedFDeriv ℝ 4 (remainder Ψ) x‖ := by
    let r := ‖x‖
    let y := r⁻¹ • x
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hy : ‖y‖ = 1 := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      exact inv_mul_cancel₀ hr0.ne'
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hns : 1 / 2 < nsq y := by nlinarith [sq_norm_le_nsq y]
    have hf : 1 < nsq (r • y) := by rw [hxy]; nlinarith [sq_norm_le_nsq x]
    have heq : (fun z => J (r⁻¹, z)) =ᶠ[𝓝 y] (fun z => H (r, z)) := by
      have hcont : Continuous fun z : X => nsq (r • z) :=
        nsq_smooth.continuous.comp (continuous_const_smul r)
      filter_upwards [nsq_smooth.continuous.continuousAt.eventually_const_lt hns,
        hcont.continuousAt.eventually_const_lt hf] with z hz hfz
      have hp : 0 < nsq z := by linarith
      have he : -( (r⁻¹ ^ 2 / nsq z)⁻¹) = -nsq (r • z) := by
        rw [nsq_smul]
        field_simp [hr0.ne', hp.ne']
      change -A z * expNegInvGlue (r⁻¹ ^ 2 / den z) = _
      dsimp only [H]
      rw [den_eq z hz.le, expNegInvGlue, if_neg (not_le_of_gt (by positivity)), he,
        hc (r • z) hfz, zero_sub, neg_mul, mul_neg]
    rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
    exact near x (norm_pos_iff.mp hr0) 4
  have hunit (x : X) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨B, hB, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = 0
    · simp [hx, remainder]
    by_cases h : ‖x‖ ≤ 1
    · have h' := hb₀ ‖x‖ ⟨norm_nonneg _, h⟩ _ (hunit x hx)
      rw [near x hx 0, pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _))
    · have h' : 1 < nsq x := by nlinarith [sq_norm_le_nsq x, norm_nonneg x]
      have hA : 0 ≤ x 0 ^ 4 / nsq x ^ 2 := by positivity
      rw [remainder, hc x h', zero_sub, norm_mul, norm_neg, Real.norm_of_nonneg hA,
        Real.norm_of_nonneg (exp_nonneg _)]
      refine (mul_le_mul (angular_le_one x) (Real.exp_le_one_iff.mpr (by linarith)) (exp_nonneg _)
        zero_le_one).trans ?_
      dsimp [B]
      nlinarith [mul_nonneg (show 0 ≤ B₀ + B₁ + B₂ by positivity) (sq_nonneg ‖x‖)]
  · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ht (h : 1 < ‖x‖) : ‖iteratedFDeriv ℝ 4 (remainder Ψ) x‖ * ‖x‖ ^ 4 ≤ B := by
      have h' := hb₂ (‖x‖⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ h.le⟩ _ (hunit x hx)
      rw [far x h, mul_comm (‖x‖ ^ 4)] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ h.le) 2) hB₂).trans
        (by simp; dsimp [B]; linarith))
    refine ⟨?_, fun h => (le_div_iff₀ (by positivity)).mpr (ht h)⟩
    apply (le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr
    by_cases h : ‖x‖ ≤ 1
    · have h' := hb₁ ‖x‖ ⟨hp.le, h⟩ _ (hunit x hx)
      rw [near x hx 4] at h'
      have h'': (‖iteratedFDeriv ℝ 4 (remainder Ψ) x‖ * ‖x‖ ^ 2) * ‖x‖ ^ 2 ≤ B₁ * ‖x‖ ^ 2 := by
        convert h' using 1
        ring
      exact (le_of_mul_le_mul_right h'' (by positivity : 0 < ‖x‖ ^ 2)).trans (by dsimp [B]; linarith)
    · apply (mul_le_mul_of_nonneg_left (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 by
        nlinarith [pow_nonneg hp.le 2, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
         (sq_nonneg ‖x‖), mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (pow_nonneg hp.le 3)])
        (norm_nonneg _)).trans (ht (lt_of_not_ge h))

open BoxIntegral.unitPartition

private noncomputable def grid (n : ℕ) (k : L) : X := fun i => (k i : ℝ) / n

private noncomputable def anchor (n : ℕ) (x : X) : X := grid n (index n x)

private noncomputable def gridShift (n j : ℕ) (x : X) : X :=
  anchor n x + (j : ℝ) • (x - anchor n x)

private theorem measurable_anchor (n : ℕ) : Measurable (anchor n) := by
  apply (measurable_of_countable (grid n)).comp
  exact measurable_pi_iff.mpr fun i => (measurable_const.mul (measurable_pi_apply i)).ceil.sub_const 1

private theorem measurable_gridShift (n j : ℕ) : Measurable (gridShift n j) :=
  (measurable_anchor n).add ((measurable_id.sub (measurable_anchor n)).const_smul (j : ℝ))

private theorem mem_index_box (n : ℕ) [NeZero n] (x : X) :
    x ∈ box n (index n x) := mem_box_iff_index.mpr rfl

private theorem anchor_near (n : ℕ) [NeZero n] (x : X) :
    ‖x - anchor n x‖ ≤ (n : ℝ)⁻¹ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := mem_box_iff.mp (mem_index_box n x) i
  change |x i - ((index n x i : ℤ) : ℝ) / n| ≤ (n : ℝ)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1.le)]
  calc
    _ ≤ ((index n x i : ℝ) + 1) / n - (index n x i : ℝ) / n :=
      sub_le_sub_right hi.2 _
    _ = _ := by ring

private theorem measure_tiles (n : ℕ) [NeZero n] (s : Set X) (hs : MeasurableSet s) :
    volume s = ∑' k : L, volume (s ∩ (box n k : Set X)) := by
  have hu : (⋃ k : L, s ∩ (box n k : Set X)) = s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨index n x, hx, mem_index_box n x⟩⟩
  conv_lhs => rw [← hu]
  rw [measure_iUnion]
  · exact fun i k hik => ((disjoint (n := n)).mp hik).mono inter_subset_right inter_subset_right
  · intro k
    exact hs.inter (box n k).measurableSet_coe

private def fineIndex (j : ℕ) [NeZero j] : (L × (Fin 3 → Fin j)) ≃ L where
  toFun p i := (p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val
  invFun m :=
    (fun i => m i / (j : ℤ) + m i % (j : ℤ),
      fun i => ⟨(m i % (j : ℤ)).toNat, by
        have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
        have hp := Int.emod_nonneg (m i) hj.ne'
        have ht := Int.emod_lt_of_pos (m i) hj
        omega⟩)
  left_inv p := by
    have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
    have hq (i : Fin 3) : (((p.2 i).val : ℤ) % (j : ℤ)) = (p.2 i).val := by
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (p.2 i).isLt)
    have hd (i : Fin 3) : (((p.2 i).val : ℤ) / (j : ℤ)) = 0 := by
      exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (p.2 i).isLt)
    have er (i : Fin 3) :
        ((p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val) % (j : ℤ) = (p.2 i).val := by
      rw [add_comm, Int.add_mul_emod_self_right, hq]
    have eq (i : Fin 3) :
        ((p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val) / (j : ℤ) = p.1 i - (p.2 i).val := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hj.ne', hd, zero_add]
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
    · change _ / (j : ℤ) + _ % (j : ℤ) = _
      rw [er, eq, sub_add_cancel]
    · change (_ % (j : ℤ)).toNat = _
      rw [er, Int.toNat_natCast]
  right_inv m := by
    funext i
    have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
    change (m i / (j : ℤ) + m i % (j : ℤ) - ↑(m i % (j : ℤ)).toNat) * (j : ℤ) +
      ↑(m i % (j : ℤ)).toNat = m i
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hj.ne'), add_sub_cancel_right,
      mul_comm, Int.mul_ediv_add_emod]

/- Integer dilation about the corner of each grid cell covers each point with constant
multiplicity, compensating for the Jacobian. -/
private theorem gridShift_preserving (n j : ℕ) [NeZero n] [NeZero j] :
    MeasurePreserving (gridShift n j) volume volume := by
  have hj : 0 < (j : ℝ) := by exact_mod_cast j.pos_of_neZero
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
  let c := ENNReal.ofReal (((j : ℝ) ^ 3)⁻¹)
  have hc : c * (Fintype.card (Fin 3 → Fin j) : ENNReal) = 1 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, c]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (j : ℝ)),
      ← ENNReal.ofReal_mul (by positivity)]
    simp [hj.ne']
  have ht (s : Set X) (hs : MeasurableSet s) (p : L × (Fin 3 → Fin j)) :
      volume (gridShift n j ⁻¹' s ∩ (box (j * n) (fineIndex j p) : Set X)) =
        c * volume (s ∩ (box n p.1 : Set X)) := by
    let l : L := fun i => p.1 i - (p.2 i).val
    let a : X := grid n l - (j : ℝ) • grid n l
    let F : X → X := fun x => a + (j : ℝ) • x
    have hcoord (x : X) (i : Fin 3) :
        (n : ℝ) * F x i = (j : ℝ) * (n : ℝ) * x i - ((j : ℝ) - 1) * (l i : ℝ) := by
      dsimp [F, a, grid]
      field_simp [hn.ne']
      ring
    have hm (i : Fin 3) : ((fineIndex j p i : ℤ) : ℝ) = (l i : ℝ) * (j : ℝ) + (p.2 i).val := by
      change ((l i * (j : ℤ) + ((p.2 i).val : ℤ) : ℤ) : ℝ) = _
      push_cast
      rfl
    have hbox (x : X) : x ∈ box (j * n) (fineIndex j p) ↔ F x ∈ box n p.1 := by
      rw [mem_box_iff', mem_box_iff']
      push_cast
      apply forall_congr' fun i => ?_
      rw [hcoord, hm]
      have hp : (p.1 i : ℝ) = (l i : ℝ) + (p.2 i).val := by simp [l]
      rw [hp]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hc' (x : X) (hx : x ∈ box (j * n) (fineIndex j p)) : index n x = l := by
      apply mem_box_iff_index.mp
      intro i
      have hh := mem_box_iff'.mp hx i
      push_cast at hh
      rw [hm] at hh
      have h₀ : (0 : ℝ) ≤ (p.2 i).val := by positivity
      have h₁ : ((p.2 i).val : ℝ) + 1 ≤ j := by exact_mod_cast (p.2 i).isLt
      change (l i : ℝ) / n < x i ∧ x i ≤ ((l i : ℝ) + 1) / n
      constructor
      · apply (div_lt_iff₀ hn).mpr
        apply (mul_lt_mul_iff_left₀ hj).mp
        linarith only [hh.1, h₀]
      · apply (le_div_iff₀ hn).mpr
        apply (mul_le_mul_iff_left₀ hj).mp
        linarith only [hh.2, h₁]
    have hF (x : X) (hx : x ∈ box (j * n) (fineIndex j p)) : gridShift n j x = F x := by
      simp only [gridShift, anchor, hc' x hx, F, a, smul_sub]
      abel
    have hpre : gridShift n j ⁻¹' s ∩ (box (j * n) (fineIndex j p) : Set X) =
        F ⁻¹' (s ∩ (box n p.1 : Set X)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hs, hx⟩ => ⟨hF x hx ▸ hs, (hbox x).mp hx⟩,
        fun ⟨hs, hx⟩ => ⟨(hF x ((hbox x).mpr hx)).symm ▸ hs, (hbox x).mpr hx⟩⟩
    rw [hpre, show F = (a + ·) ∘ ((j : ℝ) • ·) by rfl, preimage_comp,
      Measure.addHaar_preimage_smul volume hj.ne', dimX,
      abs_of_nonneg (by positivity)]
    have hp := measurePreserving_add_left (volume : Measure X) a
    rw [← Measure.map_apply hp.measurable (hs.inter (box n p.1).measurableSet_coe), hp.map_eq]
  refine ⟨measurable_gridShift n j, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_gridShift n j) hs,
    measure_tiles (j * n) _ ((measurable_gridShift n j) hs),
    ← (fineIndex j).tsum_eq]
  simp_rw [ht s hs]
  rw [ENNReal.tsum_prod (f := fun (k : L) (_ : Fin 3 → Fin j) => c * volume (s ∩ (box n k : Set X)))]
  simp_rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑' k : L, (Fintype.card (Fin 3 → Fin j) : ENNReal) *
        (c * volume (s ∩ (box n k : Set X)))) =
      ∑' k : L, volume (s ∩ (box n k : Set X)) := by
        apply tsum_congr
        intro k
        rw [← mul_assoc, mul_comm _ c, hc, one_mul]
    _ = volume s := (measure_tiles n s hs).symm

private theorem grid_integral (g : X → ℝ) (n : ℕ) [NeZero n]
    (hs : Summable fun k : L => ‖g (grid n k)‖) :
    Integrable (fun x => g (anchor n x)) ∧
    (∫ x, g (anchor n x)) = (1 / (n : ℝ) ^ 3) * ∑' k : L, g (grid n k) := by
  let S : L → Set X := fun k => box n k
  let G := fun x => g (anchor n x)
  have hu : (⋃ k, S k) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_, mem_index_box n x⟩
  have hm (k : L) : MeasurableSet (S k) := (box n k).measurableSet_coe
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := fun _ _ h => (disjoint (n := n)).mp h
  have he (k : L) : EqOn G (fun _ => g (grid n k)) (S k) := fun x hx => by
    simp only [G, anchor, mem_box_iff_index.mp hx]
  have hi (k : L) : IntegrableOn G (S k) :=
    (integrableOn_const (C := g (grid n k)) (hs := by simp [S, NeZero.ne n])).congr_fun (he k).symm (hm k)
  have hvol (k : L) : volume.real (S k) = 1 / (n : ℝ) ^ 3 := by
    simp [S, measureReal_def]
  have hg (k : L) : (∫ x in S k, ‖G x‖) = (1 / (n : ℝ) ^ 3) * ‖g (grid n k)‖ := by
    rw [setIntegral_congr_fun (hm k) (fun x hx => congrArg norm (he k hx)),
      setIntegral_const, hvol, smul_eq_mul]
  have hI : IntegrableOn G (⋃ k, S k) := integrableOn_iUnion_of_summable_integral_norm hi
    (by simpa only [hg] using hs.mul_left (1 / (n : ℝ) ^ 3))
  refine ⟨by simpa [hu] using hI, ?_⟩
  have H := integral_iUnion hm hd hI
  rw [hu, setIntegral_univ] at H
  rw [H, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [setIntegral_congr_fun (hm k) (he k), setIntegral_const, hvol, smul_eq_mul]

private noncomputable def fourthDiff (g : X → ℝ) (a u : X) : ℝ :=
  g (a + (4 : ℝ) • u) - 4 * g (a + (3 : ℝ) • u) +
    6 * g (a + (2 : ℝ) • u) - 4 * g (a + u) + g a

private theorem combination_norm (a b c d e C : ℝ)
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C) (he : ‖e‖ ≤ C) :
    ‖a - 4 * b + 6 * c - 4 * d + e‖ ≤ 16 * C := by
  simp only [Real.norm_eq_abs, abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, he.1, he.2]

private theorem fourthDiff_bound (g : X → ℝ) (a u : X)
    (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set X)) (C : ℝ) (hC : 0 ≤ C)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 4, a + t • u ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 4, ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ C) :
    ‖fourthDiff g a u‖ ≤ 4096 * C * ‖u‖ ^ 4 := by
  let S := Icc (0 : ℝ) 4
  let v : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let F (t : ℝ) := g (a + t • u)
  have ho : IsOpen ({0}ᶜ : Set X) := isOpen_compl_singleton
  have h₁ : ∀ t ∈ S, ContDiffAt ℝ ∞ F t := by
    intro t ht
    have H := (hg _ (hseg t ht)).contDiffAt (ho.mem_nhds (hseg t ht))
    exact H.comp t (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have h₄ : ContDiffOn ℝ 4 F S :=
    fun t ht => ((h₁ t ht).of_le (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)).contDiffWithinAt
  have hb' (t : ℝ) (ht : t ∈ S) : ‖iteratedDerivWithin 4 F S t‖ ≤ C * ‖u‖ ^ 4 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 4))
      ((h₁ t ht).of_le (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)) ht,
      iteratedDeriv_eq_iteratedFDeriv]
    have h := iterated_affine_on g ho hg a v 4 t (hseg t ht)
    change iteratedFDeriv ℝ 4 F t = _ at h
    rw [h]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [v, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    exact ((iteratedFDeriv ℝ 4 g (a + t • u)).le_opNorm _).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hb t ht) (by positivity))
  let P := taylorWithinEval F 3 S 0
  have hh (t : ℝ) (ht : t ∈ S) : ‖F t - P t‖ ≤ 256 * (C * ‖u‖ ^ 4) := by
    have ht' := taylor_mean_remainder_bound (n := 3) (by norm_num : (0 : ℝ) ≤ 4)
      h₄ ht hb'
    change ‖F t - P t‖ ≤ _ at ht' ⊢
    refine ht'.trans ?_
    have hpow := pow_le_pow_left₀ ht.1 ht.2 4
    norm_num at hpow ⊢
    linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ C * ‖u‖ ^ 4 by positivity),
      show 0 ≤ C * ‖u‖ ^ 4 by positivity]
  have heq : P 4 - 4 * P 3 + 6 * P 2 - 4 * P 1 + P 0 = 0 := by
    dsimp only [P]
    simp only [taylorWithinEval_succ F 2 S 0, taylorWithinEval_succ F 1 S 0,
      taylorWithinEval_succ F 0 S 0, taylor_within_zero_eval, smul_eq_mul, sub_zero]
    ring
  have hin (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 4) : t ∈ S := ⟨h₀, h₁⟩
  have H := combination_norm _ _ _ _ _ _ (hh 4 (hin _ (by norm_num) (by norm_num)))
    (hh 3 (hin _ (by norm_num) (by norm_num))) (hh 2 (hin _ (by norm_num) (by norm_num)))
    (hh 1 (hin _ (by norm_num) (by norm_num))) (hh 0 (hin _ (by norm_num) (by norm_num)))
  have he : fourthDiff g a u =
      (F 4 - P 4) - 4 * (F 3 - P 3) + 6 * (F 2 - P 2) - 4 * (F 1 - P 1) + (F 0 - P 0) := by
    have h' : fourthDiff g a u = F 4 - 4 * F 3 + 6 * F 2 - 4 * F 1 + F 0 := by
      simp [fourthDiff, F]
    rw [h']
    linarith only [heq]
  rw [he]
  convert H using 1
  ring

private theorem grid_path_near (n : ℕ) [NeZero n] (x : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
    ‖anchor n x + t • (x - anchor n x) - x‖ ≤ 5 * (n : ℝ)⁻¹ := by
  have he : anchor n x + t • (x - anchor n x) - x = (t - 1) • (x - anchor n x) := by
    rw [sub_smul, one_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (anchor_near n x) (norm_nonneg _) (by norm_num)

private theorem fourthDiff_raw_bound (g : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ B * ‖x‖ ^ 2)
    (hs : ContDiffOn ℝ ∞ g ({0}ᶜ : Set X))
    (hd : ∀ x ≠ 0, ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 2 ∧
      (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 4))
    (n : ℕ) [NeZero n] (x : X) :
    let h := (n : ℝ)⁻¹
    let d := fourthDiff g (anchor n x) (x - anchor n x)
    (‖x‖ ≤ 10 * h → ‖d‖ ≤ 3600 * B * h ^ 2) ∧
      (10 * h < ‖x‖ → ‖d‖ ≤ 16384 * B / ‖x‖ ^ 2 * h ^ 4) ∧
      (10 * h < ‖x‖ → 2 < ‖x‖ → ‖d‖ ≤ 65536 * B / ‖x‖ ^ 4 * h ^ 4) := by
  dsimp only
  let h := (n : ℝ)⁻¹
  let r := ‖x‖
  let a := anchor n x
  let u := x - a
  have hstep : ∀ t ∈ Icc (0 : ℝ) 4, ‖a + t • u - x‖ ≤ 5 * h := grid_path_near n x
  have hu : ‖u‖ ≤ h := anchor_near n x
  have hu4 : ‖u‖ ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
  refine ⟨fun hnear => ?_, fun hfar => ?_, fun hfar hlarge => ?_⟩
  · have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : ‖g (a + t • u)‖ ≤ B * (15 * h) ^ 2 := by
      have hh := norm_le_insert' (a + t • u) x
      exact (hg _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hstep t ht]) 2) hB)
    have bi (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 4) := hb t ⟨h₀, h₁⟩
    have H := combination_norm _ _ _ _ _ _ (bi 4 (by norm_num) (by norm_num))
      (bi 3 (by norm_num) (by norm_num)) (bi 2 (by norm_num) (by norm_num))
      (bi 1 (by norm_num) (by norm_num)) (bi 0 (by norm_num) (by norm_num))
    convert H using 1
    · simp [fourthDiff, a, u]
    · ring
  · have hpos : 0 < r / 2 := by
      have hi : 0 ≤ h := by dsimp [h]; positivity
      change 10 * h < r at hfar
      linarith
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : r / 2 ≤ ‖a + t • u‖ := by
      have hh := norm_le_insert' x (a + t • u)
      rw [norm_sub_rev] at hh
      linarith [hstep t ht]
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : a + t • u ≠ 0 :=
      norm_pos_iff.mp (hpos.trans_le (hl t ht))
    have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
        ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ B / (r / 2) ^ 2 :=
      (hd _ (hz t ht)).1.trans (div_le_div_of_nonneg_left hB (by positivity)
        (pow_le_pow_left₀ hpos.le (hl t ht) 2))
    refine (fourthDiff_bound g a u hs _ (by positivity) hz hH).trans ?_
    refine (mul_le_mul_of_nonneg_left hu4 (by positivity : 0 ≤ 4096 * (B / (r / 2) ^ 2))).trans_eq ?_
    ring
  · have hpos : 0 < r / 2 := by
      have hi : 0 ≤ h := by dsimp [h]; positivity
      change 10 * h < r at hfar
      linarith
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : r / 2 ≤ ‖a + t • u‖ := by
      have hh := norm_le_insert' x (a + t • u)
      rw [norm_sub_rev] at hh
      linarith [hstep t ht]
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : a + t • u ≠ 0 :=
      norm_pos_iff.mp (hpos.trans_le (hl t ht))
    have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
        ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ B / (r / 2) ^ 4 :=
      ((hd _ (hz t ht)).2 (by linarith [hl t ht])).trans (div_le_div_of_nonneg_left hB
        (by positivity) (pow_le_pow_left₀ hpos.le (hl t ht) 4))
    refine (fourthDiff_bound g a u hs _ (by positivity) hz hH).trans ?_
    refine (mul_le_mul_of_nonneg_left hu4 (by positivity : 0 ≤ 4096 * (B / (r / 2) ^ 4))).trans_eq ?_
    ring

private noncomputable def scaledDiff (g : X → ℝ) (n : ℕ) (x : X) :=
  (n : ℝ) ^ 3 * fourthDiff g (anchor n x) (x - anchor n x)

private theorem scaledDiff_expansion (g : X → ℝ) (n : ℕ) (x : X) :
    scaledDiff g n x = (n : ℝ) ^ 3 *
      (g (gridShift n 4 x) - 4 * g (gridShift n 3 x) + 6 * g (gridShift n 2 x) -
        4 * g (gridShift n 1 x) + g (anchor n x)) := by
  simp [scaledDiff, fourthDiff, gridShift]

private theorem integrable_envelope :
    Integrable (fun x : X => (Metric.closedBall (0 : X) 10).indicator (fun z => 1 / ‖z‖ ^ 2) x +
      1 / (1 + ‖x‖) ^ 4) := by
  apply Integrable.add
  · rw [integrable_indicator_iff measurableSet_closedBall]
    refine IntegrableOn.mono_set (t := Metric.ball (0 : X) 11) ?_ (Metric.closedBall_subset_ball (by norm_num))
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [dimX]; norm_num) (by rw [dimX]; norm_num) ?_ ?_
    · exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x‖ ^ 2), one_mul, Real.rpow_neg (norm_nonneg _),
          Real.rpow_ofNat, one_div]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  · have h := integrable_one_add_norm (μ := (volume : Measure X)) (r := 4) (by rw [dimX]; norm_num)
    have he : (fun x : X => (1 + ‖x‖) ^ (-(4 : ℝ))) = fun x => 1 / (1 + ‖x‖) ^ 4 := by
      funext x
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, one_div]
    rwa [he] at h

/- Integrating fourth differences cancels the dilated grid terms and leaves the quadrature error. -/
private theorem quadrature_limit (g : X → ℝ) (hm : Measurable g) (hi : Integrable g)
    (hl : ∀ n : ℕ, 1 ≤ n → Summable fun k : L => ‖g (grid n k)‖)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ x, ‖g x‖ ≤ B * ‖x‖ ^ 2)
    (hs : ContDiffOn ℝ ∞ g ({0}ᶜ : Set X))
    (hd : ∀ x ≠ 0, ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 2 ∧
      (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 4)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ((∫ x, g x) - 1 / (n : ℝ) ^ 3 * ∑' k : L, g (grid n k)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hae : ∀ᵐ x : X, x ≠ 0 := by
    exact volume.ae_ne 0
  have hscaled (n : ℕ) (hn : 1 ≤ n) (x : X) :
      let h := (n : ℝ)⁻¹
      (‖x‖ ≤ 10 * h → ‖scaledDiff g n x‖ ≤ 3600 * B / h) ∧
      (10 * h < ‖x‖ → ‖scaledDiff g n x‖ ≤ 16384 * B / ‖x‖ ^ 2 * h) ∧
      (10 * h < ‖x‖ → 2 < ‖x‖ → ‖scaledDiff g n x‖ ≤ 65536 * B / ‖x‖ ^ 4 * h) := by
    let : NeZero n := ⟨by omega⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
    obtain ⟨H₁, H₂, H₃⟩ := fourthDiff_raw_bound g B hB hg hs hd n x
    simp only [scaledDiff, norm_mul, norm_pow, Real.norm_eq_abs (n : ℝ), Nat.abs_cast]
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh hl => ?_⟩
    · refine (mul_le_mul_of_nonneg_left (H₁ hh) (by positivity)).trans_eq ?_
      field_simp [hn0.ne']
    · refine (mul_le_mul_of_nonneg_left (H₂ hh) (by positivity)).trans_eq ?_
      rw [show (n : ℝ) ^ 3 * (16384 * B / ‖x‖ ^ 2 * ((n : ℝ)⁻¹) ^ 4) =
        16384 * B / ‖x‖ ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ)⁻¹) ^ 4) by ring]
      congr 1
      field_simp [hn0.ne']
    · refine (mul_le_mul_of_nonneg_left (H₃ hh hl) (by positivity)).trans_eq ?_
      rw [show (n : ℝ) ^ 3 * (65536 * B / ‖x‖ ^ 4 * ((n : ℝ)⁻¹) ^ 4) =
        65536 * B / ‖x‖ ^ 4 * ((n : ℝ) ^ 3 * ((n : ℝ)⁻¹) ^ 4) by ring]
      congr 1
      field_simp [hn0.ne']
  let E := fun x : X => (Metric.closedBall (0 : X) 10).indicator (fun z => 1 / ‖z‖ ^ 2) x +
    1 / (1 + ‖x‖) ^ 4
  have hE (x : X) : 0 ≤ E x := add_nonneg
    (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
  have H : Tendsto (fun n : ℕ => ∫ x, scaledDiff g n x) atTop (𝓝 (∫ _ : X, 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (1048576 * B) * E x) ?_
      (integrable_envelope.const_mul _) ?_ ?_
    · intro n
      rw [show scaledDiff g n = _ from funext (scaledDiff_expansion g n)]
      have h (j : ℕ) := hm.comp (measurable_gridShift n j)
      have h₀ := hm.comp (measurable_anchor n)
      exact (measurable_const.mul
        ((((h 4).sub (measurable_const.mul (h 3))).add (measurable_const.mul (h 2))).sub
          (measurable_const.mul (h 1)) |>.add h₀)).aestronglyMeasurable
    · intro n
      filter_upwards [hae] with x hx
      by_cases hn : 1 ≤ n
      swap
      · have : n = 0 := by omega
        subst n
        simp only [scaledDiff, Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (hE x)
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      let h := (n : ℝ)⁻¹
      have hh : 0 < h := by dsimp [h]; positivity
      have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hn'
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨H₁, H₂, H₃⟩ := hscaled n hn x
      by_cases hb : ‖x‖ ≤ 10
      · have hin : x ∈ Metric.closedBall (0 : X) 10 := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hgoal : (1048576 * B) / ‖x‖ ^ 2 ≤ (1048576 * B) * E x := by
          simp only [E, indicator_of_mem hin, mul_add, mul_one_div]
          exact le_add_of_nonneg_right (by positivity)
        refine le_trans ?_ hgoal
        by_cases Hnear : ‖x‖ ≤ 10 * h
        · refine (H₁ Hnear).trans ?_
          have hsq : ‖x‖ ^ 2 ≤ (10 * h) ^ 2 := pow_le_pow_left₀ hx'.le Hnear 2
          apply (le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr
          refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3600 * B / h)).trans ?_
          calc
            _ = 360000 * B * h := by field_simp [hh.ne']; ring
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh1 hB]
        · refine (H₂ (lt_of_not_ge Hnear)).trans ?_
          calc
            _ ≤ 16384 * B / ‖x‖ ^ 2 := mul_le_of_le_one_right (by positivity) hh1
            _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
      · have hl : 10 < ‖x‖ := lt_of_not_ge hb
        have hfar : 10 * h < ‖x‖ := by linarith
        have hout : x ∉ Metric.closedBall (0 : X) 10 := by simpa [Metric.mem_closedBall, dist_zero_right]
        simp only [E, indicator_of_notMem hout, zero_add, mul_one_div]
        refine (H₃ hfar (by linarith)).trans ?_
        refine (mul_le_of_le_one_right (by positivity) hh1).trans ?_
        have hp : (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        calc
          _ ≤ (65536 * B) / (1 + ‖x‖) ^ 4 * 2 ^ 4 := by
            have hh := div_le_div_of_nonneg_left (show 0 ≤ 65536 * B by positivity)
              (show 0 < (1 + ‖x‖) ^ 4 by positivity) hp
            calc
              _ = (65536 * B) / (2 * ‖x‖) ^ 4 * 2 ^ 4 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring
    · filter_upwards [hae] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply squeeze_zero_norm' (a := fun n : ℕ => (16384 * B / ‖x‖ ^ 2) * (n : ℝ)⁻¹)
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          hinv.eventually_lt_const (show 0 < ‖x‖ / 10 by positivity)] with n hn ht
        exact (hscaled n hn x).2.1 (by linarith)
      · simpa only [mul_zero] using hinv.const_mul (16384 * B / ‖x‖ ^ 2)
  have Hneg := H.neg
  simp only [integral_zero, neg_zero] at Hneg
  refine Hneg.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let : NeZero n := ⟨by omega⟩
  obtain ⟨h₀, h₀'⟩ := grid_integral g n (hl n hn)
  have h (j : ℕ) [NeZero j] : Integrable (fun x => g (gridShift n j x)) ∧
      (∫ x, g (gridShift n j x)) = ∫ x, g x := by
    have hp := gridShift_preserving n j
    refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
    calc
      _ = ∫ x, g x ∂Measure.map (gridShift n j) volume :=
        (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]
  obtain ⟨h₁, e₁⟩ := h 1
  obtain ⟨h₂, e₂⟩ := h 2
  obtain ⟨h₃, e₃⟩ := h 3
  obtain ⟨h₄, e₄⟩ := h 4
  simp_rw [scaledDiff_expansion]
  have h43 := h₄.sub (h₃.const_mul 4)
  have h432 := h43.add (h₂.const_mul 6)
  have h4321 := h432.sub (h₁.const_mul 4)
  have e43210 := integral_add h4321 h₀
  have e4321 := integral_sub h432 (h₁.const_mul 4)
  have e432 := integral_add h43 (h₂.const_mul 6)
  simp only [Pi.add_apply, Pi.sub_apply] at e43210 e4321 e432
  rw [integral_const_mul, e43210, e4321, e432, integral_sub h₄ (h₃.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, e₁, e₂, e₃, e₄, h₀']
  ring

private theorem cutoff_comparison (Ψ : X → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (err Ψ n - err (fun x => exp (-nsq x)) n))
      atTop (𝓝 0) := by
  let G : X → ℝ := fun x => exp (-nsq x)
  have hg (x : X) : ‖f G x‖ ≤ G x := by
    have H := gaussian_scaled_bound 1 x
    simp only [one_smul, one_pow, mul_one] at H
    exact (Real.norm_of_nonneg H.1).trans_le H.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hs.continuous.continuousOn
  have hnon : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self (by norm_num)))
  have hb (x : X) : ‖f Ψ x‖ ≤ (C * exp 1) * G x := by
    by_cases hx : x = 0
    · simp [hx, f, G, nsq]; positivity
    by_cases H : 1 < nsq x
    · simp [f, hx, hc _ H, G]; positivity
    have hn : ‖x‖ ≤ 1 := by nlinarith [sq_norm_le_nsq x, norm_nonneg x]
    have hrx : x ∈ Metric.closedBall (0 : X) 1 := by simpa [Metric.mem_closedBall, dist_zero_right]
    rw [f, if_neg hx, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x 0 ^ 4 / nsq x ^ 2)]
    calc
      _ ≤ C := (mul_le_mul_of_nonneg_right (angular_le_one x) (norm_nonneg _)).trans (by simpa using hC x hrx)
      _ ≤ _ := by
        dsimp [G]
        rw [mul_assoc, ← exp_add]
        exact le_mul_of_one_le_right hnon (Real.one_le_exp_iff.mpr (by linarith))
  have hm (P : X → ℝ) (hP : Measurable P) : Measurable (f P) := by
    have he : f P = fun x => x 0 ^ 4 / nsq x ^ 2 * P x := by
      funext x
      by_cases hx : x = 0
      · subst x
        simp [f]
      · simp [f, hx]
    rw [he]
    unfold nsq
    fun_prop
  have hG : Measurable G := (continuous_exp.comp nsq_smooth.continuous.neg).measurable
  have hgi : Integrable G := by simpa [G] using gaussian_weight_integrable (by norm_num : (0 : ℝ) < 1)
  have hGi : Integrable (f G) := hgi.mono' (hm _ hG).aestronglyMeasurable (ae_of_all _ hg)
  have hΨi : Integrable (f Ψ) := (hgi.const_mul (C * exp 1)).mono'
    (hm _ hs.continuous.measurable).aestronglyMeasurable (ae_of_all _ hb)
  have hsum (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : L => G (grid n k)) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (gaussian_weight_summable (show 0 < ((n : ℝ)⁻¹) ^ 2 by positivity)).congr
    intro k
    have h : grid n k = (n : ℝ)⁻¹ • intPoint k := by
      funext i
      simp [grid, intPoint, div_eq_mul_inv, mul_comm]
    rw [h]
    dsimp only [G]
    rw [nsq_smul]
    congr 1
    ring
  have hΨs (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : L => ‖f Ψ (grid n k)‖) :=
    ((hsum n hn).mul_left (C * exp 1)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hb _)
  have hGs (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : L => ‖f G (grid n k)‖) :=
    (hsum n hn).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hg _)
  have hR : remainder Ψ = fun x => f Ψ x - f G x := funext (remainder_eq Ψ)
  have hi : Integrable (remainder Ψ) := by
    rw [hR]
    exact hΨi.sub hGi
  have hls (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : L => ‖remainder Ψ (grid n k)‖) :=
    ((hΨs n hn).add (hGs n hn)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by
      rw [remainder_eq]; exact norm_sub_le _ _)
  obtain ⟨B, hB, hpt, hder⟩ := remainder_bounds Ψ hs hr h0 hc
  refine (quadrature_limit _ (remainder_measurable Ψ hs) hi hls B hB hpt
    (fun x hx => (remainder_smoothAt Ψ hs hx).contDiffWithinAt) hder).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have he : (∑' k : L, remainder Ψ (grid n k)) =
      (∑' k : L, f Ψ (grid n k)) - ∑' k : L, f G (grid n k) := by
    have Ha := (hΨs n hn).of_norm
    have Hb := (hGs n hn).of_norm
    simpa only [remainder_eq, G] using (Ha.hasSum.sub Hb.hasSum).tsum_eq
  change (n : ℝ) ^ 3 * ((∫ x, remainder Ψ x) - 1 / (n : ℝ) ^ 3 *
      (∑' k : L, remainder Ψ (grid n k))) = (n : ℝ) ^ 3 *
    (((∫ x, f Ψ x) - 1 / (n : ℝ) ^ 3 * ∑' k : L, f Ψ (grid n k)) -
      ((∫ x, f G x) - 1 / (n : ℝ) ^ 3 * ∑' k : L, f G (grid n k)))
  rw [he, hR, integral_sub hΨi hGi]
  ring

private theorem theta_nonneg (p : ℕ) (s : ℝ) : 0 ≤ theta p s := by
  apply tsum_nonneg
  intro k
  rw [pow_mul]
  positivity

private theorem theta_decay (p : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    theta p s - (0 : ℝ) ^ (2 * p) ≤ exp (-s / 2) * theta p (1 / 2) := by
  classical
  let f (z : ℤ) := (z : ℝ) ^ (2 * p) * exp (-s * (z : ℝ) ^ 2)
  have hf : Summable f := int_gaussian_summable _ (by linarith)
  change (∑' z, f z) - _ ≤ _
  rw [hf.tsum_eq_add_tsum_ite 0]
  have h0 : f 0 = (0 : ℝ) ^ (2 * p) := by simp [f]
  rw [h0, add_sub_cancel_left]
  unfold theta
  rw [← tsum_mul_left]
  have hnon (z : ℤ) : 0 ≤ (z : ℝ) ^ (2 * p) := by rw [pow_mul]; positivity
  have hfs : Summable (fun z => if z = 0 then 0 else f z) :=
    hf.of_nonneg_of_le (fun z => by split_ifs; simp; exact mul_nonneg (hnon z) (exp_nonneg _))
      (fun z => by split_ifs; exact mul_nonneg (hnon z) (exp_nonneg _); rfl)
  apply hfs.tsum_le_tsum _ ((int_gaussian_summable _ (by norm_num)).mul_left _)
  intro z
  by_cases hz : z = 0
  · rw [if_pos hz]
    exact mul_nonneg (exp_nonneg _) (mul_nonneg (hnon z) (exp_nonneg _))
  rw [if_neg hz]
  have hz' : 1 ≤ (z : ℝ) ^ 2 := by
    have H : (1 : ℤ) ≤ z ^ 2 := by
      have hn := pow_ne_zero 2 hz
      have hp := sq_nonneg z
      omega
    exact_mod_cast H
  have hq := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz')
  have hz0 := mul_nonneg (sub_nonneg.mpr hz') (by linarith : 0 ≤ s)
  unfold f
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hnon z)
  nlinarith

set_option maxHeartbeats 1500000 in
/- The theta transformation cancels the constant term and leaves exponentially decaying terms at
small times. -/
private theorem small_time_bound :
    ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ‖t * defect t‖ ≤ B := by
  let A := theta 0 (1 / 2)
  let W := 1 + A
  let U := theta 2 (1 / 2)
  let H := (3 / 4 : ℝ) * A * (W ^ 2 + W + 1) + U * W ^ 2
  have hA : 0 ≤ A := theta_nonneg _ _
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hU : 0 ≤ U := theta_nonneg _ _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨(sqrt π) ^ 3 * H * π ^ 4 * 46080, fun t ht => ?_⟩
  have hpos := ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2]
  let d := dualTime t
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hd : 1 ≤ d := by
    dsimp [d, dualTime]
    apply (le_div_iff₀ hpos).mpr
    linarith
  let E := exp (-d / 2)
  have hE : 0 ≤ E := exp_nonneg _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let S := theta 0 d
  have hS0 : 1 ≤ S := theta_zero_ge_one (by linarith)
  have hS : S - 1 ≤ E * A := by simpa [S, E, A] using theta_decay 0 hd
  have hSW : S ≤ W := by
    have hh := mul_le_mul_of_nonneg_right hE1 hA
    dsimp [W]
    linarith
  have hSq : S ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hSW 2
  have hQ : theta 2 d ≤ E * U := by simpa [E, U] using theta_decay 2 hd
  have hcube : S ^ 3 - 1 ≤ E * A * (W ^ 2 + W + 1) := by
    rw [show S ^ 3 - 1 = (S - 1) * (S ^ 2 + S + 1) by ring]
    exact mul_le_mul hS (by linarith) (by linarith [sq_nonneg S]) (mul_nonneg hE hA)
  have hquart : d ^ 2 * theta 2 d * S ^ 2 ≤ d ^ 2 * (E * U) * W ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)) hSq (sq_nonneg _)
      (by positivity)
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hbracket : (3 / 4 * S - 3 * d * theta 1 d + d ^ 2 * theta 2 d) * (S * S) - 3 / 4 ≤
      H * E * d ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hd2
      (show 0 ≤ (3 / 4 : ℝ) * (E * A * (W ^ 2 + W + 1)) by positivity)
    have h₂ : 0 ≤ 3 * d * theta 1 d * S ^ 2 := by
      exact mul_nonneg (mul_nonneg (by linarith) (theta_nonneg _ _)) (sq_nonneg _)
    dsimp only [H]
    linarith only [hcube, hquart, h₁, h₂]
  have hdef : -(t * defect t) = (pref t ^ 3 / t) *
      ((3 / 4 * S - 3 * d * theta 1 d + d ^ 2 * theta 2 d) * (S * S) - 3 / 4) := by
    unfold defect
    rw [continuum_pref hpos, lattice_factor hpos, theta_transform_fourth hpos, theta_transform hpos]
    change -(t * (3 / 4 * pref t ^ 3 / t ^ 2 -
      pref t / t ^ 2 * (3 / 4 * S - 3 * d * theta 1 d + d ^ 2 * theta 2 d) *
      ((pref t * S) * (pref t * S)))) = _
    field_simp [hpos.ne']
    ring
  have hp : 0 ≤ pref t := by unfold pref; positivity
  have hp' : pref t ≤ sqrt π / t := by
    unfold pref
    rw [div_eq_mul_inv]
    calc
      _ ≤ sqrt π * t ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by norm_num)) (sqrt_nonneg _)
      _ = _ := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hexp : E ≤ 46080 * t ^ 6 := by
    have h₁ : E ≤ exp (-(1 / (2 * t))) := by
      apply Real.exp_le_exp.mpr
      dsimp [d, dualTime]
      have h := div_le_div_of_nonneg_right hpi hpos.le
      rw [show -(1 / (2 * t)) = -(1 / t) / 2 by ring]
      linarith
    have h₂ := Real.pow_div_factorial_le_exp (1 / (2 * t)) (by positivity) 6
    have h₃ := (inv_le_inv₀ (exp_pos _)
      (by positivity : 0 < (1 / (2 * t)) ^ (6 : ℕ) / (Nat.factorial 6 : ℝ))).mpr h₂
    have he : (((1 / (2 * t)) ^ (6 : ℕ) / (Nat.factorial 6 : ℝ)))⁻¹ = 46080 * t ^ 6 := by
      norm_num [div_pow, mul_pow, Nat.factorial]
      field_simp [hpos.ne']
      norm_num
    rw [← Real.exp_neg, he] at h₃
    exact h₁.trans h₃
  have hT := pow_le_pow_left₀ hp hp' 3
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (small_time_sign hpos ht.2)), hdef]
  calc
    _ ≤ (pref t ^ 3 / t) * (H * E * d ^ 2) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ ≤ ((sqrt π / t) ^ 3 / t) * (H * (46080 * t ^ 6) * d ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_right hT hpos.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hH) (sq_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by
      dsimp [d, dualTime]
      field_simp [hpos.ne']

private theorem defect_weight_integrable : IntegrableOn (fun t => t * defect t) (Ioi 0) := by
  obtain ⟨B, hB⟩ := small_time_bound
  have hf : Measurable (fun t => t * defect t) := by unfold defect continuum lattice moment; fun_prop
  have hnear : IntegrableOn (fun t => t * defect t) (Ioc 0 (1 / 2)) := by
    have hc : IntegrableOn (fun _ : ℝ => B) (Ioc 0 (1 / 2)) :=
      integrableOn_const (hs := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
    refine hc.mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono hB
  have hfar := (continuum_weight_integrable (by norm_num : (0 : ℝ) < 1 / 2)).sub
    (lattice_weight_integrable (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2), integrableOn_union]
  exact ⟨hnear, by simpa only [defect, mul_sub, ← Pi.sub_def] using hfar⟩

private theorem gaussian_limit (Ψ : (Fin 3 → ℝ) → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    ∃ C : ℝ, C < -(2 / 25) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * err Ψ n) atTop (𝓝 C) := by
  let C := ∫ t in Ioi (0 : ℝ), t * defect t
  refine ⟨C, defect_negative defect_weight_integrable, ?_⟩
  have hm : Measurable defect := by unfold defect continuum lattice moment nsq intPoint; fun_prop
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * err (fun x => exp (-nsq x)) n) atTop (𝓝 C) := by
    refine (cutoff_weight_convergence defect hm defect_weight_integrable).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (gaussian_error_identity hn).symm
  have H := (cutoff_comparison Ψ hs hr h0 hc).add hg
  simpa only [zero_add, ← mul_add, sub_add_cancel] using H

end OMA.Mo204500

theorem OMA.solution : type_of% @OMA.S_mo_204500.main := by
  intro Ψ hs hr h0 hc
  obtain ⟨C, hC, hlim⟩ := OMA.Mo204500.gaussian_limit Ψ hs hr h0 hc
  exact OMA.Mo204500.conclusions_of_limit _ C (by linarith) hlim
