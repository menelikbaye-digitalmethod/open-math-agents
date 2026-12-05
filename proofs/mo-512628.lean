import OMAStatements.S_mo_512628

-- Problem: Existence of an unbounded linear functional T such that T ∘ f is continuous for every strongly holomorphic f
-- Credit: @SeriousRising

namespace OMA.MO512628Proof

open Filter Topology

noncomputable def zSeq (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹

lemma zSeq_injective : Function.Injective zSeq := by
  intro i j h
  have h1 : (i : ℂ) + 1 = (j : ℂ) + 1 := inv_injective h
  have h2 : (i : ℂ) = (j : ℂ) := add_right_cancel h1
  exact Nat.cast_injective h2

lemma zSeq_norm_le_one (n : ℕ) : ‖zSeq n‖ ≤ 1 := by
  rw [zSeq, norm_inv]
  have h1 : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
    have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  exact inv_le_one_of_one_le₀ h1

lemma tendsto_zSeq : Tendsto zSeq atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at h0
  refine h0.congr fun n => ?_
  simp [zSeq]

noncomputable def poly (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, (z - zSeq j)

noncomputable def polyDeriv (k : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range k, ∏ j ∈ (Finset.range k).erase i, (z - zSeq j)

lemma poly_eq_zero_of_lt {k m : ℕ} (hmk : m < k) : poly k (zSeq m) = 0 := by
  unfold poly
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (sub_self _)

lemma poly_ne_zero_self (m : ℕ) : poly m (zSeq m) ≠ 0 := by
  unfold poly
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  exact sub_ne_zero.mpr fun h => (Nat.ne_of_gt hj) (zSeq_injective h)

lemma norm_poly_le {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 2) :
    ‖poly k z‖ ≤ (3 : ℝ) ^ k := by
  have hz' : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold poly
  calc ‖∏ j ∈ Finset.range k, (z - zSeq j)‖
      = ∏ j ∈ Finset.range k, ‖z - zSeq j‖ := norm_prod _ _
    _ ≤ ∏ _j ∈ Finset.range k, (3 : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
        have hzj := zSeq_norm_le_one j
        calc ‖z - zSeq j‖ ≤ ‖z‖ + ‖zSeq j‖ := norm_sub_le _ _
          _ ≤ 3 := by linarith
    _ = (3 : ℝ) ^ k := by simp

lemma norm_polyDeriv_le {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 2) :
    ‖polyDeriv k z‖ ≤ (6 : ℝ) ^ k := by
  have hz' : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold polyDeriv
  have hterm : ∀ i ∈ Finset.range k,
      ‖∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖ ≤ (3 : ℝ) ^ k := by
    intro i _
    calc ‖∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖
        = ∏ j ∈ (Finset.range k).erase i, ‖z - zSeq j‖ := norm_prod _ _
      _ ≤ ∏ _j ∈ (Finset.range k).erase i, (3 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          have hzj := zSeq_norm_le_one j
          calc ‖z - zSeq j‖ ≤ ‖z‖ + ‖zSeq j‖ := norm_sub_le _ _
            _ ≤ 3 := by linarith
      _ = (3 : ℝ) ^ ((Finset.range k).erase i).card := by simp
      _ ≤ (3 : ℝ) ^ k := by
          have hc : ((Finset.range k).erase i).card ≤ k := by
            simpa using (Finset.card_erase_le (s := Finset.range k) (a := i))
          exact pow_le_pow_right₀ (by norm_num) hc
  have hsum : ‖∑ i ∈ Finset.range k, ∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖ ≤
      (k : ℝ) * (3 : ℝ) ^ k := by
    calc ‖∑ i ∈ Finset.range k, ∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖
        ≤ ∑ i ∈ Finset.range k, ‖∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range k, (3 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = (k : ℝ) * (3 : ℝ) ^ k := by simp
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc ‖∑ i ∈ Finset.range k, ∏ j ∈ (Finset.range k).erase i, (z - zSeq j)‖
      ≤ (k : ℝ) * (3 : ℝ) ^ k := hsum
    _ ≤ (2 : ℝ) ^ k * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_right hk2 (by positivity)
    _ = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num

lemma hasDerivAt_poly (k : ℕ) (z : ℂ) : HasDerivAt (poly k) (polyDeriv k z) z := by
  have h := HasDerivAt.finsetProd (u := Finset.range k)
    (f := fun j w => w - zSeq j) (f' := fun _ => (1 : ℂ)) (x := z)
    (fun j _ => (hasDerivAt_id z).sub_const (zSeq j))
  have hfun : (∏ i ∈ Finset.range k, fun w => w - zSeq i) = poly k := by
    ext w
    simp [poly, Finset.prod_apply]
  rw [hfun] at h
  simpa [polyDeriv] using h

lemma exists_small_large {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖)
    (M ε : ℝ) (hε : 0 < ε) : ∃ v : B, ‖v‖ ≤ ε ∧ M ≤ ‖T v‖ := by
  let C : ℝ := (max M 0 + 1) / ε
  have hnot : ¬ ∀ x : B, ‖T x‖ ≤ C * ‖x‖ := fun h => hT ⟨C, h⟩
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let r : ℝ := ε / ‖x‖
  have hr : 0 < r := div_pos hε hxn
  refine ⟨(r : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    dsimp [r]
    rw [div_mul_cancel₀ _ hxn.ne']
  · rw [LinearMap.map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h1 : r * (C * ‖x‖) < r * ‖T x‖ := mul_lt_mul_of_pos_left hx hr
    have h2 : r * (C * ‖x‖) = max M 0 + 1 := by
      dsimp [r, C]
      field_simp [hxn.ne', hε.ne']
    have h3 : M ≤ max M 0 := le_max_left M 0
    linarith

noncomputable def buildV {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) : ℕ → B
  | m =>
    let S : ℂ := ∑ k : Fin m, poly k.1 (zSeq m) * T (buildV T hT k.1)
    let M : ℝ := ((m : ℝ) + ‖S‖) / ‖poly m (zSeq m)‖
    Classical.choose (exists_small_large T hT M (1 / (m.factorial : ℝ)) (by positivity))
termination_by m => m

lemma buildV_spec {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) (m : ℕ) :
    ‖buildV T hT m‖ ≤ 1 / (m.factorial : ℝ) ∧
    ((m : ℝ) + ‖∑ k ∈ Finset.range m, poly k (zSeq m) * T (buildV T hT k)‖) /
        ‖poly m (zSeq m)‖ ≤ ‖T (buildV T hT m)‖ := by
  rw [buildV]
  have hsum : (∑ k : Fin m, poly k.1 (zSeq m) * T (buildV T hT k.1)) =
      ∑ k ∈ Finset.range m, poly k (zSeq m) * T (buildV T hT k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => poly k (zSeq m) * T (buildV T hT k))]
  rw [← hsum]
  exact Classical.choose_spec
    (exists_small_large T hT _ (1 / (m.factorial : ℝ)) (by positivity))

lemma exists_v_seq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) :
    ∃ v : ℕ → B,
      (∀ m : ℕ, ‖v m‖ ≤ 1 / (m.factorial : ℝ)) ∧
      (∀ m : ℕ, ((m : ℝ) + ‖∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)‖) /
          ‖poly m (zSeq m)‖ ≤ ‖T (v m)‖) :=
  ⟨buildV T hT, fun m => (buildV_spec T hT m).1, fun m => (buildV_spec T hT m).2⟩

end OMA.MO512628Proof

theorem OMA.solution : type_of% @OMA.S_mo_512628.main := by
  intro B _ _ _ T hT
  open OMA.MO512628Proof in
  obtain ⟨v, hv, hvT⟩ := exists_v_seq T hT
  let f : ℂ → B := fun z => ∑' k : ℕ, poly k z • v k
  refine ⟨Metric.ball 0 2, Metric.isOpen_ball, f, ?_, ?_⟩
  · intro z hz
    have hderiv : HasDerivAt (fun w => ∑' k : ℕ, poly k w • v k)
        (∑' k : ℕ, polyDeriv k z • v k) z := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun k w => poly k w • v k)
        (g' := fun k w => polyDeriv k w • v k)
        (u := fun k => (6 : ℝ) ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial 6) Metric.isOpen_ball
        (convex_ball (0 : ℂ) 2).isPreconnected
        (fun k w _ => (hasDerivAt_poly k w).smul_const (v k)) ?_
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)) ?_ hz
      · intro k w hw
        rw [norm_smul]
        calc ‖polyDeriv k w‖ * ‖v k‖
            ≤ (6 : ℝ) ^ k * (1 / (k.factorial : ℝ)) :=
              mul_le_mul (norm_polyDeriv_le hw) (hv k) (norm_nonneg _) (by positivity)
          _ = (6 : ℝ) ^ k / (k.factorial : ℝ) := by ring
      · refine Summable.of_norm_bounded (Real.summable_pow_div_factorial 3) fun k => ?_
        rw [norm_smul]
        calc ‖poly k 0‖ * ‖v k‖
            ≤ (3 : ℝ) ^ k * (1 / (k.factorial : ℝ)) :=
              mul_le_mul (norm_poly_le (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)))
                (hv k) (norm_nonneg _) (by positivity)
          _ = (3 : ℝ) ^ k / (k.factorial : ℝ) := by ring
    exact hderiv.differentiableAt.differentiableWithinAt
  · intro hcont
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
    have hcat : ContinuousAt (fun z => T (f z)) 0 :=
      hcont.continuousAt (Metric.isOpen_ball.mem_nhds h0mem)
    have hlim : Filter.Tendsto (fun m => ‖T (f (zSeq m))‖) Filter.atTop (nhds ‖T (f 0)‖) :=
      (continuous_norm.continuousAt.comp hcat).tendsto.comp tendsto_zSeq
    have hlt : ∀ᶠ m in Filter.atTop, ‖T (f (zSeq m))‖ < ‖T (f 0)‖ + 1 :=
      hlim.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
    let m : ℕ := max N (Nat.ceil (‖T (f 0)‖ + 1) + 1)
    have hm1 : ‖T (f (zSeq m))‖ < ‖T (f 0)‖ + 1 := hN m (le_max_left _ _)
    have hfm : f (zSeq m) = ∑ k ∈ Finset.range (m + 1), poly k (zSeq m) • v k := by
      dsimp [f]
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [poly_eq_zero_of_lt (by omega), zero_smul]
    have hTfm : T (f (zSeq m)) =
        (∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)) +
        poly m (zSeq m) * T (v m) := by
      rw [hfm, map_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul, smul_eq_mul]
      · rw [LinearMap.map_smul, smul_eq_mul]
    have hpm : 0 < ‖poly m (zSeq m)‖ := norm_pos_iff.mpr (poly_ne_zero_self m)
    have hspec := hvT m
    have hmul : (m : ℝ) + ‖∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)‖ ≤
        ‖poly m (zSeq m) * T (v m)‖ := by
      rw [norm_mul]
      exact (div_le_iff₀ hpm).mp hspec |>.trans (le_of_eq (mul_comm _ _))
    have hlb : (m : ℝ) ≤ ‖T (f (zSeq m))‖ := by
      rw [hTfm]
      have htri := norm_add_le
        ((∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)) + poly m (zSeq m) * T (v m))
        (-(∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)))
      have hcancel : ((∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k)) +
          poly m (zSeq m) * T (v m)) +
          (-(∑ k ∈ Finset.range m, poly k (zSeq m) * T (v k))) =
          poly m (zSeq m) * T (v m) := by ring
      rw [hcancel, norm_neg] at htri
      linarith
    have hm2 : ‖T (f 0)‖ + 1 < (m : ℝ) := by
      have hceil : ‖T (f 0)‖ + 1 ≤ (Nat.ceil (‖T (f 0)‖ + 1) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (‖T (f 0)‖ + 1) + 1 : ℕ) ≤ m := le_max_right _ _
      have hle' : ((Nat.ceil (‖T (f 0)‖ + 1) : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hle
      linarith
    linarith
