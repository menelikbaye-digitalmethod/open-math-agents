import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.RCLike.Real

open scoped BigOperators
open Set Polynomial

theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.goodman_simple_roots := by
  classical
  let q : ℂ[X] := X ^ 4 + (-(C ((20 / 3 : ℝ) : ℂ)) * X ^ 3 + C 2 * X ^ 2 - C 20 * X + C 101)
  let c : ℝ := Real.sqrt (9159995 / 900)
  let S : Set ℂ := Erdos1047.sublevelSet q c
  have hdeg : q.natDegree = 4 := by dsimp [q]; compute_degree!
  have hmonic : q.Monic := by
    refine monic_X_pow_add (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_))
    have : (-(C ((20 / 3 : ℝ) : ℂ)) * X ^ 3 + C 2 * X ^ 2 - C 20 * X + C 101).natDegree ≤ 3 := by compute_degree!
    omega
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  let gsq (x y : ℝ) : ℝ :=
    (3 * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) - 20 * (x ^ 3 - 3 * x * y ^ 2) +
      6 * (x ^ 2 - y ^ 2) - 60 * x + 303) ^ 2 +
    (3 * (4 * x ^ 3 * y - 4 * x * y ^ 3) - 20 * (3 * x ^ 2 * y - y ^ 3) + 12 * x * y - 60 * y) ^ 2
  have hmem (z : ℂ) : z ∈ S ↔ gsq z.re z.im ≤ 9159995 / 100 := by
    have he : (3 : ℂ) * q.eval z = ((3 : ℝ) : ℂ) * z ^ 4 - ((20 : ℝ) : ℂ) * z ^ 3 +
        ((6 : ℝ) : ℂ) * z ^ 2 - ((60 : ℝ) : ℂ) * z + ((303 : ℝ) : ℂ) := by norm_num [q]; ring
    have hq : ‖(3 : ℂ) * q.eval z‖ ^ 2 = gsq z.re z.im := by
      rw [he, Complex.sq_norm, Complex.normSq_apply]
      simp only [gsq, pow_succ, pow_zero, mul_assoc, one_mul, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [norm_mul, Complex.norm_ofNat] at hq
    change ‖q.eval z‖ ≤ Real.sqrt (9159995 / 900) ↔ _
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), ← hq]; constructor <;> intro h <;> nlinarith
  have hbar (z : ℂ) (hz : z ∈ S) : z.re ≠ 0 ∧ z.re ≠ 5 ∧ (z.re < 0 → z.im ≠ 0) := by
    have h := (hmem z).1 hz
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx hy => ?_⟩
    · rw [hx] at h; let u := z.im ^ 2 - 1
      have hu : -1 ≤ u := by dsimp [u]; nlinarith [sq_nonneg z.im]
      have he : gsq 0 z.im = 91600 + u ^ 2 * (9 * u ^ 2 + 400 * u + 600) := by dsimp [gsq, u]; ring
      rw [he] at h; nlinarith [mul_nonneg (sq_nonneg u) (by nlinarith [sq_nonneg u] : 0 ≤ 9 * u ^ 2 + 400 * u + 600)]
    · rw [hx] at h; let v := z.im ^ 2; have hv : 0 ≤ v := sq_nonneg _
      have he : gsq 5 z.im = 222784 + 147264 * v + 21504 * v ^ 2 + 664 * v ^ 3 + 9 * v ^ 4 := by dsimp [gsq, v]; ring
      rw [he] at h; nlinarith [pow_nonneg hv 2, pow_nonneg hv 3, pow_nonneg hv 4]
    · rw [hy] at h; let t := -z.re; have ht : 0 ≤ t := neg_nonneg.mpr hx.le
      have he : gsq z.re 0 = (3 * t ^ 4 + 20 * t ^ 3 + 6 * t ^ 2 + 60 * t + 303) ^ 2 := by dsimp [gsq, t]; ring
      rw [he] at h
      have hp : 303 ≤ 3 * t ^ 4 + 20 * t ^ 3 + 6 * t ^ 2 + 60 * t + 303 := by
        nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      nlinarith
  let zone (z : ℂ) : Fin 4 := if z.re < 0 then if z.im < 0 then 0 else 1 else if z.re < 5 then 2 else 3
  have hzc {U : Set ℂ} (hU : IsPreconnected U) (hsub : U ⊆ S) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
      zone z = zone w := by
    have hre := Complex.continuous_re.continuousOn (s := U)
    have hl : z.re < 0 ↔ w.re < 0 :=
      ⟨fun h => hU.gt_of_ne hre (fun v hv => (hbar v (hsub hv)).1) ⟨z, hz, h⟩ hw,
       fun h => hU.gt_of_ne hre (fun v hv => (hbar v (hsub hv)).1) ⟨w, hw, h⟩ hz⟩
    have hr : z.re < 5 ↔ w.re < 5 :=
      ⟨fun h => hU.gt_of_ne hre (fun v hv => (hbar v (hsub hv)).2.1) ⟨z, hz, h⟩ hw,
       fun h => hU.gt_of_ne hre (fun v hv => (hbar v (hsub hv)).2.1) ⟨w, hw, h⟩ hz⟩
    by_cases h0 : z.re < 0
    · have hne (v : ℂ) (hv : v ∈ U) : v.im ≠ 0 :=
        (hbar v (hsub hv)).2.2 (hU.gt_of_ne hre (fun y hy => (hbar y (hsub hy)).1) ⟨z, hz, h0⟩ hv)
      have hi : z.im < 0 ↔ w.im < 0 :=
        ⟨fun h => hU.gt_of_ne Complex.continuous_im.continuousOn hne ⟨z, hz, h⟩ hw,
         fun h => hU.gt_of_ne Complex.continuous_im.continuousOn hne ⟨w, hw, h⟩ hz⟩
      simp [zone, h0, hl.mp h0, hi]
    · simp [zone, h0, mt hl.mpr h0, hr]
  have hScomp : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le q.continuous.norm continuous_const)
      (Metric.isBounded_ball.subset (t := Metric.ball (0 : ℂ) (c + 100)) fun z hz => ?_)
    rw [Metric.mem_ball, dist_zero_right]; by_contra! h
    have h4 : z ^ 4 = q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3 - 2 * z ^ 2 + 20 * z - 101 := by
      simp only [q, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C]; ring
    have hn : ‖z‖ ^ 4 ≤ ‖q.eval z‖ + 20 / 3 * ‖z‖ ^ 3 + 2 * ‖z‖ ^ 2 + 20 * ‖z‖ + 101 := by
      calc ‖z‖ ^ 4 = ‖z ^ 4‖ := (norm_pow z 4).symm
        _ ≤ ‖q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3 - 2 * z ^ 2 + 20 * z‖ + ‖(101 : ℂ)‖ := by rw [h4]; exact norm_sub_le _ _
        _ ≤ ‖q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3 - 2 * z ^ 2‖ + ‖(20 : ℂ) * z‖ + 101 := by
            have := norm_add_le (q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3 - 2 * z ^ 2) (20 * z); norm_num at *; linarith
        _ ≤ ‖q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3‖ + ‖(2 : ℂ) * z ^ 2‖ + 20 * ‖z‖ + 101 := by
            have := norm_sub_le (q.eval z + ((20 / 3 : ℝ) : ℂ) * z ^ 3) (2 * z ^ 2); simp only [norm_mul, Complex.norm_ofNat] at *; linarith
        _ ≤ ‖q.eval z‖ + ‖((20 / 3 : ℝ) : ℂ) * z ^ 3‖ + 2 * ‖z‖ ^ 2 + 20 * ‖z‖ + 101 := by
            have := norm_add_le (q.eval z) (((20 / 3 : ℝ) : ℂ) * z ^ 3); simp only [norm_mul, norm_pow, Complex.norm_ofNat] at *; linarith
        _ = _ := by simp [norm_mul, norm_pow, Complex.norm_real]
    have : 100 ≤ ‖z‖ := by linarith
    change ‖q.eval z‖ ≤ c at hz
    nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
  have hroot {z : ℂ} (hz : z ∈ S) : ∃ r ∈ connectedComponentIn S z, q.eval r = 0 := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
    let x : S := ⟨z, hz⟩; let F : S → ℂ := fun y => q.eval y.1; let Z := F ⁻¹' {0}
    have hF : Continuous F := q.continuous.comp continuous_subtype_val
    have han : AnalyticOnNhd ℂ q.eval univ := fun w _ => q.differentiable.analyticAt w
    have hmap : IsOpenMap q.eval := han.is_constant_or_isOpenMap.resolve_left
      fun ⟨w, heq⟩ => by
        have hqC : q = C w := Polynomial.funext fun v => by simpa using heq v
        rw [hqC, natDegree_C] at hdeg; omega
    have hclopen (U : Set S) (hU : IsClopen U) (hxU : x ∈ U) : (Z ∩ U).Nonempty := by
      obtain ⟨m, hm, hmin⟩ := hU.1.isCompact.exists_isMinOn ⟨x, hxU⟩ hF.norm.continuousOn
      by_cases hm0 : F m = 0; · exact ⟨m, hm0, hm⟩
      obtain ⟨V, hV, hEq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU.2
      have hcl : F m ∈ closure (Metric.ball (0 : ℂ) ‖F m‖) := by
        rw [closure_ball _ (norm_pos_iff.mpr hm0).ne', Metric.mem_closedBall, dist_zero_right]
      obtain ⟨_, ⟨v, hvV, rfl⟩, hwi⟩ := mem_closure_iff.mp hcl (q.eval '' V) (hmap V hV) ⟨m.1, by rw [← hEq] at hm; exact hm, rfl⟩
      have hvlt : ‖q.eval v‖ < ‖F m‖ := by simpa [Metric.mem_ball, dist_zero_right] using hwi
      exact ((hmin (show (⟨v, hvlt.le.trans m.2⟩ : S) ∈ U from by rw [← hEq]; exact hvV)).not_gt hvlt).elim
    obtain ⟨r, hrZ, hrC⟩ := (isClosed_singleton.preimage hF).isCompact.inter_iInter_nonempty
      (fun i : {U : Set S // IsClopen U ∧ x ∈ U} => i.1) (fun i => i.2.1.1) fun _ =>
        hclopen _ (isClopen_biInter_finset fun i _ => i.2.1) (mem_iInter₂.2 fun i _ => i.2.2)
    rw [← connectedComponent_eq_iInter_isClopen] at hrC
    exact ⟨r.1, connectedComponentIn_eq_image hz ▸ ⟨r, hrC, rfl⟩, hrZ⟩
  let R := q.rootSet ℂ; let W := Erdos1047.componentsIn S; let T (z : ℂ) := connectedComponentIn S z
  have hcomp : W = T '' R := by
    ext U; refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨r, hr, e⟩ => ⟨r, ?_, e.symm⟩⟩
    · obtain ⟨r, hr, h0⟩ := hroot hz
      exact ⟨r, hmonic.mem_rootSet.mpr (by simpa using h0), e ▸ (connectedComponentIn_eq hr).symm⟩
    · change ‖q.eval r‖ ≤ c; rw [show q.eval r = 0 by simpa using hmonic.mem_rootSet.mp hr, norm_zero]; exact hc.le
  have hRfin : R.Finite := q.rootSet_finite ℂ
  have hWfin : W.Finite := hcomp ▸ hRfin.image T
  have hWle : W.ncard ≤ R.ncard := hcomp ▸ Set.ncard_image_le hRfin
  have hRle : R.ncard ≤ 4 := (q.ncard_rootSet_le ℂ).trans_eq hdeg
  let pts : Fin 4 → ℂ := ![⟨-1, -2⟩, ⟨-1, 2⟩, ⟨2, 0⟩, ⟨13 / 2, 0⟩]
  have hpm (i : Fin 4) : pts i ∈ S := by rw [hmem]; fin_cases i <;> norm_num [pts, gsq]
  have hpz (i : Fin 4) : zone (pts i) = i := by fin_cases i <;> apply Fin.ext <;> norm_num [zone, pts]
  let F (i : Fin 4) := T (pts i)
  have hFsub : range F ⊆ W := by rintro _ ⟨i, rfl⟩; exact ⟨pts i, hpm i, rfl⟩
  have hFinj : Function.Injective F := fun i j hij => by
    simpa only [hpz] using hzc (isConnected_connectedComponentIn_iff.mpr (hpm i)).isPreconnected
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hpm i))
      (show pts j ∈ F i from hij ▸ show pts j ∈ F j from mem_connectedComponentIn (hpm j))
  have hFcard : (range F).ncard = 4 := by rw [Set.ncard_range_of_injective hFinj]; simp
  have hWge : 4 ≤ W.ncard := hFcard ▸ Set.ncard_le_ncard hFsub hWfin
  have hWcard : W.ncard = 4 := le_antisymm (hWle.trans hRle) hWge
  have hrange : range F = W := Set.eq_of_subset_of_ncard_le hFsub (by rw [hWcard, hFcard]) hWfin
  have hcen (w : ℂ) (hw : w ∈ S) (hz : zone w = 2) : w ∈ F 2 := by
    obtain ⟨i, hi⟩ : T w ∈ range F := hrange.symm ▸ ⟨w, hw, rfl⟩
    have hconst := hzc (isConnected_connectedComponentIn_iff.mpr (hpm i)).isPreconnected
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hpm i))
      (show w ∈ F i from hi ▸ show w ∈ T w from mem_connectedComponentIn hw)
    rw [hpz, hz] at hconst; simpa [hconst] using (show w ∈ F i from hi ▸ show w ∈ T w from mem_connectedComponentIn hw)
  refine ⟨q, c, hmonic, hdeg, le_antisymm hRle (hWge.trans hWle), hc, hWcard, F 2, hFsub ⟨2, rfl⟩, fun hconv => ?_⟩
  let wL : ℂ := ⟨1 / 200, -1⟩; let wU : ℂ := ⟨1 / 200, 1⟩
  have hm := connectedComponentIn_subset S (pts 2) <| hconv
    (hcen wL ((hmem _).2 (by norm_num [wL, gsq])) (by norm_num [wL, zone]))
    (hcen wU ((hmem _).2 (by norm_num [wU, gsq])) (by norm_num [wU, zone]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show (1 / 2 : ℝ) • wL + (1 / 2 : ℝ) • wU = ⟨1 / 200, 0⟩ by
    apply Complex.ext <;> norm_num [wL, wU], hmem] at hm
  norm_num [gsq] at hm
