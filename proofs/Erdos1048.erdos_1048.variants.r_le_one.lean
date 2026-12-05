import FormalConjectures.ErdosProblems.«1048»
import Mathlib.Analysis.Complex.OpenMapping

/-! Pommerenke's diameter bound for a component of `{z : ‖f(z)‖ < 1}` when all roots have `‖z‖ ≤ r ≤ 1`. -/

open Set Polynomial
open scoped BigOperators ComplexConjugate ENNReal

namespace Erdos1048Short

private lemma eval_open (f : ℂ[X]) (hn : 0 < f.natDegree) : IsOpenMap f.eval := by
  rcases (AnalyticOnNhd.eval_polynomial f).is_constant_or_isOpenMap with ⟨c, hc⟩ | ho
  · have heq : f = C c := Polynomial.funext (by simpa using hc)
    simp [heq] at hn
  · exact ho

private lemma closure_inter_comp {S : Set ℂ} {z : ℂ} (hz : z ∈ S) :
    closure (connectedComponentIn S z) ∩ S ⊆ connectedComponentIn S z := by
  have hpre : IsPreconnected (closure (connectedComponentIn S z) ∩ S) :=
    (isConnected_connectedComponentIn_iff.mpr hz).isPreconnected.subset_closure
      (fun _ h => ⟨subset_closure h, connectedComponentIn_subset S z h⟩) inter_subset_left
  exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right

private lemma norm_lt_one_of_open_sub {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ Metric.closedBall (0 : ℂ) 1) {z : ℂ} (hz : z ∈ U) : ‖z‖ < 1 := by
  simpa only [interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right] using
    interior_mono hsub (hU.interior_eq.symm ▸ hz)

private lemma ediam_gt {K : Set ℂ} {x y : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hx : x ∈ closure K) (hy : y ∈ closure K) (hxy : d < dist x y) :
    ENNReal.ofReal d < Metric.ediam K := by
  rw [← Metric.ediam_closure]
  exact lt_of_lt_of_le (by rw [edist_dist]; exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hxy, by linarith⟩)
    (Metric.edist_le_ediam_of_mem hx hy)

private lemma sum_normSq_shift {n : ℕ} (b : Fin n → ℂ) (hb : ∑ i, b i = 0) (z : ℂ) :
    ∑ i, Complex.normSq (z - b i) = (n : ℝ) * Complex.normSq z + ∑ i, Complex.normSq (b i) := by
  have hc : ∑ i, conj (b i) = 0 := by rw [← map_sum (starRingEnd ℂ), hb, map_zero]
  have hre : ∑ i, (z * conj (b i)).re = 0 := by
    change ∑ i, Complex.reLm (z * conj (b i)) = 0
    rw [← map_sum Complex.reLm, ← Finset.mul_sum, hc, mul_zero, map_zero]
  simp only [Complex.normSq_sub z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hre, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma norm_prod_le_one {n : ℕ} (p : Fin n → ℂ) (hp : ∑ i, ‖p i‖ ^ 2 ≤ n) :
    ‖∏ i, p i‖ ≤ 1 := by
  have h1 : ∏ i, ‖p i‖ ^ 2 ≤ 1 := by
    calc ∏ i, ‖p i‖ ^ 2
        ≤ ∏ i, Real.exp (‖p i‖ ^ 2 - 1) :=
          Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => by
            linarith [Real.add_one_le_exp (‖p i‖ ^ 2 - 1)]
      _ = Real.exp (∑ i, (‖p i‖ ^ 2 - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by simp [Finset.sum_sub_distrib]; linarith)
      _ = 1 := Real.exp_zero
  rw [Finset.prod_pow, ← norm_prod] at h1
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using h1)

private lemma escapes_unit {n : ℕ} (f : ℂ[X]) (a : Fin n → ℂ)
    (hfEval : ∀ z, f.eval z = ∏ i, (z - a i)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hne : ∃ i, a i ≠ 0) (h0 : (0 : ℂ) ∈ Erdos1048.openLevelSet f) :
    ∃ w ∈ connectedComponentIn (Erdos1048.openLevelSet f) 0, 1 < ‖w‖ := by
  let S := Erdos1048.openLevelSet f
  let K := connectedComponentIn S 0
  have hKopen : IsOpen K := (isOpen_lt f.continuous.norm continuous_const).connectedComponentIn
  have h0K : (0 : ℂ) ∈ K := mem_connectedComponentIn h0
  by_contra! hKnorm
  have hKunit : K ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKnorm z hz
  have hClunit : closure K ⊆ Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal hKunit Metric.isClosed_closedBall
  let g : ℂ[X] := ∏ i, (1 - C (conj (a i)) * X)
  have hgEval (z : ℂ) : g.eval z = ∏ i, (1 - conj (a i) * z) := by simp [g, eval_prod]
  have hle (z : ℂ) (hz : z ∈ closure K) : ‖f.eval z‖ ≤ ‖g.eval z‖ := by
    rw [hfEval, hgEval, norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hClunit hz
    have hEq : ‖1 - conj (a i) * z‖ ^ 2 - ‖z - a i‖ ^ 2 = (1 - ‖a i‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]; ring
    have hsq : ‖z - a i‖ ^ 2 ≤ ‖1 - conj (a i) * z‖ ^ 2 := by
      have h1 : 0 ≤ 1 - ‖a i‖ ^ 2 := by nlinarith [ha i, norm_nonneg (a i)]
      have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz1, norm_nonneg z]
      linarith [mul_nonneg h1 h2]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hgNz (z : ℂ) (hz : z ∈ closure K) : g.eval z ≠ 0 := by
    intro hg0
    have hf0 : f.eval z = 0 := by simpa [hg0] using hle z hz
    have hlt := norm_lt_one_of_open_sub hKopen hKunit
      (closure_inter_comp h0 ⟨hz, show ‖f.eval z‖ < 1 by simp [hf0]⟩)
    rw [hgEval, Finset.prod_eq_zero_iff] at hg0
    obtain ⟨i, _, hi⟩ := hg0
    have h1 := congrArg norm (sub_eq_zero.mp hi).symm
    rw [norm_mul, Complex.norm_conj, norm_one] at h1
    nlinarith [ha i, norm_nonneg z]
  have hgBig (z : ℂ) (hz : z ∈ K) : 1 ≤ ‖g.eval z‖ := by
    have hfr : ∀ w ∈ frontier K, ‖(g.eval w)⁻¹‖ ≤ 1 := fun w hw => by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ((?_ : 1 ≤ ‖f.eval w‖).trans (hle w hw.1))
      by_contra! hlt
      exact hw.2 (hKopen.interior_eq.symm ▸ closure_inter_comp h0 ⟨hw.1, hlt⟩)
    have hinv := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_closedBall.subset hKunit)
      (g.differentiable.differentiableOn.inv hgNz).diffContOnCl hfr (subset_closure hz)
    rw [Pi.inv_apply, norm_inv] at hinv
    exact (inv_le_one₀ (norm_pos_iff.mpr (hgNz z (subset_closure hz)))).mp hinv
  obtain ⟨j, hj⟩ := hne
  have hg0 : g.eval 0 = 1 := by simp [hgEval]
  have hgZero : g.eval (conj (a j))⁻¹ = 0 := by
    rw [hgEval]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have han : AnalyticOnNhd ℂ g.eval univ := fun z _ => g.differentiable.analyticAt z
  rcases han.is_constant_or_isOpenMap with ⟨c, hconst⟩ | hmap
  · exact one_ne_zero (hg0.symm.trans ((hconst 0).trans ((hconst _).symm.trans hgZero)))
  · have hcl : (1 : ℂ) ∈ closure (Metric.ball 0 1) := by
      rw [closure_ball _ one_ne_zero]; simp
    obtain ⟨_, ⟨z, hz, rfl⟩, hwb⟩ := mem_closure_iff.mp hcl (g.eval '' K) (hmap _ hKopen) ⟨0, h0K, hg0⟩
    exact (not_lt_of_ge (hgBig z hz)) (by simpa [Metric.mem_ball, dist_zero_right] using hwb)

end Erdos1048Short

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.r_le_one := by
  open Erdos1048Short in
  intro r hr hr1 f hf hd hroots
  classical
  have hn : 0 < f.natDegree := by
    rw [degree_eq_natDegree hf.ne_zero] at hd
    exact Nat.succ_le_iff.mp (by exact_mod_cast hd : 1 ≤ f.natDegree)
  let L := f.roots.toList
  let a : Fin L.length → ℂ := L.get
  have hL : L.length = f.natDegree := by
    simpa [L] using (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hnL : 0 < L.length := hL.symm ▸ hn
  have ha (i : Fin L.length) : ‖a i‖ ≤ r :=
    hroots (a i) (Multiset.mem_toList.mp (List.get_mem L i))
  have hfEval (z : ℂ) : f.eval z = ∏ i, (z - a i) := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf z, ← List.prod_ofFn]
    change _ = (List.ofFn ((fun r => z - r) ∘ L.get)).prod
    rw [← List.map_ofFn, List.ofFn_get]; simp [L]
  let S := Erdos1048.openLevelSet f
  have hSopen : IsOpen S := isOpen_lt f.continuous.norm continuous_const
  have hmap : IsOpenMap f.eval := eval_open f hn
  by_cases h0 : (0 : ℂ) ∈ S
  · refine ⟨0, h0, ?_⟩
    let K := connectedComponentIn S 0
    by_cases hall : ∀ i, a i = 0
    · have hB : Metric.ball (0 : ℂ) 1 ⊆ S := fun z hz => by
        change ‖f.eval z‖ < 1
        rw [hfEval, norm_prod]
        simp only [hall, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_lt_one₀ (norm_nonneg _) (by simpa [Metric.mem_ball, dist_zero_right] using hz) hnL.ne'
      have hC : Metric.closedBall (0 : ℂ) 1 ⊆ closure K :=
        closure_ball (0 : ℂ) one_ne_zero ▸ closure_mono
          ((convex_ball 0 1).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self zero_lt_one) hB)
      exact ediam_gt (x := 1) (y := -1) (by linarith) (hC (by simp)) (hC (by simp)) (by
        rw [dist_eq_norm, show (1 : ℂ) - (-1) = ((2 : ℝ) : ℂ) by push_cast; ring]; norm_num; linarith)
    · push Not at hall
      obtain ⟨w, hw, hw1⟩ := escapes_unit f a hfEval (fun i => (ha i).trans hr1) hall h0
      rcases hr1.eq_or_lt with rfl | hr_lt
      · exact ediam_gt (by norm_num) (subset_closure hw) (subset_closure (mem_connectedComponentIn h0))
          (by norm_num [dist_zero_right]; exact hw1)
      · have hnR : 0 < (L.length : ℝ) := by exact_mod_cast hnL
        have hnC : (L.length : ℂ) ≠ 0 := by exact_mod_cast hnL.ne'
        let c := (∑ i, a i) / (L.length : ℂ)
        have hc : ‖c‖ ≤ r := by
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnR]
          calc ‖∑ i, a i‖ ≤ ∑ i, ‖a i‖ := norm_sum_le _ _
            _ ≤ ∑ _ : Fin L.length, r := Finset.sum_le_sum fun i _ => ha i
            _ = r * L.length := by simp [nsmul_eq_mul, mul_comm]
        let b (i : Fin L.length) := a i - c
        have hb : ∑ i, b i = 0 := by
          simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, c]; field_simp [hnC]; ring
        have hvar : ∑ i, ‖b i‖ ^ 2 ≤ (L.length : ℝ) * (r ^ 2 - ‖c‖ ^ 2) := by
          have h := sum_normSq_shift b hb (-c)
          have hid (i : Fin L.length) : -c - b i = -a i := by dsimp [b]; abel
          simp only [hid, Complex.normSq_eq_norm_sq, norm_neg] at h
          have hsum : ∑ i, ‖a i‖ ^ 2 ≤ (L.length : ℝ) * r ^ 2 := by
            calc ∑ i, ‖a i‖ ^ 2 ≤ ∑ _ : Fin L.length, r ^ 2 :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
              _ = _ := by simp [nsmul_eq_mul]
          nlinarith
        let R := Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)
        have hR2 : R ^ 2 = 1 - r ^ 2 + ‖c‖ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])
        have hrc : ‖c‖ < R :=
          (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by nlinarith [hr_lt, hr])
        have hB : Metric.ball c R ⊆ S := fun z hz => by
          have hdisk : ∀ u ∈ Metric.closedBall c R, ‖f.eval u‖ ≤ 1 := fun u hu => by
            rw [Metric.mem_closedBall, dist_eq_norm] at hu
            have huc : ‖u - c‖ ^ 2 ≤ 1 - r ^ 2 + ‖c‖ ^ 2 :=
              hR2 ▸ pow_le_pow_left₀ (norm_nonneg _) hu 2
            have hnrm := sum_normSq_shift b hb (u - c)
            have hid (i : Fin L.length) : u - c - b i = u - a i := by dsimp [b]; abel
            simp only [hid, Complex.normSq_eq_norm_sq] at hnrm
            rw [hfEval]
            exact norm_prod_le_one _ (by rw [hnrm]; nlinarith [mul_le_mul_of_nonneg_left huc hnR.le])
          have hTout : f.eval '' Metric.ball c R ⊆ Metric.closedBall (0 : ℂ) 1 := by
            rintro _ ⟨u, hu, rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hdisk u (Metric.ball_subset_closedBall hu)
          exact norm_lt_one_of_open_sub (hmap _ Metric.isOpen_ball) hTout ⟨z, hz, rfl⟩
        have hCK : Metric.closedBall c R ⊆ closure K :=
          closure_ball c ((norm_nonneg c).trans_lt hrc).ne' ▸ closure_mono
            ((convex_ball c R).isPreconnected.subset_connectedComponentIn
              (by simpa [Metric.mem_ball, dist_zero_left] using hrc) hB)
        have hwc : w ≠ c := by rintro rfl; linarith [hc.trans hr1]
        have hd0 : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
        let t := R / ‖w - c‖
        let u := c - t • (w - c)
        have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hd0.le
        have hu_mem : u ∈ Metric.closedBall c R := by
          rw [Metric.mem_closedBall, dist_eq_norm, show u - c = -(t • (w - c)) by dsimp [u]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hd0.ne']
        have hdu : dist w u = ‖w - c‖ + R := by
          rw [dist_eq_norm, show w - u = (1 + t) • (w - c) by dsimp [u]; push_cast; ring,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), add_mul, one_mul,
            div_mul_cancel₀ _ hd0.ne']
        have hRlo : 1 - r + ‖c‖ ≤ R := (sq_le_sq₀ (by linarith [norm_nonneg c]) (Real.sqrt_nonneg _)).1
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hc)])
        have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
        exact ediam_gt (by linarith) (subset_closure hw) (hCK hu_mem) (by linarith)
  · have hunit (i : Fin L.length) : ‖a i‖ = 1 := by
      apply le_antisymm ((ha i).trans hr1)
      by_contra! hlt
      apply h0; change ‖f.eval 0‖ < 1
      simp only [hfEval, norm_prod, zero_sub, norm_neg]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖a j‖) (Finset.mem_univ i)]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => (ha j).trans hr1)).trans_lt hlt
    have hr_eq : r = 1 := le_antisymm hr1 (hunit ⟨0, hnL⟩ ▸ ha ⟨0, hnL⟩)
    have h0cl : (0 : ℂ) ∈ closure S := by
      have hb : f.eval 0 ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; simp [hfEval, norm_prod, hunit]
      simpa [S, Erdos1048.openLevelSet, Metric.ball, dist_zero_right] using
        hmap.preimage_closure_subset_closure_preimage hb
    have haS (i : Fin L.length) : a i ∈ S := by
      change ‖f.eval (a i)‖ < 1
      rw [hfEval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]; simp
    have hcov : S = ⋃ i : Fin L.length, connectedComponentIn S (a i) := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => connectedComponentIn_subset _ _)
      let U := connectedComponentIn S z
      have hcl := f.isClosedMap_eval.closure_image_subset U
      have hsurj := (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
        (hmap _ hSopen.connectedComponentIn)
        ⟨f.eval z, by simpa [S, Erdos1048.openLevelSet, Metric.mem_ball, dist_zero_right] using hz, ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
        (fun w hw => by
          obtain ⟨q, hq, rfl⟩ := hcl hw.1
          exact ⟨q, closure_inter_comp hz ⟨hq, by simpa [S, Erdos1048.openLevelSet, Metric.mem_ball, dist_zero_right] using hw.2⟩, rfl⟩)
      obtain ⟨r₀, hr₀U, hr₀0⟩ := hsurj (Metric.mem_ball_self zero_lt_one)
      dsimp only at hr₀0
      rw [hfEval, Finset.prod_eq_zero_iff] at hr₀0
      obtain ⟨i, _, hi⟩ := hr₀0
      have hri : a i = r₀ := (sub_eq_zero.mp hi).symm
      rw [mem_iUnion]; refine ⟨i, ?_⟩
      rw [hri, ← connectedComponentIn_eq hr₀U]
      exact mem_connectedComponentIn hz
    rw [hcov, closure_iUnion_of_finite, mem_iUnion] at h0cl
    obtain ⟨i, hi0⟩ := h0cl
    refine ⟨a i, haS i, ?_⟩
    have hw : ∃ w ∈ connectedComponentIn S (a i), 1 < ‖w‖ := by
      by_contra! h
      have hlt := norm_lt_one_of_open_sub hSopen.connectedComponentIn
        (fun w hw => by simpa [Metric.mem_closedBall, dist_zero_right] using h w hw)
        (mem_connectedComponentIn (haS i))
      linarith [hunit i]
    obtain ⟨w, hwK, hw1⟩ := hw
    rw [hr_eq]
    exact ediam_gt (by norm_num) (subset_closure hwK) hi0 (by norm_num [dist_zero_right]; exact hw1)
