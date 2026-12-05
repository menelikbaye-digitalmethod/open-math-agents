import FormalConjectures.ErdosProblems.«1042»
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

namespace Erdos1042Short

open Metric Set Filter Polynomial Finset InnerProductSpace Erdos1042 Erdos1047
open scoped BigOperators ENNReal Topology ComplexConjugate

private lemma harmonic_variation {u : ℂ → ℝ} {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (closedBall 0 R)) (hn : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ u z)
    (hw : ‖w‖ ≤ R / 2) : |u w - u 0| ≤ (4 * ‖w‖ / R) * u 0 := by
  have h0 : 0 ≤ u 0 := hn 0 (by simp [hR.le])
  have hw' : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have huc : ContinuousOn u (sphere 0 R) := fun z hz => (hu z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn (poissonKernel 0 w) (sphere 0 R) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [sub_sub_sub_cancel_right]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => by subst h; linarith [mem_sphere_zero_iff_norm.mp hz]))
  have hki : CircleIntegrable (fun z => poissonKernel 0 w z * u z) 0 R := (hk.mul huc).circleIntegrable hR.le
  have hui := huc.circleIntegrable hR.le
  have hmean : Real.circleAverage u 0 R = u 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa [abs_of_pos hR] using hu)
  have hpoi : Real.circleAverage (fun z => poissonKernel 0 w z * u z) 0 R = u w := hu.circleAverage_poissonKernel_smul hw'
  have hbound : ((R - ‖w‖) / (R + ‖w‖)) * u 0 ≤ u w ∧ u w ≤ ((R + ‖w‖) / (R - ‖w‖)) * u 0 := by
    constructor
    · have h := Real.circleAverage_mono (hui.const_smul (a := (R - ‖w‖) / (R + ‖w‖))) hki fun z hz => by
        rw [abs_of_pos hR] at hz
        have hker : (R - ‖w‖) / (R + ‖w‖) ≤ poissonKernel 0 w z := by
          rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
          simpa only [sub_zero] using le_re_herglotzRieszKernel hz hw'
        exact mul_le_mul_of_nonneg_right hker (hn z (sphere_subset_closedBall hz))
      rwa [Real.circleAverage_smul, smul_eq_mul, hmean, hpoi] at h
    · have h := Real.circleAverage_mono hki (hui.const_smul (a := (R + ‖w‖) / (R - ‖w‖))) fun z hz => by
        rw [abs_of_pos hR] at hz
        have hker : poissonKernel 0 w z ≤ (R + ‖w‖) / (R - ‖w‖) := by
          rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
          simpa only [sub_zero] using re_herglotzRieszKernel_le hz hw'
        exact mul_le_mul_of_nonneg_right hker (hn z (sphere_subset_closedBall hz))
      rwa [Real.circleAverage_smul, smul_eq_mul, hmean, hpoi] at h
  have hh' : (R + ‖w‖) / (R - ‖w‖) ≤ 1 + 4 * ‖w‖ / R := by
    rw [div_le_iff₀ (by linarith), ← sub_nonneg]; apply (mul_nonneg_iff_of_pos_left hR).mp
    have : R * ((1 + 4 * ‖w‖ / R) * (R - ‖w‖) - (R + ‖w‖)) = 2 * ‖w‖ * (R - 2 * ‖w‖) := by field_simp; ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have hl' : 1 - 4 * ‖w‖ / R ≤ (R - ‖w‖) / (R + ‖w‖) := by
    rw [le_div_iff₀ (by positivity), ← sub_nonneg]; apply (mul_nonneg_iff_of_pos_left hR).mp
    have : R * ((R - ‖w‖) - (1 - 4 * ‖w‖ / R) * (R + ‖w‖)) = 2 * ‖w‖ * (R + 2 * ‖w‖) := by field_simp; ring
    rw [this]; positivity
  rw [abs_le]
  exact ⟨by linarith [(mul_le_mul_of_nonneg_right hl' h0).trans hbound.1],
    by linarith [hbound.2.trans (mul_le_mul_of_nonneg_right hh' h0)]⟩

private lemma lower_log_variation {f : ℂ → ℝ} {r E : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall 0 (r / 2))) (hE : ∀ z ∈ closedBall (0 : ℂ) (r / 2), E ≤ f z)
    {x : ℝ} (hx : |x| ≤ r / 4) : |f (x : ℂ) - f 0| ≤ 8 * |x| / r * (f 0 - E) := by
  have h := harmonic_variation (w := (x : ℂ)) (half_pos hr) (hf.sub (harmonicOnNhd_const E))
    (fun z hz => sub_nonneg.mpr (hE z hz)) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  simp only [Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs, sub_sub_sub_cancel_right] at h
  convert h using 1; ring

private lemma upper_log_variation {f : ℂ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall 0 (r / 2))) (hM : ∀ z ∈ closedBall (0 : ℂ) (r / 2), f z ≤ M)
    {x : ℝ} (hx : |x| ≤ r / 4) : |f (x : ℂ) - f 0| ≤ 8 * |x| / r * (M - f 0) := by
  have h := lower_log_variation hr hf.neg (fun z hz => neg_le_neg (hM z hz)) hx
  simp only [Pi.neg_apply] at h; rw [show -f (x : ℂ) - -f 0 = -(f (x : ℂ) - f 0) by ring, abs_neg] at h
  convert h using 1; ring

-- Pair products and transfinite diameter

private lemma card_lt_pairs {n : ℕ} (s : Finset (Fin n)) :
    ((s ×ˢ s).filter fun ij => ij.1 < ij.2).card = s.card.choose 2 := by
  classical
  let A := (s ×ˢ s).filter fun ij => ij.1 < ij.2
  let B := (s ×ˢ s).filter fun ij => ij.2 < ij.1
  have heq : s.offDiag = A ∪ B := by
    ext ⟨i, j⟩; simp only [A, B, Finset.mem_offDiag, Finset.mem_union, mem_filter, mem_product]; rw [ne_iff_lt_or_gt]; tauto
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_gt (mem_filter.mp hj).2
  have hcard : A.card = B.card := by
    rw [← card_map (Equiv.prodComm _ _).toEmbedding]; congr 1; ext ⟨i, j⟩; simp [A, B, and_comm]
  have h := congrArg Finset.card heq
  rw [offDiag_card, card_union_of_disjoint hd, ← hcard, ← two_mul, ← Nat.mul_sub_one] at h
  change A.card = _; rw [Nat.choose_two_right]; omega

private def pairSet (n : ℕ) : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

private lemma card_pairSet (n : ℕ) : (pairSet n).card = n.choose 2 := by
  rw [pairSet, card_lt_pairs, card_univ, Fintype.card_fin]

private noncomputable def pairProduct {n : ℕ} (z : Fin n → ℂ) : ℝ≥0∞ :=
  ∏ ij ∈ pairSet n, edist (z ij.1) (z ij.2)

private lemma pairProduct_eq {n : ℕ} (z : Fin n → ℂ) :
    pairProduct z = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j) := by
  classical
  let e : (Σ _ : Fin n, Fin n) ↪ Fin n × Fin n := ⟨fun p => (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h⟩
  have h : pairSet n = (Finset.univ.sigma fun i : Fin n => Finset.Ioi i).map e := by
    ext ⟨i, j⟩; simp only [pairSet, mem_filter, mem_product, Finset.mem_univ, true_and, Finset.mem_map, mem_sigma, Finset.mem_Ioi]
    exact ⟨fun hij => ⟨⟨i, j⟩, hij, rfl⟩, fun ⟨⟨a, b⟩, hab, he⟩ => by cases he; exact hab⟩
  rw [pairProduct, h, prod_map, prod_sigma]; rfl

private lemma capacity_lower_of_greedy {F : Set ℂ} {D : ℝ≥0∞}
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i, z i ∈ F) → ∃ w ∈ F, D ^ n ≤ ∏ j, edist w (z j)) :
    D ≤ transfiniteDiameter F := by
  have hcons {n : ℕ} (w : ℂ) (z : Fin n → ℂ) : pairProduct (Fin.cons w z) = (∏ j, edist w (z j)) * pairProduct z := by
    classical
    rw [pairProduct_eq, Fin.prod_univ_succ, pairProduct_eq]
    have hm (i : Fin n) : Finset.Ioi (Fin.succ i) = (Finset.Ioi i).map (Fin.succEmb n) := by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
    have hm0 : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
    simp only [hm, hm0, prod_map, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
  have hh (n : ℕ) : ∃ z : Fin n → ℂ, (∀ i, z i ∈ F) ∧ D ^ (n.choose 2) ≤ pairProduct z := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [pairProduct, pairSet]⟩
    | succ n ih =>
      obtain ⟨z, hz, hp⟩ := ih; obtain ⟨w, hw, hm⟩ := h n z hz
      refine ⟨Fin.cons w z, fun i => Fin.cases hw hz i, ?_⟩
      rw [hcons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]; exact mul_le_mul' hm hp
  rw [transfiniteDiameter, Filter.limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun m => ?_
  let n := max m 2; obtain ⟨z, hz, hp⟩ := hh n
  have hc : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (le_max_right m 2)
  have h1 : D ≤ nthDiameter F n := calc
    D = (D ^ (n.choose 2)) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hc.ne', ENNReal.rpow_one]
    _ ≤ (pairProduct z) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) := ENNReal.rpow_le_rpow hp (by positivity)
    _ ≤ nthDiameter F n := by rw [pairProduct_eq, nthDiameter]; exact le_iSup_of_le z (le_iSup (fun _ : ∀ i, z i ∈ F => _) hz)
  exact h1.trans (le_iSup_of_le n (le_iSup (fun _ : n ≥ m => nthDiameter F n) (le_max_left m 2)))

private lemma diameter_scale {F : Set ℂ} {t : ℝ} (ht : 0 < t) :
    transfiniteDiameter ((fun z : ℂ => (t : ℂ) * z) '' F) = ENNReal.ofReal t * transfiniteDiameter F := by
  classical
  let T := ENNReal.ofReal t; let G := (fun z : ℂ => (t : ℂ) * z) '' F
  have hp (n : ℕ) (z : Fin n → ℂ) : pairProduct (fun i => (t : ℂ) * z i) = T ^ (n.choose 2) * pairProduct z := by
    have he (x y : ℂ) : edist ((t : ℂ) * x) ((t : ℂ) * y) = T * edist x y := by
      simp only [edist_dist, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, T, ENNReal.ofReal_mul ht.le]
    simp only [pairProduct, he, Finset.prod_mul_distrib, prod_const, card_pairSet]
  have hnd (n : ℕ) (hn : 2 ≤ n) : nthDiameter G n = T * nthDiameter F n := by
    have hc : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hn
    have he (z : Fin n → ℂ) : pairProduct (fun i => (t : ℂ) * z i) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) =
        T * pairProduct z ^ (1 / ((n.choose 2 : ℕ) : ℝ)) := by
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast T,
        ← ENNReal.rpow_mul, mul_one_div_cancel hc.ne', ENNReal.rpow_one]
    simp only [nthDiameter, ← pairProduct_eq, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun w => iSup_le fun hw => ?_) (iSup_le fun z => iSup_le fun hz => ?_)
    · choose z hz hzw using hw
      rw [show w = fun i => (t : ℂ) * z i from funext fun i => (hzw i).symm, he]
      exact le_iSup_of_le z (le_iSup (fun _ : ∀ i, z i ∈ F => _) hz)
    · rw [← he]; exact le_iSup_of_le (fun i => (t : ℂ) * z i) (le_iSup (fun _ : ∀ i, (t : ℂ) * z i ∈ G => _) fun i => ⟨z i, hz i, rfl⟩)
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hTtop : T ≠ ⊤ := ENNReal.ofReal_ne_top
  change transfiniteDiameter G = T * transfiniteDiameter F
  rw [transfiniteDiameter, transfiniteDiameter, Filter.limsup_congr ((eventually_ge_atTop 2).mono hnd)]
  simp only [limsup_eq_iInf_iSup_of_nat, ENNReal.mul_iInf_of_ne hT0 hTtop, ENNReal.mul_iSup]

-- Polynomials and components

private noncomputable def rootProduct {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : ℂ[X] := C c * ∏ i, (X - C (a i))

private lemma rootProduct_eval {n : ℕ} (a : Fin n → ℂ) (c z : ℂ) :
    (rootProduct a c).eval z = c * ∏ i, (z - a i) := by simp [rootProduct, eval_prod]

private lemma rootProduct_zero_iff {n : ℕ} (a : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (rootProduct a c).eval z = 0 ↔ ∃ i, a i = z := by
  simp only [rootProduct_eval, mul_eq_zero, hc, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

private lemma norm_not_local_min {p : ℂ[X]} (hp : p.natDegree ≠ 0) {z : ℂ} (hz : p.eval z ≠ 0) :
    ¬ IsLocalMin (fun w => ‖p.eval w‖) z := by
  intro hm
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hm
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * p.eval z) (𝓝[<] 1) (𝓝 (p.eval z)) := by
    simpa using ((show Continuous (fun t : ℝ => (t : ℂ) * p.eval z) by fun_prop).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h01 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht₁, w, hw, heq⟩ := (h01.and (ht.eventually (((p.isOpenQuotientMap_eval hp).isOpenMap V hVo).mem_nhds ⟨z, hzV, rfl⟩))).exists
  have hmin : ‖p.eval z‖ ≤ ‖p.eval w‖ := hV hw
  rw [show p.eval w = (t : ℂ) * p.eval z from heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁.1.le] at hmin
  nlinarith [norm_pos_iff.mpr hz, ht₁.2]

private lemma component_closure_inside {S : Set ℂ} (hS : IsOpen S) {z y : ℂ}
    (hy : y ∈ closure (connectedComponentIn S z)) (hyS : y ∈ S) : y ∈ connectedComponentIn S z := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hS y hyS
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp hy r hr
  rw [connectedComponentIn_eq hw]
  exact (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball.mpr (by rwa [dist_comm])) hb (mem_ball_self hr)

private lemma rootProduct_component_root {n : ℕ} {a : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0) (hn : n ≠ 0)
    {z : ℂ} (hz : z ∈ strictSublevelSet (rootProduct a c) 1) :
    ∃ i, a i ∈ connectedComponentIn (strictSublevelSet (rootProduct a c) 1) z := by
  let p := rootProduct a c; let S := strictSublevelSet p 1; let U := connectedComponentIn S z
  have hS : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have hbd : Bornology.IsBounded S := by
    let M : ℝ := ∑ i, ‖a i‖; let R := max (‖c‖⁻¹) 1
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := M + R)).subset fun w hw => mem_closedBall_zero_iff.mpr ?_
    by_contra! h
    have hf (i : Fin n) : R ≤ ‖w - a i‖ := by
      have := norm_add_le (w - a i) (a i); rw [sub_add_cancel] at this
      linarith [Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)]
    have hprod : R ≤ ∏ i, ‖w - a i‖ := (pow_one R).symm.trans_le ((pow_le_pow_right₀ (le_max_right _ _) (by omega : 1 ≤ n)).trans
      (by simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ => R) (fun _ _ => zero_le_one.trans (le_max_right _ _)) (fun i _ => hf i)))
    change ‖p.eval w‖ < 1 at hw; rw [rootProduct_eval, norm_mul, norm_prod] at hw
    linarith [(inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hc)).mp ((le_max_left _ _).trans hprod)]
  have hK : IsCompact (closure U) := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (hbd.subset (connectedComponentIn_subset _ _)).closure⟩
  obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn ⟨z, subset_closure (mem_connectedComponentIn hz)⟩ p.continuous.norm.continuousOn
  have hwS : w ∈ S := by change ‖p.eval w‖ < 1; exact lt_of_le_of_lt (hm (subset_closure (mem_connectedComponentIn hz))) hz
  have hwU : w ∈ U := component_closure_inside hS hw hwS
  have h0 : p.eval w = 0 := by
    by_contra hne
    exact norm_not_local_min (by simpa [p, rootProduct, natDegree_C_mul hc] using hn) hne
      (hm.localize.isLocalMin (mem_of_superset (hS.connectedComponentIn.mem_nhds hwU) subset_closure))
  obtain ⟨i, rfl⟩ := (rootProduct_zero_iff a hc w).mp h0
  exact ⟨i, hwU⟩

private lemma full_component_unique {n : ℕ} {a : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0) (hn : n ≠ 0)
    (hfull : numComponents (rootProduct a c) = n) {z : ℂ} (hz : z ∈ strictSublevelSet (rootProduct a c) 1) :
    ∃ i, ∀ j, a j ∈ connectedComponentIn (strictSublevelSet (rootProduct a c) 1) z ↔ j = i := by
  have hrange : componentsIn (strictSublevelSet (rootProduct a c) 1) =
      range fun i => connectedComponentIn (strictSublevelSet (rootProduct a c) 1) (a i) := by
    ext U; constructor
    · rintro ⟨w, hw, rfl⟩; obtain ⟨i, hi⟩ := rootProduct_component_root hc hn hw; exact ⟨i, (connectedComponentIn_eq hi).symm⟩
    · rintro ⟨i, rfl⟩; refine ⟨a i, ?_, rfl⟩
      change ‖(rootProduct a c).eval (a i)‖ < 1; simp [(rootProduct_zero_iff a hc (a i)).mpr ⟨i, rfl⟩]
  have hinj : Function.Injective fun i => connectedComponentIn (strictSublevelSet (rootProduct a c) 1) (a i) := by
    rw [numComponents, hrange, ← image_univ] at hfull
    exact injOn_univ.mp (Set.injOn_of_ncard_image_eq (hfull.trans (by simp)))
  obtain ⟨i, hi⟩ := rootProduct_component_root hc hn hz
  exact ⟨i, fun j => ⟨fun hj => hinj ((connectedComponentIn_eq hj).symm.trans (connectedComponentIn_eq hi)), by rintro rfl; exact hi⟩⟩

private lemma monic_rootProduct_repr {p : ℂ[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ a : Fin n → ℂ, p = rootProduct a 1 ∧ ∀ i, a i ∈ p.roots := by
  classical
  let l := p.roots.toList
  have hlen : l.length = n := by rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
  let a : Fin n → ℂ := fun i => l[Fin.cast hlen.symm i]
  refine ⟨a, ?_, fun i => by rw [← Multiset.mem_toList]; exact List.get_mem _ _⟩
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp]; simp only [rootProduct, map_one, one_mul]
  rw [show (p.roots.map fun x => X - C x).prod = (l.map fun x => X - C x).prod by simp [l],
    ← Fin.prod_univ_fun_getElem, ← (Fin.castOrderIso hlen.symm).toEquiv.prod_comp]; rfl

-- Two-circle Mobius model

private noncomputable def mapA (t : ℝ) (w : ℂ) : ℂ := (t : ℂ) / (1 - w)
private noncomputable def mapB (t : ℝ) (w : ℂ) : ℂ := (t : ℂ) - mapA t w
private noncomputable def circlePair (t r s : ℝ) : Set ℂ := mapA t '' sphere 0 r ∪ mapB t '' sphere 0 s
private noncomputable def circleCenter (t r : ℝ) : ℂ := ((t / (1 - r ^ 2) : ℝ) : ℂ)
private noncomputable def circleRadius (t r : ℝ) : ℝ := t / (1 - r ^ 2) * r

private lemma den_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ‖1 - w‖ :=
  norm_pos_iff.mpr fun h => by have := (sub_eq_zero.mp h).symm; simp [this] at hw

private lemma norm_one_sub_ge (w : ℂ) : 1 - ‖w‖ ≤ ‖1 - w‖ := by
  simpa only [sub_add_cancel, norm_one, sub_le_iff_le_add] using norm_add_le (1 - w) w

private lemma mapA_analytic (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ (mapA t) w := by
  unfold mapA; fun_prop (disch := exact norm_ne_zero_iff.mp (den_pos hw).ne')

private lemma circlePair_compact (t : ℝ) {r s : ℝ} (hr : r < 1) (hs : s < 1) : IsCompact (circlePair t r s) :=
  ((isCompact_sphere 0 r).image_of_continuousOn fun _ hw =>
    (mapA_analytic t ((mem_sphere_zero_iff_norm.mp hw).trans_lt hr)).continuousAt.continuousWithinAt).union
  ((isCompact_sphere 0 s).image_of_continuousOn fun _ hw =>
    (analyticAt_const.sub (mapA_analytic t ((mem_sphere_zero_iff_norm.mp hw).trans_lt hs))).continuousAt.continuousWithinAt)

private lemma dist_mapA_center {t r : ℝ} (ht : 0 < t) (hr' : r < 1) {w : ℂ} (hw : ‖w‖ < 1) (hr0 : 0 ≤ r) :
    ‖mapA t w - circleCenter t r‖ = (t / (1 - r ^ 2)) * (‖w - (r ^ 2 : ℝ)‖ / ‖1 - w‖) := by
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  have hdc : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd.ne'
  have h1 := norm_ne_zero_iff.mp (den_pos hw).ne'
  have he : mapA t w - circleCenter t r = circleCenter t r * ((w - (r ^ 2 : ℝ)) / (1 - w)) := by
    unfold mapA circleCenter; push_cast; field_simp; ring
  rw [he, norm_mul, norm_div, circleCenter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma mapA_boundary {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r < 1) {w : ℂ} (hw : ‖w‖ = r) :
    ‖mapA t w - circleCenter t r‖ = circleRadius t r := by
  have hn : ‖w - (r ^ 2 : ℝ)‖ = r * ‖1 - w‖ := by
    have h : w - (r ^ 2 : ℝ) = w * (1 - conj w) := by rw [mul_sub, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    rw [h, norm_mul, hw, ← Complex.norm_conj (1 - w)]; simp
  rw [dist_mapA_center ht hr' (hw.trans_lt hr') hr.le, hn, mul_div_cancel_right₀ _ (den_pos (hw.trans_lt hr')).ne', circleRadius]

private lemma mapA_core {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1 / 100) {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    ‖mapA t w - circleCenter t r‖ ≤ (3 / 4) * circleRadius t r := by
  have hw' : ‖w‖ < 1 := by linarith
  rw [dist_mapA_center ht (by linarith) hw' hr.le, circleRadius, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (den_pos hw')).mpr ?_) (div_nonneg ht.le (by nlinarith))
  have he : ‖w - (r ^ 2 : ℝ)‖ ≤ r / 2 + r ^ 2 := by
    have h := norm_sub_le w ((r ^ 2 : ℝ) : ℂ); rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h; linarith
  have h₁ := mul_le_mul_of_nonneg_left (show 1 - r / 2 ≤ ‖1 - w‖ by linarith [norm_one_sub_ge w]) (show 0 ≤ (3 / 4 : ℝ) * r by positivity)
  nlinarith [mul_nonneg hr.le (show 0 ≤ 1 / 100 - r by linarith)]

private lemma mapA_close {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖mapA t w - (t : ℂ)‖ ≤ 2 * t * ‖w‖ := by
  have h' : ‖w‖ < 1 := by linarith
  have hd := norm_ne_zero_iff.mp (den_pos h').ne'
  have he : mapA t w - (t : ℂ) = (t : ℂ) * w / (1 - w) := by unfold mapA; field_simp; ring
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ (den_pos h')]
  nlinarith [mul_nonneg (show 0 ≤ t * ‖w‖ by positivity) (show 0 ≤ ‖1 - w‖ - 1 / 2 by linarith [norm_one_sub_ge w])]

private lemma foreign_far_A {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000)
    {w : ℂ} (hw : ‖w‖ = s) : 1001 * circleRadius t r ≤ ‖mapB t w - circleCenter t r‖ := by
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  have hR : circleRadius t r ≤ 2 * t * r := by
    unfold circleRadius; gcongr; rw [div_le_iff₀ hd]; nlinarith [mul_nonneg ht.le (show 0 ≤ (1 - r ^ 2) - 1 / 2 by nlinarith)]
  have hc : ‖circleCenter t r - (t : ℂ)‖ ≤ 2 * t * r := by
    refine le_trans ?_ hR
    rw [circleCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, circleRadius,
      show t / (1 - r ^ 2) - t = t / (1 - r ^ 2) * r ^ 2 by field_simp; ring, abs_of_nonneg (by positivity)]
    gcongr; nlinarith
  have hb : ‖mapB t w‖ ≤ 2 * t * s := by
    rw [mapB, norm_sub_rev]; simpa [hw] using mapA_close ht (w := w) (by rw [hw]; linarith)
  have h1 := norm_add_le ((t : ℂ) - circleCenter t r) (circleCenter t r)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_sub_rev (t : ℂ)] at h1
  have h2 := norm_add_le (circleCenter t r - mapB t w) (mapB t w)
  rw [sub_add_cancel, norm_sub_rev (circleCenter t r)] at h2
  linarith [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 2 * t), mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2 * t)]

private lemma mapA_sub_mapA_norm {t : ℝ} (ht : 0 < t) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖mapA t z - mapA t w‖ = t * ‖z - w‖ / (‖1 - z‖ * ‖1 - w‖) := by
  have h1 := norm_ne_zero_iff.mp (den_pos hz).ne'; have h2 := norm_ne_zero_iff.mp (den_pos hw).ne'
  rw [show mapA t z - mapA t w = (t : ℂ) * (z - w) / ((1 - z) * (1 - w)) by unfold mapA; field_simp; ring,
    norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]

private lemma mapB_sub_mapA_norm {t : ℝ} (ht : 0 < t) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖mapB t z - mapA t w‖ = t * ‖1 - z * w‖ / (‖1 - z‖ * ‖1 - w‖) := by
  have h1 := norm_ne_zero_iff.mp (den_pos hz).ne'; have h2 := norm_ne_zero_iff.mp (den_pos hw).ne'
  rw [show mapB t z - mapA t w = -(t : ℂ) * (1 - z * w) / ((1 - z) * (1 - w)) by unfold mapB mapA; field_simp; ring,
    norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]

private lemma circlePair_upper_one {r s : ℝ} (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000) :
    transfiniteDiameter (circlePair 1 r s) ≤ ENNReal.ofReal (1 / 2) := by
  classical
  let A := mapA 1 '' sphere (0 : ℂ) r; let B := mapB 1 '' sphere (0 : ℂ) s
  have hA {x : ℂ} (hx : x ∈ A) : dist x 1 ≤ 2 * r := by
    rcases hx with ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
    simpa [dist_eq_norm, hw] using mapA_close zero_lt_one (w := w) (by rw [hw]; linarith)
  have hB {x : ℂ} (hx : x ∈ B) : dist x 0 ≤ 2 * s := by
    rcases hx with ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
    simpa [dist_zero_right, mapB, norm_sub_rev, hw] using mapA_close zero_lt_one (w := w) (by rw [hw]; linarith)
  have ha {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : dist x y ≤ 1 / 8192 := by
    have := dist_triangle x 1 y; rw [dist_comm 1 y] at this; linarith [hA hx, hA hy]
  have hb {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) : dist x y ≤ 1 / 8192 := by
    have := dist_triangle x 0 y; rw [dist_comm 0 y] at this; linarith [hB hx, hB hy]
  have hab {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B) : dist x y ≤ 2 := by
    have := dist_triangle4 x 1 0 y
    rw [dist_comm 0 y, show dist (1 : ℂ) 0 = 1 by simp] at this; linarith [hA hx, hB hy]
  rw [transfiniteDiameter, limsup_eq_iInf_iSup_of_nat]
  refine iInf_le_of_le 4 (iSup_le fun n => iSup_le fun hn => iSup_le fun z => iSup_le fun hz => ?_)
  have hc : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  rw [← pairProduct_eq]
  suffices hp : pairProduct z ≤ ENNReal.ofReal (1 / 2) ^ (n.choose 2) by
    refine (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hc.ne', ENNReal.rpow_one]
  let S := Finset.univ.filter fun i => z i ∈ A
  let u := (pairSet n).filter fun ij => ij.1 ∈ S ↔ ij.2 ∈ S
  have hu : u ⊆ pairSet n := filter_subset _ _
  have hcounts : u.card = S.card.choose 2 + (n - S.card).choose 2 := by
    have he : u = (S ×ˢ S).filter (fun ij => ij.1 < ij.2) ∪ (Sᶜ ×ˢ Sᶜ).filter (fun ij => ij.1 < ij.2) := by
      ext ⟨i, j⟩; simp only [u, pairSet, mem_filter, Finset.mem_union, mem_product, Finset.mem_compl, Finset.mem_univ, true_and]; tauto
    have hd : Disjoint ((S ×ˢ S).filter fun ij => ij.1 < ij.2) ((Sᶜ ×ˢ Sᶜ).filter fun ij => ij.1 < ij.2) :=
      Finset.disjoint_left.mpr fun _ hi hq => (mem_compl.mp (mem_product.mp (mem_filter.mp hq).1).1) (mem_product.mp (mem_filter.mp hi).1).1
    rw [he, card_union_of_disjoint hd, card_lt_pairs, card_lt_pairs, card_compl, Fintype.card_fin]
  have hlarge : n.choose 2 ≤ 5 * u.card := by
    rw [hcounts]
    have hs : S.card ≤ n := by simpa using card_le_univ S
    have : (n.choose 2 : ℝ) ≤ 5 * ((S.card.choose 2 : ℝ) + ((n - S.card).choose 2 : ℝ)) := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hs]
      have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg ((n : ℝ) - 2 * S.card), mul_nonneg (sub_nonneg.mpr hnr) (show (0 : ℝ) ≤ n by positivity)]
    exact_mod_cast this
  have hfac (ij : Fin n × Fin n) (_ : ij ∈ pairSet n) :
      edist (z ij.1) (z ij.2) ≤ (if ij ∈ u then (1 / 4096 : ℝ≥0∞) else 4) * ENNReal.ofReal (1 / 2) := by
    split_ifs with hh
    · have hh' := (mem_filter.mp hh).2
      have hd : dist (z ij.1) (z ij.2) ≤ 1 / 8192 := by
        by_cases h1 : z ij.1 ∈ A
        · exact ha h1 (by simpa only [S, mem_filter, Finset.mem_univ, true_and] using hh'.mp (by simp [S, h1]))
        · refine hb ((hz _).resolve_left h1) ((hz _).resolve_left ?_)
          simpa only [S, mem_filter, Finset.mem_univ, true_and] using mt hh'.mpr (show ij.1 ∉ S by simp [S, h1])
      rw [edist_dist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4096),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hd : dist (z ij.1) (z ij.2) ≤ 2 := by
        rcases hz ij.1 with h1 | h1 <;> rcases hz ij.2 with h2 | h2
        · linarith [ha h1 h2]
        · exact hab h1 h2
        · rw [dist_comm]; exact hab h2 h1
        · linarith [hb h1 h2]
      rw [edist_dist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (Finset.prod_le_prod' hfac).trans ?_
  rw [Finset.prod_mul_distrib, prod_const, card_pairSet]
  suffices hh : (∏ ij ∈ pairSet n, if ij ∈ u then (1 / 4096 : ℝ≥0∞) else 4) ≤ 1 by
    simpa only [one_mul] using mul_le_mul' hh le_rfl
  rw [← prod_sdiff hu,
    prod_congr rfl (fun _ hx => if_neg (mem_sdiff.mp hx).2), prod_congr rfl (fun _ hx => if_pos hx),
    prod_const, prod_const, card_sdiff_of_subset hu, card_pairSet]
  refine (mul_le_mul' (pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by omega : n.choose 2 - u.card ≤ 6 * u.card)) le_rfl).trans_eq ?_
  rw [pow_mul, ← mul_pow, show (4 : ℝ≥0∞) ^ (6 : ℕ) * (1 / 4096) = 1 by norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

-- Interior log-modulus lower bound

private lemma log_rootProduct {n : ℕ} (a : Fin n → ℂ) {c x : ℂ} (hc : c ≠ 0) (hx : ∀ i, x ≠ a i) :
    Real.log ‖(rootProduct a c).eval x‖ = Real.log ‖c‖ + ∑ i, Real.log ‖x - a i‖ := by
  rw [rootProduct_eval, norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr hc), Real.log_prod]
  · exact fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i))

private lemma log_lower_inside_cluster {n : ℕ} (hn : 100 ≤ n) (a : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0)
    (I : Finset (Fin n)) (hI : (n : ℝ) / 10 ≤ I.card)
    (hnear : ∀ i ∈ I, ‖a i‖ = 1) (hfar : ∀ i ∉ I, 1001 ≤ ‖a i‖)
    (hfull : numComponents (rootProduct a c) = n) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    -(4000 : ℝ) / n ≤ Real.log ‖(rootProduct a c).eval z‖ := by
  classical
  let p := rootProduct a c; let S := strictSublevelSet p 1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha (i : Fin n) : 1 ≤ ‖a i‖ := if hi : i ∈ I then (hnear i hi).symm.le else by linarith [hfar i hi]
  by_cases hzS : z ∈ S
  · obtain ⟨i, hi⟩ := full_component_unique hc hn0 hfull hzS
    let U := connectedComponentIn S z; let K := closure U ∩ closedBall (0 : ℂ) 1
    let δ : ℝ := 1000 / (n : ℝ); have hδ : 0 < δ := by positivity
    let b : Fin n → ℂ := Function.update a i (((1 + δ : ℝ) : ℂ) * a i)
    let g := rootProduct b c
    have hS : IsOpen S := isOpen_lt p.continuous.norm continuous_const
    have hbi : b i = ((1 + δ : ℝ) : ℂ) * a i := Function.update_self ..
    have hbj (j : Fin n) (hj : j ≠ i) : b j = a j := Function.update_of_ne hj ..
    have hbB : 1 + δ ≤ ‖b i‖ := by
      rw [hbi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact le_mul_of_one_le_right (by positivity) (ha i)
    have hroot (w : ℂ) (hw : w ∈ K) (j : Fin n) : w ≠ b j := by
      intro hwj; by_cases hj : j = i
      · subst j; have := mem_closedBall_zero_iff.mp hw.2; rw [hwj] at this; linarith
      · rw [hbj j hj] at hwj
        have hws : w ∈ S := by change ‖p.eval w‖ < 1; rw [(rootProduct_zero_iff a hc w).mpr ⟨j, hwj.symm⟩, norm_zero]; norm_num
        have hwu := component_closure_inside hS hw.1 hws; rw [hwj] at hwu; exact hj ((hi j).mp hwu)
    have hg0 (w : ℂ) (hw : w ∈ K) : g.eval w ≠ 0 := by
      rw [ne_eq, rootProduct_zero_iff b hc]; exact fun ⟨j, hj⟩ => hroot w hw j hj.symm
    have hprod (w : ℂ) : ‖p.eval w‖ = ‖w - a i‖ * (‖c‖ * ∏ j ∈ univ.erase i, ‖w - a j‖) ∧
        ‖g.eval w‖ = ‖w - b i‖ * (‖c‖ * ∏ j ∈ univ.erase i, ‖w - a j‖) := by
      simp only [p, g, rootProduct_eval, norm_mul, norm_prod]
      exact ⟨by rw [← Finset.mul_prod_erase univ (fun j => ‖w - a j‖) (mem_univ i)]; ring,
        by rw [← Finset.mul_prod_erase univ (fun j => ‖w - b j‖) (mem_univ i),
          Finset.prod_congr rfl fun j hj => by rw [hbj j (mem_erase.mp hj).1]]; ring⟩
    have hzK : z ∈ K := ⟨subset_closure (mem_connectedComponentIn hzS), mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hmin : ∀ w ∈ K, 1 ≤ ‖g.eval w‖ := by
      obtain ⟨w, hw, hm⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_left isClosed_closure).exists_isMinOn ⟨z, hzK⟩ g.continuous.norm.continuousOn
      suffices hh : 1 ≤ ‖g.eval w‖ from fun _ hx => hh.trans (hm hx)
      by_contra! hl
      have hwB := mem_closedBall_zero_iff.mp hw.2
      have hshift : ‖w - a i‖ ≤ ‖w - b i‖ := by
        rw [hbi]
        have hd : (w * conj (a i)).re ≤ ‖a i‖ ^ 2 := by
          have := (Complex.re_le_norm (w * conj (a i))).trans_eq (by rw [norm_mul, Complex.norm_conj])
          nlinarith [mul_nonneg (sub_nonneg.mpr hwB) (norm_nonneg (a i)), mul_nonneg (sub_nonneg.mpr (ha i)) (norm_nonneg (a i))]
        have he : ‖w - ((1 + δ : ℝ) : ℂ) * a i‖ ^ 2 - ‖w - a i‖ ^ 2 = δ * (2 * (‖a i‖ ^ 2 - (w * conj (a i)).re) + δ * ‖a i‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_sub,
            Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (a i),
            show conj (((1 + δ : ℝ) : ℂ) * a i) = ((1 + δ : ℝ) : ℂ) * conj (a i) by simp, ← mul_left_comm]
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hpos : 0 ≤ δ * (2 * (‖a i‖ ^ 2 - (w * conj (a i)).re) + δ * ‖a i‖ ^ 2) :=
          mul_nonneg hδ.le (add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hd)) (by positivity))
        nlinarith [norm_nonneg (w - a i), norm_nonneg (w - ((1 + δ : ℝ) : ℂ) * a i)]
      have hwU : w ∈ U := component_closure_inside hS hw.1 (((hprod w).1.symm ▸ (hprod w).2.symm ▸
        mul_le_mul_of_nonneg_right hshift (by positivity) : ‖p.eval w‖ ≤ ‖g.eval w‖).trans_lt hl)
      by_cases hbnd : ‖w‖ < 1
      · exact norm_not_local_min (by simp [g, rootProduct, natDegree_C_mul hc, hn0]) (hg0 w hw) (hm.localize.isLocalMin
          (mem_of_superset (inter_mem (hS.connectedComponentIn.mem_nhds hwU) (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hbnd)))
            fun _ hx => ⟨subset_closure hx.1, ball_subset_closedBall hx.2⟩))
      have hws : ‖w‖ = 1 := le_antisymm hwB (le_of_not_gt hbnd)
      let inw : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * w
      have ht : Tendsto inw (𝓝[>] 0) (𝓝 w) := by
        simpa [inw] using ((show Continuous inw by unfold inw; fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, t < ‖w - b j‖ ^ 2 / 2 := Filter.eventually_all.mpr fun j =>
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr (hroot w hw j))]))
      have htev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
      obtain ⟨t, ht01, htU, ht'⟩ := (htev.and ((ht.eventually (hS.connectedComponentIn.mem_nhds hwU)).and hsmall)).exists
      have htK : inw t ∈ K := ⟨subset_closure htU, by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht01.2]), hws, mul_one]; linarith [ht01.1]⟩
      let d := fun j => Real.log ‖inw t - b j‖ - Real.log ‖w - b j‖
      have hdne (j : Fin n) : d j ≤ t / ‖w - b j‖ := by
        have hp : 0 < ‖w - b j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hroot w hw j))
        have hp' : 0 < ‖inw t - b j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hroot _ htK j))
        dsimp only [d]; rw [← Real.log_div hp'.ne' hp.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans ?_
        have h1 := norm_add_le (inw t - w) (w - b j)
        rw [sub_add_sub_cancel, show inw t - w = -(t : ℂ) * w by simp [inw]; ring, norm_mul, norm_neg, hws, mul_one,
          Complex.norm_real, Real.norm_of_nonneg ht01.1.le] at h1
        rwa [sub_le_iff_le_add, ← div_self hp.ne', ← add_div, div_le_div_iff_of_pos_right hp]
      have hdi : d i ≤ t / δ := (hdne i).trans (div_le_div_of_nonneg_left ht01.1.le hδ (by
        have := norm_add_le (b i - w) w; rw [sub_add_cancel, norm_sub_rev, hws] at this; linarith))
      let A := I.erase i; let B := Finset.univ \ insert i A
      have hA : (∑ j ∈ A, d j) ≤ (A.card : ℝ) * (-t / 4) := by
        rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
        have hj' := mem_erase.mp hj
        have hbj1 : ‖b j‖ = 1 := by rw [hbj j hj'.1]; exact hnear j hj'.2
        have hp : 0 < ‖w - b j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hroot w hw j))
        have hp' : 0 < ‖inw t - b j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hroot _ htK j))
        have hs : ‖inw t - b j‖ ^ 2 = (1 - t) * ‖w - b j‖ ^ 2 + t ^ 2 := by
          dsimp [inw]; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_sub,
            Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq w, Complex.normSq_eq_norm_sq (b j), hws, hbj1, one_pow]
          push_cast; rw [mul_assoc]; simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
            Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hsq : ‖inw t - b j‖ ^ 2 / ‖w - b j‖ ^ 2 ≤ 1 - t / 2 := by
          rw [div_le_iff₀ (by positivity), hs]; nlinarith [mul_nonneg ht01.1.le (sub_nonneg.mpr (ht' j).le)]
        have hlog := Real.log_le_sub_one_of_pos (show 0 < ‖inw t - b j‖ ^ 2 / ‖w - b j‖ ^ 2 by positivity)
        rw [Real.log_div (pow_ne_zero _ hp'.ne') (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow] at hlog; linarith
      have hB : (∑ j ∈ B, d j) ≤ (B.card : ℝ) * (t / 1000) := by
        rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
        have hh := mem_sdiff.mp hj
        have hj' : j ≠ i := fun he => hh.2 (he ▸ mem_insert_self i A)
        have hj'' : j ∉ I := fun he => hh.2 (mem_insert_of_mem (mem_erase.mpr ⟨hj', he⟩))
        refine (hdne j).trans (div_le_div_of_nonneg_left ht01.1.le (by norm_num) ?_)
        have := norm_add_le (b j - w) w; rw [sub_add_cancel, norm_sub_rev, hws] at this; rw [hbj j hj'] at this ⊢; linarith [hfar j hj'']
      have hadd : (∑ j, d j) = d i + (∑ j ∈ A, d j) + ∑ j ∈ B, d j := by
        rw [← Finset.sum_sdiff (subset_univ (insert i A)), Finset.sum_insert (by simp [A])]; ring
      have hBc : (B.card : ℝ) ≤ n := by exact_mod_cast (by simpa using B.card_le_univ : B.card ≤ n)
      have hcr : (A.card : ℝ) + 1 ≥ (I.card : ℝ) := by
        have : A.card + 1 ≥ I.card := by
          by_cases h' : i ∈ I
          · dsimp [A]; rw [card_erase_of_mem h']; have := card_pos.mpr ⟨i, h'⟩; omega
          · dsimp [A]; rw [erase_eq_of_notMem h']; omega
        exact_mod_cast this
      have hnr : (100 : ℝ) ≤ n := by exact_mod_cast hn
      have hneg : -(t / 4) * (A.card : ℝ) + (t / 1000) * n + t / δ < 0 := by
        rw [show t / δ = t * n / 1000 by dsimp [δ]; field_simp]
        nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) / 20 ≤ A.card by linarith) ht01.1.le, mul_pos ht01.1 hnpos]
      have hlogs : Real.log ‖g.eval (inw t)‖ < Real.log ‖g.eval w‖ := by
        have hsum : (∑ j, d j) < 0 := by linarith [mul_le_mul_of_nonneg_right hBc (div_nonneg ht01.1.le (by norm_num : (0 : ℝ) ≤ 1000))]
        rw [log_rootProduct b hc (hroot _ htK), log_rootProduct b hc (hroot _ hw)]
        dsimp [d] at hsum; rw [Finset.sum_sub_distrib] at hsum; linarith
      exact not_lt_of_ge (Real.log_le_log (norm_pos_iff.mpr (hg0 w hw)) (hm htK)) hlogs
    have hpz : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (by rw [ne_eq, rootProduct_zero_iff a hc]; rintro ⟨j, hj⟩; linarith [ha j, hj ▸ hz])
    have hshiftz : ‖z - b i‖ ≤ (1 + 4 * δ) * ‖z - a i‖ := by
      rw [hbi]
      have h1 := norm_add_le (z - a i) (-((δ : ℂ) * a i))
      rw [show z - a i + -((δ : ℂ) * a i) = z - ((1 + δ : ℝ) : ℂ) * a i by push_cast; ring, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h1
      have h2 := norm_add_le (a i - z) z; rw [sub_add_cancel, norm_sub_rev] at h2
      nlinarith [mul_le_mul_of_nonneg_left (show ‖a i‖ ≤ 4 * ‖z - a i‖ by linarith [ha i]) hδ.le]
    have hle : ‖g.eval z‖ ≤ (1 + 4 * δ) * ‖p.eval z‖ := by
      rw [(hprod z).2, (hprod z).1]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hshiftz (mul_nonneg (norm_nonneg c) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hlog := Real.log_le_log zero_lt_one ((hmin z hzK).trans hle)
    rw [Real.log_one, Real.log_mul (by positivity) hpz.ne'] at hlog
    have hlog' := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * δ by positivity)
    change -(4000 : ℝ) / n ≤ Real.log ‖p.eval z‖; rw [neg_div]
    linarith [show 4 * δ = 4000 / (n : ℝ) by dsimp [δ]; ring]
  · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg n)).trans (Real.log_nonneg (le_of_not_gt hzS))

private lemma numComponents_homeo {p q : ℂ[X]} (e : ℂ ≃ₜ ℂ) (h : ∀ w, ‖q.eval w‖ = ‖p.eval (e w)‖) :
    numComponents q = numComponents p := by
  let U := strictSublevelSet q 1; let V := strictSublevelSet p 1
  have he : e '' U = V := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; change ‖p.eval (e w)‖ < 1; rwa [← h]
    · intro hx; exact ⟨e.symm x, show ‖q.eval (e.symm x)‖ < 1 by rw [h, e.apply_symm_apply]; exact hx, e.apply_symm_apply x⟩
  have hc : componentsIn V = (fun s : Set ℂ => e '' s) '' componentsIn U := by
    rw [← he]; ext W; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩, e.image_connectedComponentIn hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, mem_image_of_mem e hx, e.image_connectedComponentIn hx⟩
  change (componentsIn U).ncard = (componentsIn V).ncard
  rw [hc, Set.ncard_image_of_injective _ e.injective.image_injective]

private lemma log_lower_inside_affine {n : ℕ} (hn : 100 ≤ n) (a : Fin n → ℂ)
    (I : Finset (Fin n)) (hI : (n : ℝ) / 10 ≤ I.card) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hnear : ∀ i ∈ I, ‖a i - c‖ = R) (hfar : ∀ i ∉ I, 1001 * R ≤ ‖a i - c‖)
    (hfull : numComponents (rootProduct a 1) = n) {z : ℂ} (hz : ‖z - c‖ ≤ (3 / 4) * R) :
    -(4000 : ℝ) / n ≤ Real.log ‖(rootProduct a 1).eval z‖ := by
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let e := (Homeomorph.mulLeft₀ (R : ℂ) hr).trans (Homeomorph.addLeft c)
  let b := fun i => (a i - c) / (R : ℂ); let d : ℂ := (R : ℂ) ^ n
  have hEval (w : ℂ) : (rootProduct b d).eval w = (rootProduct a 1).eval (e w) := by
    rw [rootProduct_eval, rootProduct_eval, one_mul, show d = ∏ _ : Fin n, (R : ℂ) by simp [d], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by dsimp [b, e]; field_simp; ring
  have hnorm (i : Fin n) : ‖b i‖ = ‖a i - c‖ / R := by simp [b, Complex.norm_real, abs_of_pos hR]
  have he' : e ((z - c) / (R : ℂ)) = z := by dsimp [e]; field_simp; ring
  have hfull' := (numComponents_homeo e fun w => congrArg norm (hEval w)).trans hfull
  have hd : d ≠ 0 := pow_ne_zero _ hr
  simpa only [hEval, he'] using log_lower_inside_cluster hn b hd I hI
    (fun i hi => by rw [hnorm, hnear i hi, div_self hR.ne'])
    (fun i hi => by rw [hnorm, le_div_iff₀ hR]; exact hfar i hi) hfull' (z := (z - c) / (R : ℂ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; exact hz)

-- Circle coordinates, reflection symmetry, and log profiles

private structure CircleCoords {n : ℕ} (t r s : ℝ) (a : Fin n → ℂ) where
  left : Finset (Fin n)
  coord : Fin n → ℂ
  norm_left : ∀ i ∈ left, ‖coord i‖ = r
  norm_right : ∀ i ∉ left, ‖coord i‖ = s
  root_left : ∀ i ∈ left, a i = mapA t (coord i)
  root_right : ∀ i ∉ left, a i = mapB t (coord i)

private lemma CircleCoords.exists_of_mem {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (h : ∀ i, a i ∈ circlePair t r s) :
    Nonempty (CircleCoords t r s a) := by
  classical
  let I := Finset.univ.filter fun i => a i ∈ mapA t '' sphere (0 : ℂ) r
  have hu (i : Fin n) : ∃ u : ℂ, if i ∈ I then ‖u‖ = r ∧ a i = mapA t u else ‖u‖ = s ∧ a i = mapB t u := by
    by_cases hi : i ∈ I
    · obtain ⟨u, hu, he⟩ := (mem_filter.mp hi).2; exact ⟨u, by simpa [hi] using ⟨mem_sphere_zero_iff_norm.mp hu, he.symm⟩⟩
    · obtain ⟨u, hu, he⟩ := (h i).resolve_left (by simpa [I] using hi); exact ⟨u, by simpa [hi] using ⟨mem_sphere_zero_iff_norm.mp hu, he.symm⟩⟩
  choose u hu using hu
  have hA i (hi : i ∈ I) : ‖u i‖ = r ∧ a i = mapA t (u i) := by simpa [hi] using hu i
  have hB i (hi : i ∉ I) : ‖u i‖ = s ∧ a i = mapB t (u i) := by simpa [hi] using hu i
  exact ⟨⟨I, u, fun i hi => (hA i hi).1, fun i hi => (hB i hi).1, fun i hi => (hA i hi).2, fun i hi => (hB i hi).2⟩⟩

private def reflA {n : ℕ} (t : ℝ) (a : Fin n → ℂ) : Fin n → ℂ := fun i => (t : ℂ) - a i

private def CircleCoords.swap {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a) :
    CircleCoords t s r (reflA t a) where
  left := C.leftᶜ
  coord := C.coord
  norm_left i hi := C.norm_right i (mem_compl.mp hi)
  norm_right i hi := C.norm_left i (by simpa using hi)
  root_left i hi := by dsimp [reflA]; rw [C.root_right i (mem_compl.mp hi), mapB, sub_sub_cancel]
  root_right i hi := by dsimp [reflA]; rw [C.root_left i (by simpa using hi), mapB]

private lemma CircleCoords.card_add {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a) :
    (C.left.card : ℝ) + ((C.leftᶜ).card : ℝ) = n := by
  exact_mod_cast (by simp [Finset.card_compl, show C.left.card ≤ n by simpa using C.left.card_le_univ] : C.left.card + (C.leftᶜ).card = n)

private lemma reflect_eval_norm {n : ℕ} (t : ℝ) (a : Fin n → ℂ) (w : ℂ) :
    ‖(rootProduct (reflA t a) 1).eval w‖ = ‖(rootProduct a 1).eval ((t : ℂ) - w)‖ := by
  simp only [rootProduct_eval, one_mul, norm_prod, reflA]
  exact Finset.prod_congr rfl fun i _ => by rw [norm_sub_rev w]; congr 1; ring

private noncomputable def logA {n : ℕ} (t : ℝ) (a : Fin n → ℂ) (w : ℂ) : ℝ := Real.log ‖(rootProduct a 1).eval (mapA t w)‖
private noncomputable def coordSum {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℂ) (x : ℝ) : ℝ := ∑ i ∈ I, Real.log ‖1 - (x : ℂ) * v i‖
private noncomputable def logBase {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a) : ℝ :=
  n * Real.log t - coordSum C.left C.coord 1 - coordSum C.leftᶜ C.coord 1

private lemma logBase_swap {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a) : logBase C.swap = logBase C := by
  simp only [logBase, CircleCoords.swap, compl_compl]; ring

private lemma mul_norm_lt_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) : ‖z * w‖ < 1 := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hz (norm_nonneg w)).trans_lt (by simpa using hw)

private lemma mapA_avoids_roots {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : r < 1) (hs : s < 1) {w : ℂ} (hw : ‖w‖ < r) (i : Fin n) : mapA t w ≠ a i := by
  have hw' := hw.trans hr
  refine sub_ne_zero.mp (norm_pos_iff.mp ?_)
  by_cases hi : i ∈ C.left
  · have hv := (C.norm_left i hi).trans_lt hr
    have hne : w ≠ C.coord i := fun he => lt_irrefl _ (by rwa [he, C.norm_left i hi] at hw)
    rw [C.root_left i hi, mapA_sub_mapA_norm ht hw' hv]
    exact div_pos (mul_pos ht (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) (mul_pos (den_pos hw') (den_pos hv))
  · have hv := (C.norm_right i hi).trans_lt hs
    rw [C.root_right i hi, norm_sub_rev, mapB_sub_mapA_norm ht hv hw']
    exact div_pos (mul_pos ht (den_pos (mul_norm_lt_one hv.le hw'))) (mul_pos (den_pos hv) (den_pos hw'))

private lemma mapA_eval_pos {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : r < 1) (hs : s < 1) {w : ℂ} (hw : ‖w‖ < r) : 0 < ‖(rootProduct a 1).eval (mapA t w)‖ := by
  rw [norm_pos_iff, ne_eq, rootProduct_zero_iff a one_ne_zero]
  exact fun ⟨i, hi⟩ => mapA_avoids_roots C ht hr hs hw i hi.symm

private lemma logA_harmonic {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : 0 < r) (hr' : r < 1) (hs' : s < 1) : HarmonicOnNhd (logA t a) (closedBall (0 : ℂ) (r / 2)) := by
  intro w hw
  have hw' : ‖w‖ < r := (mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)
  refine (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (rootProduct a 1)) _ (mem_univ _)).comp
    (mapA_analytic t (hw'.trans hr'))).harmonicAt_log_norm ?_
  change (rootProduct a 1).eval (mapA t w) ≠ 0
  exact norm_pos_iff.mp (mapA_eval_pos C ht hr' hs' hw')

private lemma mapA_eval_le_of_boundary {n : ℕ} {t r : ℝ} {a : Fin n → ℂ} {M : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hM : ∀ z ∈ mapA t '' sphere (0 : ℂ) r, ‖(rootProduct a 1).eval z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ r) : ‖(rootProduct a 1).eval (mapA t w)‖ ≤ M := by
  let f : ℂ → ℂ := (rootProduct a 1).eval ∘ mapA t
  have hD (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : DifferentiableAt ℂ f z :=
    (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (rootProduct a 1)) _ (mem_univ _)).comp
      (mapA_analytic t ((mem_closedBall_zero_iff.mp hz).trans_lt hr'))).differentiableAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
    ⟨fun z hz => (hD z (ball_subset_closedBall hz)).differentiableWithinAt,
      by rw [closure_ball _ hr.ne']; exact fun z hz => (hD z hz).continuousAt.continuousWithinAt⟩
    (by rw [frontier_ball _ hr.ne']; exact fun z hz => hM _ ⟨z, hz, rfl⟩)
    (by rw [closure_ball _ hr.ne']; exact mem_closedBall_zero_iff.mpr hw)

private lemma logA_formula {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : 0 < r) (hr' : r < 1) (hs' : s < 1) {x : ℝ} (hx : |x| < r) :
    logA t a (x : ℂ) = logBase C + C.left.card * Real.log r +
      coordSum C.left C.coord (x / r ^ 2) + coordSum C.leftᶜ C.coord x - n * Real.log (1 - x) := by
  have hx' : ‖(x : ℂ)‖ < r := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx
  have h1x : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [(abs_lt.mp hx).2])]
  have hL (i : Fin n) (hi : i ∈ C.left) : Real.log ‖mapA t (x : ℂ) - a i‖ =
      Real.log t - Real.log ‖1 - C.coord i‖ + Real.log r + Real.log ‖1 - ((x / r ^ 2 : ℝ) : ℂ) * C.coord i‖ - Real.log (1 - x) := by
    let v := C.coord i; have hv : ‖v‖ = r := C.norm_left i hi
    have hne : (x : ℂ) ≠ v := fun he => lt_irrefl _ (by rwa [he, hv] at hx')
    have hrc : ‖(x : ℂ) - v‖ = r * ‖1 - ((x / r ^ 2 : ℝ) : ℂ) * v‖ := by
      have hmul : v * conj v = ((r ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
      have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h : (x : ℂ) - v = -v * (1 - ((x / r ^ 2 : ℝ) : ℂ) * conj v) := by
        calc _ = -v + ((x / r ^ 2 : ℝ) : ℂ) * (v * conj v) := by rw [hmul]; push_cast; field_simp; ring
          _ = _ := by ring
      rw [h, norm_mul, norm_neg, hv, ← Complex.norm_conj (1 - ((x / r ^ 2 : ℝ) : ℂ) * v)]; simp
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos : 0 < ‖1 - ((x / r ^ 2 : ℝ) : ℂ) * v‖ := (mul_pos_iff_of_pos_left hr).mp (hrc ▸ hp)
    rw [C.root_left i hi, mapA_sub_mapA_norm ht (hx'.trans hr') (hv.trans_lt hr'),
      Real.log_div (mul_ne_zero ht.ne' hp.ne') (mul_ne_zero (den_pos (hx'.trans hr')).ne' (den_pos (hv.trans_lt hr')).ne'),
      Real.log_mul ht.ne' hp.ne', Real.log_mul (den_pos (hx'.trans hr')).ne' (den_pos (hv.trans_lt hr')).ne',
      hrc, Real.log_mul hr.ne' hpos.ne', h1x]; ring
  have hR (i : Fin n) (hi : i ∈ C.leftᶜ) : Real.log ‖mapA t (x : ℂ) - a i‖ =
      Real.log t - Real.log ‖1 - C.coord i‖ + Real.log ‖1 - (x : ℂ) * C.coord i‖ - Real.log (1 - x) := by
    have hv := (C.norm_right i (mem_compl.mp hi)).trans_lt hs'
    rw [C.root_right i (mem_compl.mp hi), norm_sub_rev, mapB_sub_mapA_norm ht hv (hx'.trans hr'),
      Real.log_div (mul_ne_zero ht.ne' (den_pos (mul_norm_lt_one hv.le (hx'.trans hr'))).ne')
        (mul_ne_zero (den_pos hv).ne' (den_pos (hx'.trans hr')).ne'),
      Real.log_mul ht.ne' (den_pos (mul_norm_lt_one hv.le (hx'.trans hr'))).ne',
      Real.log_mul (den_pos hv).ne' (den_pos (hx'.trans hr')).ne', mul_comm (C.coord i), h1x]; ring
  rw [logA, log_rootProduct a one_ne_zero (mapA_avoids_roots C ht hr' hs' hx'), norm_one, Real.log_one, zero_add,
    ← Finset.sum_add_sum_compl C.left, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    coordSum, logBase, Complex.ofReal_one, one_mul]
  rw [← C.card_add]; ring

private lemma logA_zero {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : 0 < r) (hr' : r < 1) (hs' : s < 1) :
    logA t a 0 = logBase C + C.left.card * Real.log r := by
  simpa [coordSum] using logA_formula C ht hr hr' hs' (x := 0) (by simpa using hr)

-- Alternating Mobius balance identity

private noncomputable def balTerm (r s : ℝ) (j : ℕ) : ℝ :=
  let x := (r ^ 2 * s ^ 2) ^ j
  (Real.log (1 - r ^ 2 * s ^ 2 * x) - Real.log (1 - r ^ 2 * x)) +
    (Real.log (1 - r ^ 2 * s ^ 2 * x) - Real.log (1 - s ^ 2 * x))

private noncomputable def balLevel (t r s θ : ℝ) : ℝ := Real.log t + θ * Real.log r + ∑' j : ℕ, balTerm r s j

private lemma balTerm_bounds {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000) (j : ℕ) :
    0 ≤ balTerm r s j ∧ balTerm r s j ≤ 4 * (1 / 2 : ℝ) ^ j := by
  let Q := r ^ 2 * s ^ 2; let x := Q ^ j
  have hR1 : r ^ 2 ≤ 1 / 2 := by nlinarith
  have hS1 : s ^ 2 ≤ 1 / 2 := by nlinarith
  have hQ0 : 0 ≤ Q := by positivity
  have hQR : Q ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have hQS : Q ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have hQ : Q ≤ 1 / 2 := hQR.trans hR1
  have hx : 0 ≤ x := pow_nonneg hQ0 _
  have hx1 : x ≤ 1 := pow_le_one₀ hQ0 (by linarith)
  have hx2 : x ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hQ0 hQ _
  have hneg {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) : -Real.log (1 - u) ≤ 2 * u := by
    have hp : 0 < 1 - u := by linarith
    have hi : (1 - u)⁻¹ ≤ 1 + 2 * u := by rw [← one_div, div_le_iff₀ hp]; nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - 2 * u by linarith)]
    linarith [Real.one_sub_inv_le_log_of_pos hp]
  have hQx : Q * x ≤ r ^ 2 * x ∧ Q * x ≤ s ^ 2 * x := ⟨mul_le_mul_of_nonneg_right hQR hx, mul_le_mul_of_nonneg_right hQS hx⟩
  have hRx : r ^ 2 * x ≤ 1 / 2 := (mul_le_of_le_one_right (sq_nonneg _) hx1).trans hR1
  have hSx : s ^ 2 * x ≤ 1 / 2 := (mul_le_of_le_one_right (sq_nonneg _) hx1).trans hS1
  have hlg : Real.log (1 - Q * x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [mul_nonneg hQ0 hx])
  refine ⟨?_, ?_⟩
  · change 0 ≤ (Real.log (1 - Q * x) - Real.log (1 - r ^ 2 * x)) + (Real.log (1 - Q * x) - Real.log (1 - s ^ 2 * x))
    linarith [Real.log_le_log (by linarith : 0 < 1 - r ^ 2 * x) (by linarith : 1 - r ^ 2 * x ≤ 1 - Q * x),
      Real.log_le_log (by linarith : 0 < 1 - s ^ 2 * x) (by linarith : 1 - s ^ 2 * x ≤ 1 - Q * x)]
  · have hr2 : r ^ 2 * x ≤ x := mul_le_of_le_one_left hx (by linarith)
    have hs2 : s ^ 2 * x ≤ x := mul_le_of_le_one_left hx (by linarith)
    change (Real.log (1 - Q * x) - Real.log (1 - r ^ 2 * x)) + (Real.log (1 - Q * x) - Real.log (1 - s ^ 2 * x)) ≤ _
    linarith [hneg (by positivity : 0 ≤ r ^ 2 * x) hRx, hneg (by positivity : 0 ≤ s ^ 2 * x) hSx]

private lemma balance_error {n : ℕ} {t r s θ : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000)
    (hθ : θ * Real.log r = (1 - θ) * Real.log s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLA : ∀ x : ℝ, |x| ≤ r / 4 → |logA t a (x : ℂ) - logA t a 0| ≤ 8 * |x| / r * A)
    (hLB : ∀ x : ℝ, |x| ≤ s / 4 → |logA t (reflA t a) (x : ℂ) - logA t (reflA t a) 0| ≤ 8 * |x| / s * B) :
    |(n : ℝ) * balLevel t r s θ - (θ * logA t a 0 + (1 - θ) * logA t (reflA t a) 0)| ≤ (A + B) / 12 := by
  let Q := r ^ 2 * s ^ 2
  have hQ0 : 0 ≤ Q := by positivity
  have hQR : Q ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hQS : Q ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hQ : Q ≤ 1 / 2 := hQR.trans (by nlinarith)
  let sumBoth (x : ℝ) := coordSum C.left C.coord x + coordSum C.leftᶜ C.coord x
  let dlt (f : ℂ → ℝ) (x : ℝ) := f (x : ℂ) - f 0
  let bd (j : ℕ) := let x := Q ^ j; (dlt (logA t a) (r ^ 2 * x) - dlt (logA t a) (Q * x)) +
    (dlt (logA t (reflA t a)) (s ^ 2 * x) - dlt (logA t (reflA t a)) (Q * x))
  let W := θ * logA t a 0 + (1 - θ) * logA t (reflA t a) 0
  have hW : W = n * (Real.log t + θ * Real.log r) - sumBoth 1 := by
    have hcA := logA_zero C ht hr (by linarith) (by linarith)
    have hcB := logA_zero C.swap ht hs (by linarith) (by linarith)
    rw [logBase_swap] at hcB
    dsimp only [W, CircleCoords.swap] at hcB ⊢; rw [hcA, hcB]; simp only [logBase, sumBoth]
    linear_combination (θ * Real.log r) * C.card_add - (C.leftᶜ.card : ℝ) * hθ
  have hbd_eq (j : ℕ) : bd j = n * balTerm r s j + (sumBoth (Q ^ j) - sumBoth (Q ^ (j + 1))) := by
    let x := Q ^ j
    have hx : 0 ≤ x := pow_nonneg hQ0 _; have hx1 : x ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    have hxR : |r ^ 2 * x| < r := by rw [abs_of_nonneg (by positivity)]; exact (mul_le_of_le_one_right (sq_nonneg _) hx1).trans_lt (by nlinarith)
    have hxS : |s ^ 2 * x| < s := by rw [abs_of_nonneg (by positivity)]; exact (mul_le_of_le_one_right (sq_nonneg _) hx1).trans_lt (by nlinarith)
    have hxQr : |Q * x| < r := by rw [abs_of_nonneg (mul_nonneg hQ0 hx)]; exact (mul_le_mul_of_nonneg_right hQR hx).trans_lt ((le_abs_self _).trans_lt hxR)
    have hxQs : |Q * x| < s := by rw [abs_of_nonneg (mul_nonneg hQ0 hx)]; exact (mul_le_mul_of_nonneg_right hQS hx).trans_lt ((le_abs_self _).trans_lt hxS)
    have h1 := logA_formula C ht hr (by linarith) (by linarith) hxR
    have h2 := logA_formula C ht hr (by linarith) (by linarith) hxQr
    have h3 := logA_formula C.swap ht hs (by linarith) (by linarith) hxS
    have h4 := logA_formula C.swap ht hs (by linarith) (by linarith) hxQs
    rw [logBase_swap] at h3 h4
    simp only [CircleCoords.swap, compl_compl] at h3 h4
    have e1 : r ^ 2 * x / r ^ 2 = x := by field_simp
    have e2 : s ^ 2 * x / s ^ 2 = x := by field_simp
    have e3 : Q * x / r ^ 2 = s ^ 2 * x := by dsimp [Q]; field_simp
    have e4 : Q * x / s ^ 2 = r ^ 2 * x := by dsimp [Q]; field_simp
    change (dlt (logA t a) (r ^ 2 * x) - dlt (logA t a) (Q * x)) +
      (dlt (logA t (reflA t a)) (s ^ 2 * x) - dlt (logA t (reflA t a)) (Q * x)) =
      n * ((Real.log (1 - Q * x) - Real.log (1 - r ^ 2 * x)) +
        (Real.log (1 - Q * x) - Real.log (1 - s ^ 2 * x))) + (sumBoth x - sumBoth (Q ^ (j + 1)))
    dsimp only [dlt, sumBoth]; rw [h1, h2, h3, h4, e1, e2, e3, e4, show Q ^ (j + 1) = Q * x from pow_succ' _ _]; ring
  have heq (m : ℕ) : (∑ j ∈ range m, bd j) = n * (Real.log t + θ * Real.log r + ∑ j ∈ range m, balTerm r s j) - sumBoth (Q ^ m) - W := by
    induction m with
    | zero => simp [hW]
    | succ m ih => rw [sum_range_succ, sum_range_succ, ih, hbd_eq m]; ring
  have haux {R D : ℝ} {f : ℂ → ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 100000000) (hD : 0 ≤ D) (hQle : Q ≤ R ^ 2)
      (hf : ∀ y : ℝ, |y| ≤ R / 4 → |f (y : ℂ) - f 0| ≤ 8 * |y| / R * D) (j : ℕ) :
      |dlt f (R ^ 2 * Q ^ j) - dlt f (Q * Q ^ j)| ≤ (1 / 24 : ℝ) * (1 / 2 : ℝ) ^ j * D := by
    have hx : 0 ≤ Q ^ j := pow_nonneg hQ0 _; have hx1 : Q ^ j ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    have hRsm : R ^ 2 * Q ^ j ≤ R / 4 := (mul_le_of_le_one_right (sq_nonneg _) hx1).trans (by nlinarith)
    have hq : Q * Q ^ j ≤ R ^ 2 * Q ^ j := mul_le_mul_of_nonneg_right hQle hx
    have h1 := hf (R ^ 2 * Q ^ j) (by rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) hx)]; exact hRsm)
    have h2 := hf (Q * Q ^ j) (by rw [abs_of_nonneg (mul_nonneg hQ0 hx)]; exact hq.trans hRsm)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) hx)] at h1; rw [abs_of_nonneg (mul_nonneg hQ0 hx)] at h2
    have h3 : 8 * (Q * Q ^ j) / R * D ≤ 8 * (R ^ 2 * Q ^ j) / R * D := by gcongr
    have h4 : 8 * (R ^ 2 * Q ^ j) / R * D = 8 * R * Q ^ j * D := by field_simp
    calc |dlt f (R ^ 2 * Q ^ j) - dlt f (Q * Q ^ j)| ≤ |dlt f (R ^ 2 * Q ^ j)| + |dlt f (Q * Q ^ j)| := abs_sub _ _
      _ ≤ 16 * R * Q ^ j * D := by dsimp [dlt]; linarith
      _ ≤ (1 / 24 : ℝ) * (1 / 2 : ℝ) ^ j * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ hQ0 hQ _) hx (by norm_num)) hD
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum (m : ℕ) : |∑ j ∈ range m, bd j| ≤ (A + B) / 12 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun j => (1 / 24 : ℝ) * (1 / 2 : ℝ) ^ j * (A + B)) fun j _ =>
        (abs_add_le _ _).trans (by linarith [haux hr hr' hA hQR hLA j, haux hs hs' hB hQS hLB j])).trans ?_)
    have he' (j : ℕ) : (1 / 24 : ℝ) * (1 / 2 : ℝ) ^ j * (A + B) = ((1 / 24 : ℝ) * (A + B)) * (1 / 2 : ℝ) ^ j := by ring
    simp_rw [he', ← Finset.mul_sum]
    have hgs : (∑ j ∈ range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      have := hg.sum_le_tsum (range m) fun _ _ => by positivity
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)] at this; norm_num at this ⊢; exact this
    linarith [mul_le_mul_of_nonneg_left hgs (show 0 ≤ (1 / 24 : ℝ) * (A + B) by positivity)]
  have hcont (I : Finset (Fin n)) : ContinuousAt (coordSum I C.coord) 0 :=
    tendsto_finsetSum I fun i _ => (Real.continuousAt_log (by simp : ‖1 - ((0 : ℝ) : ℂ) * C.coord i‖ ≠ 0)).comp
      (f := fun x : ℝ => ‖1 - (x : ℂ) * C.coord i‖) ((show Continuous (fun x : ℝ => ‖1 - (x : ℂ) * C.coord i‖) by fun_prop).continuousAt (x := 0))
  have htail : Tendsto (fun m : ℕ => sumBoth (Q ^ m)) atTop (𝓝 0) := by
    have : sumBoth 0 = 0 := by simp [sumBoth, coordSum]
    exact this ▸ ((hcont C.left).add (hcont C.leftᶜ)).tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one hQ0 (by linarith))
  have hsumm : Summable (balTerm r s) := (hg.mul_left 4).of_norm_bounded fun j => by
    obtain ⟨h0, h1⟩ := balTerm_bounds hr hs hr' hs' j; rwa [Real.norm_of_nonneg h0]
  have hlim : Tendsto (fun m : ℕ => |n * (Real.log t + θ * Real.log r + ∑ j ∈ range m, balTerm r s j) - sumBoth (Q ^ m) - W|)
      atTop (𝓝 |n * balLevel t r s θ - W|) := by
    simpa only [sub_zero, balLevel] using
      (((((tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).const_mul (n : ℝ)).sub htail).sub tendsto_const_nhds).abs)
  exact le_of_tendsto' hlim fun m => heq m ▸ hsum m

private lemma capacity_ge_balLevel {t r s θ : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000)
    (hθ₀ : 1 / 3 ≤ θ) (hθ₁ : θ ≤ 2 / 3) (hθ : θ * Real.log r = (1 - θ) * Real.log s) :
    ENNReal.ofReal (Real.exp (balLevel t r s θ)) ≤ transfiniteDiameter (circlePair t r s) := by
  refine capacity_lower_of_greedy fun n a ha => ?_
  obtain ⟨C⟩ := CircleCoords.exists_of_mem ha
  have hF : (circlePair t r s).Nonempty := ⟨mapA t (r : ℂ), Or.inl ⟨(r : ℂ), by simp [Complex.norm_real, abs_of_pos hr], rfl⟩⟩
  obtain ⟨w, hw, hm⟩ := (circlePair_compact t (by linarith) (by linarith)).exists_isMaxOn hF (rootProduct a 1).continuous.norm.continuousOn
  let N := ‖(rootProduct a 1).eval w‖; let M := Real.log N
  have hpA (z : ℂ) (hz : z ∈ closedBall 0 (r / 2)) : ‖(rootProduct a 1).eval (mapA t z)‖ ≤ N :=
    mapA_eval_le_of_boundary hr (by linarith) (fun _ hz => hm (Or.inl hz)) ((mem_closedBall_zero_iff.mp hz).trans (by linarith))
  have hpB (z : ℂ) (hz : z ∈ closedBall 0 (s / 2)) : ‖(rootProduct (reflA t a) 1).eval (mapA t z)‖ ≤ N :=
    mapA_eval_le_of_boundary hs (by linarith) (fun _ ⟨u, hu, he⟩ => by
      rw [← he, reflect_eval_norm]; exact hm (Or.inr ⟨u, hu, rfl⟩)) ((mem_closedBall_zero_iff.mp hz).trans (by linarith))
  have hlA (z : ℂ) (hz : z ∈ closedBall 0 (r / 2)) : logA t a z ≤ M :=
    Real.log_le_log (mapA_eval_pos C ht (by linarith) (by linarith) ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))) (hpA z hz)
  have hlB (z : ℂ) (hz : z ∈ closedBall 0 (s / 2)) : logA t (reflA t a) z ≤ M :=
    Real.log_le_log (mapA_eval_pos C.swap ht (by linarith) (by linarith) ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))) (hpB z hz)
  have hA := sub_nonneg.mpr (hlA 0 (mem_closedBall_self (by positivity)))
  have hB := sub_nonneg.mpr (hlB 0 (mem_closedBall_self (by positivity)))
  have h := balance_error C ht hr hs hr' hs' hθ hA hB
    (fun _ hx => upper_log_variation hr (logA_harmonic C ht hr (by linarith) (by linarith)) hlA hx)
    (fun _ hx => upper_log_variation hs (logA_harmonic C.swap ht hs (by linarith) (by linarith)) hlB hx)
  have hh : (n : ℝ) * balLevel t r s θ ≤ M := by
    linarith [(abs_le.mp h).2, mul_nonneg (show 0 ≤ θ - 1 / 12 by linarith) hA, mul_nonneg (show 0 ≤ (1 - θ) - 1 / 12 by linarith) hB]
  have hp : 0 < N := (mapA_eval_pos C ht (by linarith) (by linarith) (w := 0) (by simpa using hr)).trans_le (hpA 0 (mem_closedBall_self (by positivity)))
  refine ⟨w, hw, ?_⟩
  have hprod : Real.exp (n * balLevel t r s θ) ≤ ∏ i, ‖w - a i‖ := by
    simpa [rootProduct_eval, one_mul, norm_prod, N] using (Real.le_log_iff_exp_le hp).mp hh
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have he : (∏ i, edist w (a i)) = ENNReal.ofReal (∏ i, ‖w - a i‖) := by
    simp_rw [edist_dist, dist_eq_norm]; exact (ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _).symm
  rw [he]; exact ENNReal.ofReal_le_ofReal hprod

-- Counterexample assembly

private lemma logA_lower_core {n : ℕ} {t r s : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (hn : 100 ≤ n) (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000)
    (hcnt : (n : ℝ) / 10 ≤ C.left.card) (hfull : numComponents (rootProduct a 1) = n)
    (w : ℂ) (hw : w ∈ closedBall 0 (r / 2)) : -(4000 : ℝ) / n ≤ logA t a w := by
  refine log_lower_inside_affine hn a C.left hcnt (circleCenter t r)
    (by
      unfold circleRadius
      have : 0 < 1 - r ^ 2 := by nlinarith
      positivity)
    (fun i hi => by rw [C.root_left i hi]; exact mapA_boundary ht hr (by linarith) (C.norm_left i hi))
    (fun i hi => by rw [C.root_right i hi]; exact foreign_far_A ht hr hr' hs' (C.norm_right i hi))
    hfull (mapA_core ht hr (by linarith) (mem_closedBall_zero_iff.mp hw))

private lemma abs_coordSum_le {n : ℕ} (I : Finset (Fin n)) (u : Fin n → ℂ) {r : ℝ}
    (hr : r ≤ 1 / 100000000) (hu : ∀ i ∈ I, ‖u i‖ = r) : |coordSum I u 1| ≤ (I.card : ℝ) / 100 := by
  simp only [coordSum, Complex.ofReal_one, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => (1 / 100 : ℝ)) fun i hi => ?_).trans_eq (by simp [div_eq_mul_inv]))
  have h1 := norm_one_sub_ge (u i); have h2 := norm_sub_le (1 : ℂ) (u i); rw [norm_one] at h2
  have hz : ‖u i‖ ≤ 1 / 2 := by rw [hu i hi]; linarith
  have hp : 0 < ‖1 - u i‖ := by linarith
  have hinv : ‖1 - u i‖⁻¹ ≤ 1 + 2 * ‖u i‖ := by
    rw [← one_div, div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * ‖u i‖ by positivity)
    nlinarith [mul_nonneg (norm_nonneg (u i)) (show 0 ≤ 1 - 2 * ‖u i‖ by linarith)]
  have habs : |Real.log ‖1 - u i‖| ≤ 2 * ‖u i‖ := abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp], by linarith [Real.log_le_sub_one_of_pos hp, norm_nonneg (u i)]⟩
  rw [hu i hi] at habs; linarith

private lemma balanced_counts_bound {n : ℕ} {t r s θ : ℝ} {a : Fin n → ℂ} (C : CircleCoords t r s a)
    (hn : 100 ≤ n) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 1 / 100000000) (hs' : s ≤ 1 / 100000000)
    (hθ₀ : 1 / 3 ≤ θ) (hθ₁ : θ ≤ 2 / 3) (hθ : θ * Real.log r = (1 - θ) * Real.log s)
    (hcap : transfiniteDiameter (circlePair t r s) = 1) (hfull : numComponents (rootProduct a 1) = n) :
    |(C.left.card : ℝ) * Real.log r - (C.leftᶜ.card : ℝ) * Real.log s| ≤ 24000 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfullB : numComponents (rootProduct (reflA t a) 1) = n :=
    (numComponents_homeo ((Homeomorph.neg ℂ).trans (Homeomorph.addLeft (t : ℂ))) fun w => by
      simpa [sub_eq_add_neg] using reflect_eval_norm t a w).trans hfull
  let A := logA t a 0; let B := logA t (reflA t a) 0; let E : ℝ := 4000 / n
  have hcA : A = logBase C + C.left.card * Real.log r := logA_zero C ht hr (by linarith) (by linarith)
  have hcB : B = logBase C + (C.leftᶜ).card * Real.log s := by
    have := logA_zero C.swap ht hs (by linarith) (by linarith)
    rw [logBase_swap] at this; exact this
  have hL : balLevel t r s θ ≤ 0 := by
    have h := capacity_ge_balLevel ht hr hs hr' hs' hθ₀ hθ₁ hθ
    rw [hcap, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h; exact Real.exp_le_one_iff.mp h
  have hLL : Real.log t + θ * Real.log r ≤ balLevel t r s θ :=
    le_add_of_nonneg_right (tsum_nonneg fun i => (balTerm_bounds hr hs hr' hs' i).1)
  have hbase : logBase C ≤ n * (-θ * Real.log r + 1 / 100) := by
    have h1 := (abs_le.mp (abs_coordSum_le C.left C.coord hr' C.norm_left)).1
    have h2 := (abs_le.mp (abs_coordSum_le C.leftᶜ C.coord hs' fun i hi => C.norm_right i (mem_compl.mp hi))).1
    unfold logBase; linarith [C.card_add, mul_le_mul_of_nonneg_left (show Real.log t ≤ -θ * Real.log r by linarith) hn'.le]
  have hlogsm {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100000000) : Real.log u ≤ -10 := by
    have h := Real.log_le_log hu (hu'.trans (by norm_num : (1 / 100000000 : ℝ) ≤ (1 / 2) ^ 20))
    rw [Real.log_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at h h'; linarith
  have hsmall : E ≤ (n : ℝ) / 2 := by
    dsimp [E]; rw [div_le_iff₀ hn']; have hnr : (100 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hn'.le]
  have hOver {k x α L : ℝ} (hx : x = logBase C + k * L) (hb : logBase C ≤ n * (-α * L + 1 / 100))
      (hα : α ≤ 2 / 3) (hL' : L ≤ -10) (hk : (9 / 10 : ℝ) * n < k) : x < -E := by
    have hk' : (1 / 5 : ℝ) * n ≤ k - α * n := by linarith [mul_le_mul_of_nonneg_right hα hn'.le]
    nlinarith [mul_le_mul_of_nonpos_right hk' (by linarith : L ≤ 0), mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ (1 / 5 : ℝ) * n)]
  have hcntA : (n : ℝ) / 10 ≤ C.left.card := by
    by_contra! hk; have hk' : (9 / 10 : ℝ) * n < (C.leftᶜ).card := by linarith [C.card_add]
    have hB' : -E ≤ B := by
      simpa [E, neg_div] using logA_lower_core C.swap hn ht hs hs' hr' (show (n : ℝ) / 10 ≤ C.swap.left.card by dsimp [CircleCoords.swap]; linarith) hfullB 0 (mem_closedBall_self (by positivity))
    exact not_lt_of_ge hB' (hOver hcB (by rwa [show -θ * Real.log r = -(1 - θ) * Real.log s by linarith] at hbase) (by linarith) (hlogsm hs hs') hk')
  have hcntB : (n : ℝ) / 10 ≤ (C.leftᶜ).card := by
    by_contra! hk; have hk' : (9 / 10 : ℝ) * n < C.left.card := by linarith [C.card_add]
    have hA' : -E ≤ A := by simpa [E, neg_div] using logA_lower_core C hn ht hr hr' hs' (by linarith) hfull 0 (mem_closedBall_self (by positivity))
    exact not_lt_of_ge hA' (hOver hcA hbase hθ₁ (hlogsm hr hr') hk')
  have hLA (w : ℂ) (hw : w ∈ closedBall 0 (r / 2)) : -E ≤ logA t a w := by
    simpa [E, neg_div] using logA_lower_core C hn ht hr hr' hs' hcntA hfull w hw
  have hLB (w : ℂ) (hw : w ∈ closedBall 0 (s / 2)) : -E ≤ logA t (reflA t a) w := by
    simpa [E, neg_div] using logA_lower_core C.swap hn ht hs hs' hr' hcntB hfullB w hw
  have hA : 0 ≤ A + E := by linarith [hLA 0 (mem_closedBall_self (by positivity))]
  have hB : 0 ≤ B + E := by linarith [hLB 0 (mem_closedBall_self (by positivity))]
  have h := balance_error C ht hr hs hr' hs' hθ hA hB
    (fun _ hx => by simpa only [A, sub_neg_eq_add] using lower_log_variation hr (logA_harmonic C ht hr (by linarith) (by linarith)) hLA hx)
    (fun _ hx => by simpa only [B, sub_neg_eq_add] using lower_log_variation hs (logA_harmonic C.swap ht hs (by linarith) (by linarith)) hLB hx)
  change |(n : ℝ) * balLevel t r s θ - (θ * A + (1 - θ) * B)| ≤ (A + E + (B + E)) / 12 at h
  have hsum : (A + E) + (B + E) ≤ 4 * E := by
    linarith [(abs_le.mp h).1, mul_nonneg (show 0 ≤ θ - 1 / 3 by linarith) hA,
      mul_nonneg (show 0 ≤ (1 - θ) - 1 / 3 by linarith) hB, mul_nonpos_of_nonneg_of_nonpos hn'.le hL]
  have hdiff : |A - B| ≤ 6 * E := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hcA, hcB, add_sub_add_left_eq_sub] at hdiff; convert hdiff using 1; dsimp [E]; ring

theorem two_circle_counterexample : ∃ F : Set ℂ, IsClosed F ∧ transfiniteDiameter F = 1 ∧
    (∀ c : ℂ, ¬ F ⊆ closedBall c 1) ∧ ∀ n ≥ 100, ∀ f : ℂ[X], MonicWithRootsIn F n f → numComponents f ≠ n := by
  let α := Real.sqrt 2; let r := Real.exp (-100000); let s := Real.exp (-100000 * α); let θ := α / (1 + α)
  have hαsq : α ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hα₁ : 1 ≤ α := by nlinarith [Real.sqrt_nonneg 2]
  have hα₂ : α ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr : 0 < r := Real.exp_pos _; have hs : 0 < s := Real.exp_pos _
  have hr' : r ≤ 1 / 100000000 := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ((Real.le_log_iff_exp_le (by positivity : 0 < (1 / 2 : ℝ) ^ 27)).mp ?_) (by norm_num)
    rw [Real.log_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; norm_num; linarith
  have hs' : s ≤ 1 / 100000000 := (Real.exp_le_exp.mpr (by linarith)).trans hr'
  have hθ₀ : 1 / 3 ≤ θ := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hθ₁ : θ ≤ 2 / 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlogR : Real.log r = -100000 := Real.log_exp _
  have hlogS : Real.log s = -100000 * α := Real.log_exp _
  have hθ : θ * Real.log r = (1 - θ) * Real.log s := by rw [hlogR, hlogS]; dsimp [θ]; field_simp; ring
  have hpos : 0 < transfiniteDiameter (circlePair 1 r s) :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (capacity_ge_balLevel zero_lt_one hr hs hr' hs' hθ₀ hθ₁ hθ)
  let E := transfiniteDiameter (circlePair 1 r s)
  have hE : E ≤ ENNReal.ofReal (1 / 2) := circlePair_upper_one hr' hs'
  have htop : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  let D := E.toReal
  have hD : 0 < D := ENNReal.toReal_pos hpos.ne' htop
  have hD' : D ≤ 1 / 2 := by simpa [D, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  let t := 1 / D
  have ht : 2 ≤ t := (le_div_iff₀ hD).mpr (by linarith)
  have hscale : circlePair t r s = (fun z : ℂ => (t : ℂ) * z) '' circlePair 1 r s := by
    unfold circlePair; rw [image_union, image_image, image_image]
    congr 2 <;> funext w <;> simp [mapA, mapB, div_eq_mul_inv, mul_sub]
  have hcap : transfiniteDiameter (circlePair t r s) = 1 := by
    rw [hscale, diameter_scale (by linarith)]
    change ENNReal.ofReal t * E = 1
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (1 / D * D) = 1; rw [one_div_mul_cancel hD.ne', ENNReal.ofReal_one]
  refine ⟨circlePair t r s, (circlePair_compact t (by linarith) (by linarith)).isClosed, hcap, fun c hc => ?_, ?_⟩
  · have ha' := mem_closedBall.mp (hc (Or.inl ⟨(r : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hr.le], rfl⟩))
    have hb' := mem_closedBall.mp (hc (Or.inr ⟨(s : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hs.le], rfl⟩))
    have h1 : t < t / (1 - r) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith [mul_pos (show 0 < t by linarith) hr])
    have h2 : t < t / (1 - s) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith [mul_pos (show 0 < t by linarith) hs])
    have hfar : 2 < dist (mapA t (r : ℂ)) (mapB t (s : ℂ)) := by
      rw [dist_eq_norm, show mapA t (r : ℂ) - mapB t (s : ℂ) = ((t / (1 - r) - (t - t / (1 - s)) : ℝ) : ℂ) by simp [mapA, mapB],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have := dist_triangle (mapA t (r : ℂ)) c (mapB t (s : ℂ)); rw [dist_comm c] at this; linarith
  · rintro n hn f ⟨hm, hd, hroots⟩ hfull
    obtain ⟨a, ha, ha'⟩ := monic_rootProduct_repr hm hd
    obtain ⟨C⟩ := CircleCoords.exists_of_mem fun i => hroots (a i) (ha' i)
    rw [ha] at hfull
    have h := balanced_counts_bound C hn (by linarith) hr hs hr' hs' hθ₀ hθ₁ hθ hcap hfull
    rw [hlogR, hlogS] at h
    let k := C.left.card; let l := C.leftᶜ.card
    have hkl : (k : ℝ) + l = n := C.card_add
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hplus : 0 < (k : ℝ) + α * l := by nlinarith [mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg l)]
    have hne : (k : ℝ) - α * l ≠ 0 := by
      intro he; by_cases hl0 : l = 0
      · rw [hl0] at hkl he; norm_num at hkl he; linarith
      · exact irrational_sqrt_two.ne_rational k l (by simpa only [Int.cast_natCast] using (eq_div_iff (by exact_mod_cast hl0 : (l : ℝ) ≠ 0)).mpr (by linarith : α * l = k))
    have hprod : ((k : ℝ) - α * l) * ((k : ℝ) + α * l) = (((k : ℤ) ^ 2 - 2 * (l : ℤ) ^ 2 : ℤ) : ℝ) := by
      push_cast; linear_combination -(l : ℝ) ^ 2 * hαsq
    have hne' : (k : ℤ) ^ 2 - 2 * (l : ℤ) ^ 2 ≠ 0 := fun he => by
      rw [he, Int.cast_zero] at hprod; exact mul_ne_zero hne hplus.ne' hprod
    have hgap : (1 : ℝ) ≤ |(k : ℝ) - α * l| * ((k : ℝ) + α * l) := by
      rw [← abs_of_pos hplus, ← abs_mul, hprod, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
    rw [show (k : ℝ) * (-100000) - (l : ℝ) * (-100000 * α) = (-100000 : ℝ) * ((k : ℝ) - α * l) by ring,
      abs_mul, show |(-100000 : ℝ)| = 100000 by norm_num] at h
    have h1 := (le_div_iff₀ hn').mp h
    have h2 : (k : ℝ) + α * l ≤ 2 * n := by nlinarith [mul_le_mul_of_nonneg_right hα₂ (Nat.cast_nonneg l)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg ((k : ℝ) - α * l))]

end Erdos1042Short

open Filter Polynomial Erdos1042 in
theorem OMA.disproof : ¬ (type_of% @Erdos1042.erdos_1042.variants.universal) := by
  intro h
  obtain ⟨F, hclosed, hcap, hball, hfail⟩ := Erdos1042Short.two_circle_counterexample
  obtain ⟨n, hn, f, hf, hfull⟩ := frequently_atTop.mp (h F hclosed hcap hball) 100
  exact hfail n hn f hf hfull
