import FormalConjectures.ErdosProblems.«509»

/-!
# Pommerenke's connected lemniscate bound

SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The LeanProofs contributors. All rights reserved.
Released under the Apache License, Version 2.0. See LICENSE at the repository root.

Christian Pommerenke proved the enclosure theorem, On metric properties of complex
polynomials, Theorem 10 (1961), https://doi.org/10.1307/mmj/1028998561.
This revision retains the projection argument adapted from the LeanProofs formalization
of Erdős 1046 by Codex and GPT-5.6 Sol, at revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e:
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1046/Erdos1046Jensen.lean
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1046.lean
The estimate on the projected roots now uses the Schwarz lemma for a logarithm.
-/

open Complex Metric Polynomial Set
open scoped BigOperators ComplexConjugate

namespace PommerenkeRootEnclosure

/-- The derivative bound for a holomorphic function with bounded real part. -/
private lemma re_deriv_le {F : ℂ → ℂ} {d : ℂ} {M : ℝ}
    (hd : HasDerivAt F d 0) (h0 : F 0 = 0)
    (hf : DifferentiableOn ℂ F (ball 0 1))
    (hb : ∀ z ∈ ball 0 1, (F z).re ≤ M) : d.re ≤ 2 * M := by
  suffices ‖d‖ / 2 ≤ M by linarith [le_abs_self d.re, abs_re_le_norm d]
  -- A strictly larger bound keeps the transform regular even when M vanishes.
  refine le_of_forall_gt_imp_ge_of_dense fun m hm ↦ ?_
  have hm0 : 0 < m := (show 0 ≤ M by simpa [h0] using hb 0 (by simp)).trans_lt hm
  have hc : 0 < 2 * m := by positivity
  let c : ℂ := ((2 * m : ℝ) : ℂ)
  have hden (z) (hz : z ∈ ball 0 1) : c - F z ≠ 0 := by
    intro he
    have h := hb z hz
    rw [← sub_eq_zero.mp he] at h
    simp [c] at h
    linarith
  let G (z : ℂ) := F z / (c - F z)
  have hg0 : G 0 = 0 := by simp [G, h0]
  have hg : DifferentiableOn ℂ G (ball 0 1) := hf.div (hf.const_sub c) hden
  have hmap : MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    intro z hz
    have h := (hb z hz).trans hm.le
    have hn : ‖F z‖ ≤ ‖c - F z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [Complex.sq_norm, normSq_apply, c]
      nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr h)]
    simpa [hg0, mem_closedBall_iff_norm, G, norm_div] using
      div_le_one_of_le₀ hn (norm_nonneg _)
  have hc0 : c - F 0 ≠ 0 := hden 0 (by simp)
  have hinv : HasDerivAt (fun z ↦ (c - F z)⁻¹) _ 0 := (hd.const_sub c).inv hc0
  have hG : HasDerivAt G (d / c) 0 := by
    simpa [G, h0, div_eq_mul_inv] using hd.fun_mul hinv
  have hs := norm_deriv_le_one_of_mapsTo_ball hg hmap zero_lt_one
  rw [hG.deriv, norm_div, Complex.norm_of_nonneg hc.le, div_le_one hc] at hs
  linarith

private lemma pair_norm {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    ‖(1 - z * v) * (1 - z * conj v)‖ = 2 * |z.re - v.re| := by
  have hz' : z * conj z = 1 := by simpa [hz] using mul_conj' z
  have hv' : v * conj v = 1 := by simpa [hv] using mul_conj' v
  have he : (1 - z * v) * (1 - z * conj v) = z * ((z + conj z) - (v + conj v)) := by
    linear_combination z ^ 2 * hv' - hz'
  rw [he, add_conj, add_conj, ← ofReal_sub, ← mul_sub, norm_mul, hz, one_mul,
    norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Pull the product back from the real interval by the Joukowski map. Its paired factors
give a holomorphic logarithm in the open disk with a controlled real part. -/
private lemma normalized_mean {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → h ^ Fintype.card ι * ∏ i, |z.re - t i| ≤ 1) :
    Fintype.card ι * Real.log (h / 2) ≤ ∑ i, t i := by
  let ρ (i : ι) : ℂ := t i + I * Real.sqrt (1 - t i ^ 2)
  have hρ (i) : ‖ρ i‖ = 1 := by
    have hs := normSq_ofReal_add_I_mul_sqrt_one_sub (ht i)
    rw [normSq_eq_norm_sq] at hs
    nlinarith [show ‖ρ i‖ ^ 2 = 1 from hs, norm_nonneg (ρ i)]
  have hre (i) : (ρ i).re = t i := by simp [ρ]
  let a := Fintype.card ι * Real.log (h / 2)
  let P (z : ℂ) := (Real.exp a : ℂ) * ∏ i, (1 - z * ρ i) * (1 - z * conj (ρ i))
  have hPdiff : Differentiable ℂ P := by dsimp [P]; fun_prop
  have hP {z : ℂ} (hz : z ∈ ball 0 1) : ‖P z‖ ≤ 1 := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hPdiff.diffContOnCl
      (fun w hw ↦ ?_) (subset_closure hz)
    have hw' : ‖w‖ = 1 := by
      simpa [mem_sphere_iff_norm] using frontier_ball_subset_sphere hw
    dsimp only [P]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_prod]
    have ha : Real.exp a = (h / 2) ^ Fintype.card ι := by
      dsimp only [a]
      rw [Real.exp_nat_mul, Real.exp_log (show 0 < h / 2 by positivity)]
    rw [ha]
    simp_rw [pair_norm hw' (hρ _), hre]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc, ← mul_pow]
    simpa using hb w hw'
  have hs (v : ℂ) (hv : ‖v‖ = 1) (z : ℂ) (hz : z ∈ ball 0 1) : 1 - z * v ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    simpa [norm_mul, hv] using mem_ball_zero_iff.mp hz
  have hlog (v : ℂ) (hv : ‖v‖ = 1) :
      DifferentiableOn ℂ (fun z ↦ log (1 - z * v)) (ball 0 1) :=
    (show DifferentiableOn ℂ (fun z ↦ 1 - z * v) (ball 0 1) by fun_prop).clog (hs v hv)
  let F (z : ℂ) := ∑ i, (log (1 - z * ρ i) + log (1 - z * conj (ρ i)))
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    DifferentiableOn.fun_sum fun i _ ↦ (hlog _ (hρ i)).add (hlog _ (by simpa using hρ i))
  have hF (z : ℂ) (hz : z ∈ ball 0 1) : (F z).re ≤ -a := by
    have he : exp (F z) = ∏ i, (1 - z * ρ i) * (1 - z * conj (ρ i)) := by
      dsimp only [F]
      rw [exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [exp_add, exp_log (slitPlane_ne_zero (hs _ (hρ i) z hz)),
        exp_log (slitPlane_ne_zero (hs _ (by simpa using hρ i) z hz))]
    have hp := hP hz
    dsimp only [P] at hp
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ← he, norm_exp,
      ← Real.exp_add, Real.exp_le_one_iff] at hp
    linarith
  have hD (v : ℂ) : HasDerivAt (fun z : ℂ ↦ log (1 - z * v)) (-v) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const v).const_sub 1).clog (by simp)
  have hDF : HasDerivAt F (∑ i, (-ρ i + -conj (ρ i))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hD _).add (hD _)
  have hd := re_deriv_le hDF (by simp [F]) hFd hF
  rw [re_sum] at hd
  simp only [add_re, neg_re, conj_re, hre, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hd
  exact (show a ≤ ∑ i, t i by linarith)

/-- A product bounded by one on an interval places its right endpoint within two of the
mean of its roots. -/
private lemma endpoint_bound {ι : Type*} [Fintype ι] (hn : 0 < Fintype.card ι) {A B : ℝ}
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc A B)
    (hb : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1) :
    B - (∑ i, x i) / Fintype.card ι ≤ 2 := by
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  by_cases hBA : B ≤ A
  · have he i : x i = B := le_antisymm (hx i).2 (hBA.trans (hx i).1)
    simp [he, nsmul_eq_mul, hn'.ne']
  have hAB := lt_of_not_ge hBA
  let h := (B - A) / 2
  let m := (A + B) / 2
  let t i := (x i - m) / h
  have hh : 0 < h := by dsimp [h]; linarith
  have ht (i) : |t i| ≤ 1 := by
    change |(x i - m) / h| ≤ 1
    rw [abs_le, le_div_iff₀ hh, div_le_iff₀ hh]
    constructor <;> dsimp [h, m] <;> linarith [(hx i).1, (hx i).2]
  have hprod (z : ℂ) (hz : ‖z‖ = 1) : h ^ Fintype.card ι * ∏ i, |z.re - t i| ≤ 1 := by
    have hz' : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp (by simpa [hz] using abs_re_le_norm z)
    have hlo := mul_le_mul_of_nonneg_left hz'.1 hh.le
    have hhi := mul_le_mul_of_nonneg_left hz'.2 hh.le
    dsimp [h] at hlo hhi
    have hy : m + h * z.re ∈ Icc A B := by
      constructor <;> dsimp [m, h] <;> linarith
    have he (i) : h * |z.re - t i| = |m + h * z.re - x i| := calc
      _ = |h * (z.re - t i)| := by rw [abs_mul, abs_of_pos hh]
      _ = _ := by congr 1; dsimp [t]; field_simp; ring
    calc
      _ = ∏ i, (h * |z.re - t i|) := by simp [Finset.prod_mul_distrib]
      _ ≤ 1 := by simpa only [he] using hb _ hy
  have hj := normalized_mean hh t ht hprod
  have hsum : (∑ i, t i) = ((∑ i, x i) - Fintype.card ι * m) / h := by
    dsimp only [t]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  rw [hsum, le_div_iff₀ hh] at hj
  have hl : 1 - 2 / h ≤ Real.log (h / 2) := by
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (show 0 < h / 2 by positivity)
  have hl' : h - 2 ≤ Real.log (h / 2) * h := by
    simpa [sub_mul, hh.ne'] using mul_le_mul_of_nonneg_right hl hh.le
  have hBm : B = m + h := by dsimp [m, h]; ring
  have : B - 2 ≤ (∑ i, x i) / (Fintype.card ι : ℝ) := (le_div_iff₀ hn').mpr (by
    rw [hBm]
    nlinarith only [hj, mul_le_mul_of_nonneg_left hl' hn'.le])
  linarith

end PommerenkeRootEnclosure

open PommerenkeRootEnclosure

theorem OMA.solution : type_of% @Erdos509.erdos_509.variants.Pommerenke_connected := by
  classical
  intro f hf hdeg hE
  let center : ℂ := (∑ j : f.roots, (j : ℂ)) / Fintype.card f.roots
  refine ⟨Unit, ⟨⟨fun _ ↦ center, fun _ ↦ 2, ?_, (hasSum_fintype _).summable,
    by simp, fun _ ↦ by norm_num⟩⟩⟩
  intro z hz
  refine mem_iUnion.mpr ⟨(), ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  obtain ⟨u, hu, hdir⟩ := exists_norm_eq_mul_self (z - center)
  let p (w : ℂ) := (u * w).re
  have hp : Continuous p := continuous_re.comp (continuous_const.mul continuous_id)
  let T := insert (p z) (Finset.univ.image fun j : f.roots ↦ p (j : ℂ))
  have hzT : p z ∈ T := Finset.mem_insert_self _ _
  have hT : T.Nonempty := ⟨_, hzT⟩
  let A := T.min' hT
  let B := T.max' hT
  have himage (y) (hy : y ∈ T) : y ∈ p '' {w : ℂ | ‖f.eval w‖ ≤ 1} := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨z, hz, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hr : f.eval (j : ℂ) = 0 := (mem_roots hf.ne_zero).mp Multiset.coe_mem
    exact ⟨j, by simp [hr], rfl⟩
  have hIcc := (hE.image p hp.continuousOn).Icc_subset
    (himage A (T.min'_mem hT)) (himage B (T.max'_mem hT))
  have hx (j : f.roots) : p (j : ℂ) ∈ Icc A B := by
    have hj : p (j : ℂ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact ⟨T.min'_le _ hj, T.le_max' _ hj⟩
  have hs := IsAlgClosed.splits f
  have hprod (y) (hy : y ∈ Icc A B) : ∏ j : f.roots, |y - p (j : ℂ)| ≤ 1 := by
    obtain ⟨w, hw, rfl⟩ := hIcc hy
    calc
      _ ≤ ∏ j : f.roots, ‖w - (j : ℂ)‖ := by
        refine Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        rw [show p w - p (j : ℂ) = (u * (w - j)).re by simp [p, mul_sub]]
        simpa [norm_mul, hu] using abs_re_le_norm (u * (w - j))
      _ = ‖f.eval w‖ := by
        rw [← norm_prod, hs.eval_eq_prod_roots_of_monic hf]
        exact congrArg (norm ∘ Multiset.prod) (Multiset.map_univ f.roots (w - ·))
      _ ≤ 1 := hw
  have hn : 0 < Fintype.card f.roots := by
    simpa only [Multiset.card_coe, ← hs.natDegree_eq_card_roots] using Nat.pos_of_ne_zero hdeg
  have hb := endpoint_bound hn (fun j : f.roots ↦ p (j : ℂ)) hx hprod
  have hmean : p center = (∑ j : f.roots, p (j : ℂ)) / Fintype.card f.roots := by
    simp only [p, center, mul_div_assoc', ← ofReal_natCast, div_ofReal_re, Finset.mul_sum, re_sum]
  have hdir' : ‖z - center‖ = p z - p center := by
    simpa [p, mul_sub] using congrArg re hdir
  rw [hdir', hmean]
  exact (sub_le_sub_right (T.le_max' _ hzT) _).trans hb
