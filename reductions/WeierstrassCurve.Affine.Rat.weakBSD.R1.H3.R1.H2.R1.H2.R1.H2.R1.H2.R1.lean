import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Assemble the normalized character completions by a finite Fourier sum over
unit numerators. The hypotheses are absolute convergence and the vertical
weight-two transformation of the original q-series at unit cusps. Mellin
transformation first gives entire additive completions. Real coefficients
identify conjugate numerators, and inversion of the unit index gives the
uniform sign in the character formulation. The ancestor's Gauss-sum formula
applies at all frequencies, including nonunits and imprimitive characters.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Filter Set MeasureTheory Asymptotics
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1
open scoped ComplexConjugate Topology

/-- Absolute convergence of the untwisted series on the registered half-plane. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Only the vertical transformation law at unit cusps, with opposite
numerator given by negative inversion. This does not assume any analytic
continuation, either additive or multiplicative. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∃ N : ℕ, 0 < N ∧ ∀ (q : ℕ) [NeZero q], N ∣ q →
    let K := fun u : (ZMod q)ˣ ↦ additiveKernel_ex.choose
      (fun n ↦ (E.LFunction n : ℂ)) ((u.val.val : ℝ) / q)
    ∀ (u : (ZMod q)ˣ) (t : ℝ), 0 < t →
      K ((-1 : (ZMod q)ˣ) * u⁻¹) t = reflectKernel_ex.choose ((q : ℝ)^2) (K u) t

/-- The reflected kernel inherits decay to arbitrary order at zero. -/
lemma decay_of_reflect {K J : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hK : K =O[atTop] (fun y : ℝ ↦ Real.exp (-(2 * Real.pi) * y)))
    (hEq : ∀ y : ℝ, 0 < y → J y = reflectKernel_ex.choose c K y) (M : ℕ) :
    J =O[𝓝[>] (0:ℝ)] (fun t : ℝ ↦ t ^ (M : ℝ)) := by
  let φ := fun t : ℝ ↦ 1/(c*t)
  have hφ : Tendsto φ (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hc)).congr fun t ↦ ?_
    simp [φ, one_div, mul_comm]
  have hpow : K =O[atTop] (fun y : ℝ ↦ y ^ (-((M : ℝ) + 2))) :=
    hK.trans (isLittleO_exp_neg_mul_rpow_atTop (show 0 < 2 * Real.pi by positivity) _).isBigO
  obtain ⟨B, -, hB⟩ := (hpow.comp_tendsto hφ).exists_pos
  refine IsBigO.of_bound (B * c ^ (M+1)) ?_
  filter_upwards [hB.bound, self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht ht'
  have hp : 0 < t := ht'
  have hpt : 0 < φ t := by dsimp [φ]; positivity
  change ‖K (φ t)‖ ≤ B * ‖(φ t) ^ (-((M : ℝ) + 2))‖ at ht
  rw [hEq t hp, reflectKernel_apply hc K hp, norm_div, norm_neg,
    Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpt.le _), Real.rpow_neg hpt.le,
    show (M:ℝ)+2 = ((M+2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]
  dsimp [φ]
  rw [one_div, inv_pow, inv_inv, mul_pow, pow_succ t (M+1), pow_succ t M, pow_succ c M,
    pow_succ c (M+1)]
  field_simp
  ring

lemma normalized_reflect (q : ℝ) (hq : 0 < q) (L M : ℂ → ℂ)
    (h : ∀ s, M s = -((q^2:ℝ):ℂ) ^ (1-s) * L (2-s)) (s : ℂ) :
    (q:ℂ) ^ (2-s-1) * L (2-s) = -((q:ℂ) ^ (s-1) * M s) := by
  have hq' : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hs : ((q^2:ℝ):ℂ) ^ (1-s) = (q:ℂ) ^ (2*(1-s)) := by
    simpa only [Real.rpow_two, ofReal_ofNat] using
      (Complex.cpow_mul_ofReal_nonneg hq.le (2:ℝ) (1-s)).symm
  rw [h, hs, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← Complex.cpow_add _ _ hq']
  congr 2
  ring

set_option maxHeartbeats 450000 in
lemma additive_family (conv : H1) (reflect : H2) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
  ∃ N : ℕ, 0 < N ∧ ∀ (q : ℕ) [NeZero q], N ∣ q →
    ∃ A : (ZMod q)ˣ → ℂ → ℂ,
      (∀ u : (ZMod q)ˣ, Differentiable ℂ (A u)) ∧
      (∀ (u : (ZMod q)ˣ) (s : ℂ), 3 / 2 < s.re →
        A u s = (q : ℂ) ^ (s - 1) * (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s) *
          LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * u.val)) s) ∧
      ∀ (u : (ZMod q)ˣ) (s : ℂ), A u (2 - s) = - A ((-1 : (ZMod q)ˣ) * u⁻¹) s := by
  obtain ⟨N,hN,hR⟩ := reflect E
  refine ⟨N,hN,?_⟩
  intro q _ hq
  let a : ℕ → ℂ := fun n ↦ E.LFunction n
  let r : (ZMod q)ˣ → ℝ := fun u ↦ (u.val.val : ℝ)/q
  let K (u : (ZMod q)ˣ) := additiveKernel_ex.choose a (r u)
  let inv (u : (ZMod q)ˣ) := (-1 : (ZMod q)ˣ)*u⁻¹
  have hR' (u) (t : ℝ) (ht : 0 < t) : K (inv u) t =
      reflectKernel_ex.choose ((q:ℝ)^2) (K u) t := hR q hq u t ht
  have ha : a 0 = 0 := by simp [a]
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqC : NeZero (q:ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  have hsum (b : ℝ) (hb : 3/2 < b) : Summable (fun n : ℕ ↦ ‖a n‖ / (n:ℝ)^b) := by
    apply (conv E (b:ℂ) (by simpa using hb)).norm.congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha]
    · simp [hn, a]
  have htop (u) : K u =O[atTop] (fun y : ℝ ↦ Real.exp (-(2 * Real.pi) * y)) :=
    isBigO_additiveKernel_atTop ha (by norm_num) le_rfl (hsum 2 (by norm_num)) _
  have hcont (u) : ContinuousOn (K u) (Ioi 0) :=
    continuousOn_additiveKernel ha (by norm_num) le_rfl (hsum 2 (by norm_num)) _
  have hinv (u : (ZMod q)ˣ) : inv (inv u) = u := by
    simp [inv]
  let M (u : (ZMod q)ˣ) := mellin (K u)
  let A (u : (ZMod q)ˣ) (s : ℂ) := (q:ℂ) ^ (s-1) * M u s
  refine ⟨A, ?_, ?_, ?_⟩
  · intro u
    apply Differentiable.mul
    · intro z
      exact (differentiableAt_const_cpow_of_neZero (q:ℂ) (z-1)).comp z (by fun_prop :
        DifferentiableAt ℂ (fun s : ℂ ↦ s-1) z)
    · intro s
      obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
      have he (y) (hy : 0 < y) : K u y = reflectKernel_ex.choose ((q:ℝ)^2) (K (inv u)) y := by
        simpa only [hinv] using hR' (inv u) y hy
      have hd := decay_of_reflect (by positivity : 0 < (q:ℝ)^2) (htop (inv u)) he n
      exact mellin_differentiableAt_of_isBigO_rpow_exp (b := -(n:ℝ)) (by positivity : 0 < 2*Real.pi)
        ((hcont u).locallyIntegrableOn measurableSet_Ioi) (htop u)
        (by simpa only [neg_neg] using hd) (by linarith)
  · intro u s hs
    let b := min (2:ℝ) ((s.re + 3/2)/2)
    have hb : 3/2 < b := lt_min (by norm_num) (by linarith)
    have hb' : b < s.re := (min_le_right _ _).trans_lt (by linarith)
    have he := mellin_additiveKernel ha (by linarith) (min_le_left _ _) (hsum b hb) (r u) hb'
    change (q:ℂ)^(s-1) * M u s = _
    rw [show M u s = _ from he, completedAdditiveL_ex.choose_spec, ← mul_assoc]
    apply congrArg (fun b : ℕ → ℂ ↦ ((q:ℂ) ^ (s-1) *
      (((2*Real.pi:ℝ):ℂ)^(-s) * Gamma s)) * LSeries b s)
    funext n
    rw [additiveTwist_ex.choose_spec, ← ZMod.natCast_zmod_val u.val, ← Int.cast_natCast u.val.val,
      phase_int]
    simp [r, a]
  · intro u s
    have hM (z : ℂ) : M (inv u) z = -(((q:ℝ)^2:ℝ):ℂ)^(1-z) * M u (2-z) := by
      change mellin (K (inv u)) z = _
      calc
        _ = mellin (reflectKernel_ex.choose ((q:ℝ)^2) (K u)) z := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          dsimp only
          rw [hR' u y hy]
        _ = _ := mellin_reflectKernel (by positivity) (K u) z
    exact normalized_reflect q hqr _ _ hM s

lemma phase_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle a)).symm

lemma conjugate_additive {q : ℕ} [NeZero q] (a : ℕ → ℤ) (u : (ZMod q)ˣ) (s : ℂ) :
    conj (LSeries (fun n : ℕ ↦ (a n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * u.val)) (conj s)) =
      LSeries (fun n : ℕ ↦ (a n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * ((-1 : (ZMod q)ˣ) * u).val)) s := by
  rw [LSeries, Complex.conj_tsum, LSeries]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  simp only [LSeries.term, if_neg hn, map_div₀, map_mul, map_intCast, phase_neg]
  rw [← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    map_natCast]
  simp [mul_neg]

lemma additive_conjugacy {q : ℕ} [NeZero q] (a : ℕ → ℤ) (A : (ZMod q)ˣ → ℂ → ℂ)
    (hA : ∀ u, Differentiable ℂ (A u))
    (hS : ∀ (u : (ZMod q)ˣ) (s : ℂ), 3 / 2 < s.re →
        A u s = (q : ℂ) ^ (s - 1) * (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s) *
          LSeries (fun n : ℕ ↦ (a n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * u.val)) s)
    (u : (ZMod q)ˣ) (s : ℂ) : A ((-1 : (ZMod q)ˣ) * u) s = conj (A u (conj s)) := by
  have hd : Differentiable ℂ (fun z ↦ conj (A u (conj z))) :=
    fun z ↦ differentiableAt_conj_conj_iff.mpr ((hA u).differentiableAt (x := conj z))
  exact congrFun (unique_right (hA _) hd (by
    intro z hz
    rw [hS _ z hz, hS u (conj z) (by simpa using hz), map_mul, map_mul, map_mul,
      conjugate_additive, ← Complex.Gamma_conj]
    have hq := conj_real_power (q:ℝ) (Nat.cast_nonneg q) (conj z - 1)
    have hp := conj_real_power (2 * Real.pi) (by positivity) (-(conj z))
    rw [Complex.ofReal_natCast, map_sub, conj_conj, map_one] at hq
    rw [map_neg, conj_conj] at hp
    rw [hq,hp,conj_conj])) s

lemma sum_unit_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ u : (ZMod q)ˣ, χ u.val * ZMod.stdAddChar ((n : ZMod q) * u.val)) =
      gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
  rw [gaussSum]
  classical
  let w (x : ZMod q) := χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x
  change (∑ u : (ZMod q)ˣ, w u.val) = ∑ x : ZMod q, w x
  have h0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ ¬IsUnit x), w x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [w, χ.map_nonunit hx, zero_mul]
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ IsUnit x), w x) +
      (∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ ¬IsUnit x), w x) = ∑ x : ZMod q, w x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit w
  rw [h0, add_zero] at hsplit
  rw [← hsplit]
  refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ u.val)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩) ?_ ?_ ?_
  · intro x hx y hy hxy
    exact Units.ext hxy
  · intro x hx
    have hu := (Finset.mem_filter.mp hx).2
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  · intro u hu
    rfl

lemma phase_summable {q : ℕ} [NeZero q] {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (u : (ZMod q)ˣ) :
    LSeriesSummable (fun n : ℕ ↦ a n * ZMod.stdAddChar ((n : ZMod q) * u.val)) s := by
  apply Summable.of_norm
  refine ha.norm.congr fun n ↦ ?_
  simp only [LSeries.norm_term_eq, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

lemma Fourier_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    (∑ u : (ZMod q)ˣ, χ u.val * LSeries (fun n : ℕ ↦ a n *
      ZMod.stdAddChar ((n : ZMod q) * u.val)) s) =
    LSeries (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) s := by
  let b (u : (ZMod q)ˣ) (n : ℕ) := a n * ZMod.stdAddChar ((n : ZMod q) * u.val)
  have he : (∑ u : (ZMod q)ˣ, χ u.val • b u) =
      (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, ← mul_left_comm (a n),
      ← Finset.mul_sum, sum_unit_gauss]
  have h := congrArg (fun f : ℕ → ℂ ↦ LSeries f s) he
  rw [LSeries_sum (fun u _ ↦ (phase_summable ha u).smul (χ u.val))] at h
  simpa only [LSeries_smul, smul_eq_mul, b] using h

lemma assemble_reflection {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : (ZMod q)ˣ → ℂ → ℂ)
    (hC : ∀ (u : (ZMod q)ˣ) s, A ((-1 : (ZMod q)ˣ)*u) s = conj (A u (conj s)))
    (hR : ∀ (u : (ZMod q)ˣ) s, A u (2-s) = -A ((-1 : (ZMod q)ˣ)*u⁻¹) s)
    (s : ℂ) : (∑ u : (ZMod q)ˣ, χ u.val * A u (2 - conj s)) =
      -conj (∑ u : (ZMod q)ˣ, χ u.val * A u s) := by
  simp only [hR, hC, conj_conj, map_sum, map_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1
  calc
    (∑ u : (ZMod q)ˣ, χ u.val * conj (A u⁻¹ s)) =
        ∑ u : (ZMod q)ˣ, χ u⁻¹.val * conj (A u s) := by
      exact Fintype.sum_equiv (Equiv.inv ((ZMod q)ˣ)) _ _ (fun u ↦ by simp)
    _ = _ := Finset.sum_congr rfl fun u hu ↦ by
      rw [char_conj_of_inverse (u := u.val) (v := (u⁻¹).val) u.mul_inv χ]

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hsum hadd E hE
  obtain ⟨N,hN,h⟩ := additive_family hsum hadd E
  refine ⟨N,hN,?_⟩
  intro q _ hq χ
  obtain ⟨A,hA,hS,hR⟩ := h q hq
  let F (s : ℂ) := ∑ u : (ZMod q)ˣ, χ u.val * A u s
  refine ⟨F, Differentiable.fun_sum (fun u _ ↦ (hA u).const_mul _), ?_, ?_⟩
  · intro s hs
    dsimp only [F]
    simp_rw [hS _ s hs, mul_left_comm (χ _), ← Finset.mul_sum, Fourier_LSeries χ (hsum E s hs)]
    congr 1
    apply congrArg (fun a : ℕ → ℂ ↦ LSeries a s)
    funext n
    rw [gauss_weight_gcd χ n]
  · exact assemble_reflection χ A (additive_conjugacy (fun n ↦ E.LFunction n) A hA hS) hR

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
