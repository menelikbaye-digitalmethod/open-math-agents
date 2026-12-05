import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
The referee's lemniscate example reported by A. W. Goodman in On the convexity
of the level curves of a polynomial, p. 361 (doi:10.1090/S0002-9939-1966-0188408-3).
Based on @amp2600's merged proof (#1054). The component image is relatively closed
in the target disk by the polynomial closed-map theorem. The convexity argument
uses the limiting endpoints of the two rays.
-/

namespace OMA.Erdos1047Referee

open Set Metric Polynomial

noncomputable def curvePolynomial : ℂ[X] := X * (X ^ 5 - 1)

theorem eval_curvePolynomial (z : ℂ) : curvePolynomial.eval z = z * (z ^ 5 - 1) := by
  simp [curvePolynomial]

theorem norm_eval (z : ℂ) : ‖curvePolynomial.eval z‖ = ‖z‖ * ‖z ^ 5 - 1‖ := by
  rw [eval_curvePolynomial, norm_mul]

noncomputable def radius : ℝ := (6 : ℝ) ^ (-(1 : ℝ) / 5)

theorem radius_pos : 0 < radius := Real.rpow_pos_of_pos (by norm_num) _

theorem radius_pow : radius ^ 5 = (1 : ℝ) / 6 := by
  unfold radius
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (6 : ℝ))]
  norm_num [Real.rpow_neg_one]

theorem radius_lt_one : radius < 1 := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) h 5
  norm_num [radius_pow] at hp

theorem threshold_eq : 5 * (6 : ℝ) ^ (-(6 : ℝ) / 5) = 5 * radius / 6 := by
  rw [show -(6 : ℝ) / 5 = -(1 : ℝ) / 5 + (-1) by norm_num,
    Real.rpow_add (by norm_num : 0 < (6 : ℝ)), Real.rpow_neg_one]
  unfold radius
  ring

def region : Set ℂ := {z | ‖curvePolynomial.eval z‖ < 5 * radius / 6}

theorem continuous_eval : Continuous curvePolynomial.eval := curvePolynomial.continuous

theorem region_open : IsOpen region :=
  isOpen_lt continuous_eval.norm continuous_const

theorem norm_sub_lower (z : ℂ) : 1 - ‖z‖ ^ 5 ≤ ‖z ^ 5 - 1‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (z ^ 5)
  rw [norm_sub_rev (1 : ℂ) (z ^ 5)] at h
  simpa only [norm_one, norm_pow] using h

theorem avoids_radius {z : ℂ} (hz : z ∈ region) : ‖z‖ ≠ radius := by
  intro he
  have h := norm_sub_lower z
  rw [he, radius_pow] at h
  change ‖curvePolynomial.eval z‖ < 5 * radius / 6 at hz
  rw [norm_eval, he] at hz
  have hmul := mul_le_mul_of_nonneg_left h radius_pos.le
  linarith

theorem eval_open_map : IsOpenMap curvePolynomial.eval := by
  obtain ⟨c, hc⟩ | hopen :=
    (AnalyticOnNhd.eval_polynomial curvePolynomial).is_constant_or_isOpenMap
  · have h := (hc 0).trans (hc 2).symm
    norm_num [eval_curvePolynomial] at h
  · exact hopen

-- The image of a component is open and relatively closed in the target disk.
theorem component_has_root {z : ℂ} (hz : z ∈ region) :
    ∃ w ∈ connectedComponentIn region z, curvePolynomial.eval w = 0 := by
  let T := connectedComponentIn region z
  let D := ball (0 : ℂ) (5 * radius / 6)
  have hD (w : ℂ) : curvePolynomial.eval w ∈ D ↔ w ∈ region := by
    change dist (curvePolynomial.eval w) 0 < _ ↔ ‖curvePolynomial.eval w‖ < _
    rw [dist_zero_right]
  have hzT : z ∈ T := mem_connectedComponentIn hz
  have hTS : T ⊆ region := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (closure T ∩ region) :=
    isPreconnected_connectedComponentIn.subset_closure
      (fun _ ht => ⟨subset_closure ht, hTS ht⟩) inter_subset_left
  have hsurj : D ⊆ curvePolynomial.eval '' T := by
    refine (convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset
      (eval_open_map T region_open.connectedComponentIn) ?_ ?_
    · exact ⟨curvePolynomial.eval z, (hD z).mpr hz, ⟨z, hzT, rfl⟩⟩
    · rw [curvePolynomial.isClosedMap_eval.closure_image_eq_of_continuous continuous_eval]
      rintro _ ⟨⟨w, hw, rfl⟩, hwD⟩
      exact ⟨w, hpre.subset_connectedComponentIn
        ⟨subset_closure hzT, hz⟩ inter_subset_right ⟨hw, (hD w).mp hwD⟩, rfl⟩
  exact hsurj (mem_ball_self (by linarith [radius_pos]))

theorem same_side {z w : ℂ} (hw : w ∈ connectedComponentIn region z) :
    ‖w‖ < radius ↔ ‖z‖ < radius := by
  let T := connectedComponentIn region z
  have hz : z ∈ T :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w, hw⟩)
  have staysInside {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (hlt : ‖a‖ < radius) :
      ‖b‖ < radius :=
    isPreconnected_connectedComponentIn.gt_of_ne continuous_norm.continuousOn
      (fun _ h => avoids_radius (connectedComponentIn_subset _ _ h)) ⟨a, ha, hlt⟩ hb
  exact ⟨staysInside hw hz, staysInside hz hw⟩

def fifthRoots : Set ℂ := {z | z ^ 5 = 1}

theorem fifthRoots_eq : fifthRoots = (nthRootsFinset 5 (1 : ℂ) : Set ℂ) := by
  ext z
  exact (mem_nthRootsFinset (by norm_num : 0 < (5 : ℕ)) (1 : ℂ)).symm

theorem fifthRoots_finite : fifthRoots.Finite := by
  rw [fifthRoots_eq]
  exact Finset.finite_toSet _

theorem fifthRoots_card : fifthRoots.ncard = 5 := by
  rw [fifthRoots_eq, ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp 5 (by norm_num)).card_nthRootsFinset

theorem norm_of_fifthRoot {z : ℂ} (hz : z ^ 5 = 1) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)

noncomputable def fifthRoot (z : ℂ) : ℂ := z ^ ((5 : ℂ)⁻¹)

theorem fifthRoot_pow (z : ℂ) : (fifthRoot z) ^ 5 = z := by
  simp [fifthRoot]

noncomputable def direction (z : ℂ) : ℂ := z / fifthRoot (z ^ 5)

theorem outer_slitPlane {z : ℂ} (hz : z ∈ region) (hr : radius < ‖z‖) :
    z ^ 5 ∈ Complex.slitPlane := by
  have hd : ‖z ^ 5 - 1‖ < (5 : ℝ) / 6 := by
    change ‖curvePolynomial.eval z‖ < 5 * radius / 6 at hz
    rw [norm_eval] at hz
    by_contra! h
    have hl := mul_le_mul hr.le h (by norm_num : 0 ≤ (5 : ℝ) / 6) (norm_nonneg z)
    linarith
  have h := Complex.mem_slitPlane_of_norm_lt_one (hd.trans (by norm_num))
  rwa [show 1 + (z ^ 5 - 1) = z ^ 5 by ring] at h

-- On the outside of the separating circle, division by the principal
-- fifth root of z^5 continuously labels points by fifth roots of unity.
theorem same_outer_root {z w : ℂ} (hz : z ^ 5 = 1) (hw : w ^ 5 = 1)
    (hwT : w ∈ connectedComponentIn region z) : z = w := by
  let T := connectedComponentIn region z
  have hzS : z ∈ region := connectedComponentIn_nonempty_iff.mp ⟨w, hwT⟩
  have hzT : z ∈ T := mem_connectedComponentIn hzS
  have hslit (v : ℂ) (hv : v ∈ T) : v ^ 5 ∈ Complex.slitPlane := by
    have hvS := connectedComponentIn_subset region z hv
    have hv' : radius < ‖v‖ := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) (avoids_radius hvS).symm
      intro hvlt
      have hzlt := (same_side hv).mp hvlt
      rw [norm_of_fifthRoot hz] at hzlt
      exact (not_lt_of_ge radius_lt_one.le) hzlt
    exact outer_slitPlane hvS hv'
  have hne (v : ℂ) (hv : v ∈ T) : fifthRoot (v ^ 5) ≠ 0 := by
    intro he
    have h := fifthRoot_pow (v ^ 5)
    simp only [he, zero_pow (by decide : (5 : ℕ) ≠ 0)] at h
    exact Complex.slitPlane_ne_zero (hslit v hv) h.symm
  have hcont_aux : ContinuousOn (fun v : ℂ => fifthRoot (v ^ 5)) T := by
    intro v hv
    have hroot : ContinuousAt fifthRoot (v ^ 5) := continuousAt_cpow_const (hslit v hv)
    have hpower : ContinuousAt (fun x : ℂ => x ^ (5 : ℕ)) v := by fun_prop
    exact (hroot.comp' (f := fun x : ℂ => x ^ (5 : ℕ)) (x := v) hpower).continuousWithinAt
  have hcont : ContinuousOn direction T := continuous_id.continuousOn.div hcont_aux hne
  have hpre : IsPreconnected (direction '' T) := isPreconnected_connectedComponentIn.image _ hcont
  have hsub : direction '' T ⊆ fifthRoots := by
    rintro _ ⟨v, hv, rfl⟩
    change (v / fifthRoot (v ^ 5)) ^ 5 = 1
    rw [div_pow, fifthRoot_pow]
    exact div_self (Complex.slitPlane_ne_zero (hslit v hv))
  have hs : (direction '' T).Subsingleton := by
    intro a ha b hb
    by_contra! hab
    exact (fifthRoots_finite.subset hsub).not_infinite
      (hpre.infinite_of_nontrivial ⟨a, ha, b, hb, hab⟩)
  simpa [direction, fifthRoot, hz, hw] using hs
    (mem_image_of_mem direction hzT) (mem_image_of_mem direction hwT)

theorem root_region {z : ℂ} (hz : z ∈ insert 0 fifthRoots) : z ∈ region := by
  have h : curvePolynomial.eval z = 0 := by
    rcases mem_insert_iff.mp hz with rfl | hz
    · simp [eval_curvePolynomial]
    · change z ^ 5 = 1 at hz
      simp [eval_curvePolynomial, hz]
  change ‖curvePolynomial.eval z‖ < 5 * radius / 6
  rw [h, norm_zero]
  linarith [radius_pos]

theorem component_injective : InjOn (connectedComponentIn region) (insert 0 fifthRoots) := by
  intro z hz w hw he
  have hwT : w ∈ connectedComponentIn region z := he ▸ mem_connectedComponentIn (root_region hw)
  have hside := same_side hwT
  rcases mem_insert_iff.mp hz with rfl | hz
  · rcases mem_insert_iff.mp hw with rfl | hw
    · rfl
    · have h := hside.mpr (by simpa using radius_pos)
      rw [norm_of_fifthRoot hw] at h
      linarith [radius_lt_one]
  · rcases mem_insert_iff.mp hw with rfl | hw
    · have h := hside.mp (by simpa using radius_pos)
      rw [norm_of_fifthRoot hz] at h
      linarith [radius_lt_one]
    · exact same_outer_root hz hw hwT

theorem component_card : (Erdos1047.componentsIn region).ncard = 6 := by
  have himage : Erdos1047.componentsIn region = connectedComponentIn region '' insert 0 fifthRoots := by
    ext T
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hp⟩ := component_has_root hz
      have hroot : w ∈ insert 0 fifthRoots := by
        rw [eval_curvePolynomial, mul_eq_zero, sub_eq_zero] at hp
        exact mem_insert_iff.mpr hp
      exact ⟨w, hroot, (connectedComponentIn_eq hw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, root_region hw, rfl⟩
  rw [himage, component_injective.ncard_image,
    ncard_insert_of_notMem (by simp [fifthRoots]) fifthRoots_finite, fifthRoots_card]

-- The factor has a double zero at the critical radius.
theorem radial_lt {t : ℝ} (ht : 0 ≤ t) (htr : t < radius) :
    t - t ^ 6 < 5 * radius / 6 := by
  have hgap : 0 < (radius - t) ^ 2 *
      (t ^ 4 + 2 * radius * t ^ 3 + 3 * radius ^ 2 * t ^ 2 +
        4 * radius ^ 3 * t + 5 * radius ^ 4) := by
    have hr : 0 < radius := radius_pos
    have hd : 0 < radius - t := sub_pos.mpr htr
    positivity
  have heq : 5 * radius / 6 - (t - t ^ 6) = (radius - t) ^ 2 *
      (t ^ 4 + 2 * radius * t ^ 3 + 3 * radius ^ 2 * t ^ 2 +
        4 * radius ^ 3 * t + 5 * radius ^ 4) := by
    linear_combination (6 * t - 5 * radius) * radius_pow
  rwa [← heq, sub_pos] at hgap

theorem critical_point_mem_closure {ζ : ℂ} (hζ : ζ ^ 5 = 1) :
    (radius : ℂ) * ζ ∈ closure (connectedComponentIn region 0) := by
  let ray : ℝ → ℂ := fun t => (t : ℂ) * ζ
  have hc : Continuous ray := Complex.continuous_ofReal.mul_const ζ
  have hsub : ray '' Ico 0 radius ⊆ region := by
    rintro _ ⟨t, ht, rfl⟩
    have htp : t ^ 5 ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ ht.1 (ht.2.trans radius_lt_one).le 5
    change ‖curvePolynomial.eval ((t : ℂ) * ζ)‖ < 5 * radius / 6
    rw [norm_eval, norm_mul, norm_of_fifthRoot hζ, mul_one, mul_pow, hζ, mul_one]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr htp)]
    linarith only [radial_lt ht.1 ht.2]
  have hzero : (0 : ℂ) ∈ ray '' Ico 0 radius :=
    ⟨0, ⟨le_rfl, radius_pos⟩, by simp [ray]⟩
  have hpre : IsPreconnected (ray '' Ico 0 radius) :=
    isPreconnected_Ico.image ray hc.continuousOn
  have hr : radius ∈ closure (Ico 0 radius) := by
    rw [closure_Ico radius_pos.ne]
    exact right_mem_Icc.mpr radius_pos.le
  exact closure_mono (hpre.subset_connectedComponentIn hzero hsub)
    (mem_closure_image hc.continuousAt hr)

theorem norm_eval_neg_real {b : ℝ} (hb : 0 ≤ b) :
    ‖curvePolynomial.eval ((-b : ℝ) : ℂ)‖ = b * (b ^ 5 + 1) := by
  rw [norm_eval]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_neg, abs_of_nonneg hb, show (-b)^5 - 1 = -(b^5 + 1) by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ b ^ 5 + 1)]

-- Two adjacent critical points about the negative real axis have a
-- midpoint outside even the closed sublevel set.
theorem component_zero_nonconvex : ¬ Convex ℝ (connectedComponentIn region 0) := by
  let ζ : ℂ := Complex.exp ((↑(4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)
  have hζ : ζ ^ 5 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_nat_mul_two_pi_mul_I 2 using 2
    push_cast
    ring
  let η : ℂ := (starRingEnd ℂ) ζ
  have hη : η ^ 5 = 1 := by
    change ((starRingEnd ℂ) ζ) ^ 5 = 1
    rw [← map_pow, hζ, map_one]
  let c := Real.cos (Real.pi / 5)
  have hrec : ζ.re = -c := by
    dsimp [ζ, c]
    rw [Complex.exp_ofReal_mul_I_re, show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring,
      Real.cos_pi_sub]
  have hc : (4 : ℝ) / 5 < c := by
    dsimp [c]
    rw [Real.cos_pi_div_five]
    have hn : (11 : ℝ) / 5 < Real.sqrt 5 := by
      rw [Real.lt_sqrt] <;> norm_num
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hc6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hc.le 6
  have hbound : (5 : ℝ) / 6 < c * ((1 / 6) * c ^ 5 + 1) := by
    norm_num at hc6
    nlinarith only [hc, hc6]
  intro hconv
  have hmid := hconv.closure (critical_point_mem_closure hζ)
    (critical_point_mem_closure hη) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmean : (1 / 2 : ℝ) • ((radius : ℂ) * ζ) + (1 / 2 : ℝ) • ((radius : ℂ) * η) =
      ((-(radius * c) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [η, Complex.mul_re, hrec]
      ring
    · simp [η, Complex.mul_im]
  rw [hmean] at hmid
  have hclosed : IsClosed {w : ℂ | ‖curvePolynomial.eval w‖ ≤ 5 * radius / 6} :=
    isClosed_le continuous_eval.norm continuous_const
  have hsub : region ⊆ {w : ℂ | ‖curvePolynomial.eval w‖ ≤ 5 * radius / 6} :=
    fun w hw => (show ‖curvePolynomial.eval w‖ < _ from hw).le
  have hmem := closure_minimal ((connectedComponentIn_subset region 0).trans hsub) hclosed hmid
  change ‖curvePolynomial.eval ((-(radius * c) : ℝ) : ℂ)‖ ≤ 5 * radius / 6 at hmem
  rw [norm_eval_neg_real (mul_nonneg radius_pos.le hc0), mul_pow, radius_pow] at hmem
  have hh := mul_lt_mul_of_pos_left hbound radius_pos
  nlinarith only [hh, hmem]

end OMA.Erdos1047Referee

theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.referee := by
  open OMA.Erdos1047Referee in
    rw [threshold_eq]
    change (Erdos1047.componentsIn region).ncard = 6 ∧
      ∃ t ∈ Erdos1047.componentsIn region, ¬ Convex ℝ t
    exact ⟨component_card, connectedComponentIn region 0, ⟨0, root_region (by simp), rfl⟩,
      component_zero_nonconvex⟩
