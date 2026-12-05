import OMAStatements.S_mo_448354
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Card

/-!
Proof of `OMA.S_mo_448354.main` (MathOverflow 448354 — Number of spatial critical points of a
solution to the heat equation in higher dimensions).

On the 2-sphere `S² ⊂ ℝ³` (`n = 2`), consider the two homogeneous harmonic polynomials:
  `P₁(x, y, z) = 4 x`                         (degree 1, eigenvalue `λ₁ = 2`)
  `P₃(x, y, z) = 11 x³ - 29 x y² - 4 x z²`    (degree 3, eigenvalue `λ₃ = 12`).
The exact solution to the heat equation `∂_t u = Δ_{S²} u` on `S² × [0, ∞)` is:
  `u(p, t) = exp(-2t) P₁(p) + exp(-12t) P₃(p)`.

On `S²` (`x² + y² + z² = 1`), `exp(12t) u(p, t) = ε(t) x + 15 x³ - 25 x y²`, where
`ε(t) = 4 (exp(10t) - 1)`.
1. At `t = 0` (`ε = 0`), the spatial critical points on `S²` are contained in an explicit 8-point
   set: the 2 degenerate monkey saddles `(0, 0, ±1)`, the 2 equatorial points `(±1, 0, 0)`, and
   the 4 equatorial points `(±√(5/24), ±√(19/24), 0)`. Thus `(criticalPoints (u 0)).encard ≤ 8`.
2. At `t₁ = log(13/4) / 10 > 0` (`ε = 9`), each monkey saddle splits into two non-degenerate
   saddles `(0, ±3/5, ±4/5)`, yielding **exactly 10** distinct spatial critical points on `S²`:
   `(0, ±3/5, ±4/5)` (4 points), `(±1, 0, 0)` (2 points), and `(±√(2/15), ±√(13/15), 0)` (4 points).
   Thus `(criticalPoints (u t₁)).Finite` and `(criticalPoints (u t₁)).encard = 10 > 8`.
-/

namespace OMA.P_mo_448354

open OMA.S_mo_448354
open scoped RealInnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Sphere 2

private noncomputable def eVec (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

private noncomputable def P1 (q : E3) : ℝ := 4 * q 0

private noncomputable def P3 (q : E3) : ℝ :=
  11 * (q 0) ^ 3 - 29 * (q 0) * (q 1) ^ 2 - 4 * (q 0) * (q 2) ^ 2

private noncomputable def gPow (α : ℝ) (q : E3) : ℝ := (‖q‖ ^ 2) ^ α

private noncomputable def uSol (t : ℝ) (p : S2) : ℝ :=
  Real.exp (-2 * t) * P1 p + Real.exp (-12 * t) * P3 p

private noncomputable def uExt (t : ℝ) (q : E3) : ℝ :=
  Real.exp (-2 * t) * (gPow (-(1 / 2 : ℝ)) q * P1 q) +
  Real.exp (-12 * t) * (gPow (-(3 / 2 : ℝ)) q * P3 q)

private lemma inner_eVec (q : E3) (i : Fin 3) :
    @inner ℝ E3 _ q (eVec i) = q i := by
  rw [eVec, EuclideanSpace.inner_single_right]
  simp

private lemma innerSL_eVec_apply (i : Fin 3) (q : E3) :
    innerSL ℝ (eVec i) q = q i := by
  rw [innerSL_apply_apply, real_inner_comm, inner_eVec]

private lemma norm_sq_eq_E3 (q : E3) : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma gPow_eq_inv_pow {k : ℕ} {q : E3} (hq : q ≠ 0) :
    gPow (-(k : ℝ) / 2) q = (‖q‖⁻¹) ^ k := by
  have hr : 0 < ‖q‖ := norm_pos_iff.2 hq
  unfold gPow
  rw [← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_mul (le_of_lt hr)]
  have hexp : ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (le_of_lt hr), Real.rpow_natCast, inv_pow]

private lemma radialExt_uSol_eq_uExt (t : ℝ) {q : E3} (hq : q ≠ 0) :
    radialExt (uSol t) q = uExt t q := by
  unfold radialExt uSol uExt P1 P3
  rw [dif_neg hq]
  have h1 : gPow (-(1 / 2 : ℝ)) q = ‖q‖⁻¹ := by
    have h := gPow_eq_inv_pow (k := 1) hq
    have he : (-(1 : ℕ) : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
    rw [he, pow_one] at h
    exact h
  have h3 : gPow (-(3 / 2 : ℝ)) q = (‖q‖⁻¹) ^ 3 := by
    have h := gPow_eq_inv_pow (k := 3) hq
    have he : (-(3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) := by norm_num
    rw [he] at h
    exact h
  rw [h1, h3]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma radialExt_uSol_eventuallyEq (t : ℝ) {q : E3} (hq : q ≠ 0) :
    radialExt (uSol t) =ᶠ[𝓝 q] uExt t := by
  have hmem : ({(0 : E3)}ᶜ : Set E3) ∈ 𝓝 q := isOpen_compl_singleton.mem_nhds hq
  filter_upwards [hmem] with y hy
  exact radialExt_uSol_eq_uExt t hy

private lemma contDiffOn_gPow (α : ℝ) : ContDiffOn ℝ 2 (gPow α) {(0 : E3)}ᶜ := by
  have heq : Set.EqOn (gPow α) (fun q : E3 => (@inner ℝ E3 _ q q) ^ α) {(0 : E3)}ᶜ := by
    intro q _
    simp [gPow]
  refine (ContDiffOn.rpow_const_of_ne ?_ ?_).congr heq
  · exact (contDiff_id.inner ℝ contDiff_id).contDiffOn
  · intro q hq
    rw [real_inner_self_eq_norm_sq]
    exact ne_of_gt (sq_pos_of_pos (norm_pos_iff.2 hq))

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ 2 (fun q : E3 => q i) := by
  have heq : (fun q : E3 => q i) = fun q : E3 => innerSL ℝ (eVec i) q := by
    ext q
    exact (innerSL_eVec_apply i q).symm
  rw [heq]
  exact (innerSL ℝ (eVec i)).contDiff

private lemma contDiffOn_radialExt_uSol (t : ℝ) :
    ContDiffOn ℝ 2 (radialExt (uSol t)) {(0 : E3)}ᶜ := by
  have hP1 : ContDiff ℝ 2 P1 := contDiff_const.mul (contDiff_coord 0)
  have hP3 : ContDiff ℝ 2 P3 :=
    ((contDiff_const.mul ((contDiff_coord 0).pow 3)).sub
      ((contDiff_const.mul (contDiff_coord 0)).mul ((contDiff_coord 1).pow 2))).sub
      ((contDiff_const.mul (contDiff_coord 0)).mul ((contDiff_coord 2).pow 2))
  have huExt : ContDiffOn ℝ 2 (uExt t) {(0 : E3)}ᶜ :=
    (contDiffOn_const.mul ((contDiffOn_gPow _).mul hP1.contDiffOn)).add
      (contDiffOn_const.mul ((contDiffOn_gPow _).mul hP3.contDiffOn))
  exact huExt.congr (fun q hq => radialExt_uSol_eq_uExt t hq)

private lemma hasFDerivAt_coord (i : Fin 3) (q : E3) :
    HasFDerivAt (fun y : E3 => y i) (innerSL ℝ (eVec i)) q := by
  have heq : (fun y : E3 => y i) = fun y : E3 => innerSL ℝ (eVec i) y := by
    ext y
    exact (innerSL_eVec_apply i y).symm
  rw [heq]
  exact (innerSL ℝ (eVec i)).hasFDerivAt

private lemma hasFDerivAt_norm_sq_E3 (q : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
  have h := (hasFDerivAt_id q).inner (𝕜 := ℝ) (hasFDerivAt_id q)
  have hf : (fun y : E3 => @inner ℝ E3 _ y y) = fun y : E3 => ‖y‖ ^ 2 := by
    ext y
    exact real_inner_self_eq_norm_sq y
  simpa [hf, two_mul, real_inner_comm] using h.congr_fderiv (by
    ext v
    simp [real_inner_comm, two_mul])

private lemma hasFDerivAt_gPow (α : ℝ) {q : E3} (hq : q ≠ 0) :
    HasFDerivAt (gPow α) ((2 * α * (‖q‖ ^ 2) ^ (α - 1)) • innerSL ℝ q) q := by
  have hpos : ‖q‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.2 hq))
  have hrpow : HasDerivAt (fun s : ℝ => s ^ α) (α * (‖q‖ ^ 2) ^ (α - 1)) (‖q‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos)
  have hcomp := hrpow.comp_hasFDerivAt q (hasFDerivAt_norm_sq_E3 q)
  refine hcomp.congr_fderiv ?_
  ext v
  simp
  ring

private lemma hasFDerivAt_P1 (q : E3) :
    HasFDerivAt P1 ((4 : ℝ) • innerSL ℝ (eVec 0)) q :=
  (hasFDerivAt_coord 0 q).const_mul 4

private lemma hasFDerivAt_P3 (q : E3) :
    HasFDerivAt P3
      ((33 * (q 0) ^ 2 - 29 * (q 1) ^ 2 - 4 * (q 2) ^ 2) • innerSL ℝ (eVec 0) +
       (-58 * q 0 * q 1) • innerSL ℝ (eVec 1) +
       (-8 * q 0 * q 2) • innerSL ℝ (eVec 2)) q := by
  have h0 := hasFDerivAt_coord 0 q
  have h1 := hasFDerivAt_coord 1 q
  have h2 := hasFDerivAt_coord 2 q
  have ht1 : HasFDerivAt (fun y : E3 => 11 * (y 0) ^ 3)
      ((33 * (q 0) ^ 2) • innerSL ℝ (eVec 0)) q := by
    have h := ((h0.pow 3).const_mul 11)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have ht2 : HasFDerivAt (fun y : E3 => 29 * (y 0) * (y 1) ^ 2)
      ((29 * (q 1) ^ 2) • innerSL ℝ (eVec 0) + (58 * q 0 * q 1) • innerSL ℝ (eVec 1)) q := by
    have h := (h0.const_mul 29).mul (h1.pow 2)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have ht3 : HasFDerivAt (fun y : E3 => 4 * (y 0) * (y 2) ^ 2)
      ((4 * (q 2) ^ 2) • innerSL ℝ (eVec 0) + (8 * q 0 * q 2) • innerSL ℝ (eVec 2)) q := by
    have h := (h0.const_mul 4).mul (h2.pow 2)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have hall := (ht1.sub ht2).sub ht3
  refine hall.congr_fderiv ?_
  ext v
  simp
  ring

private lemma hasFDerivAt_gPow_mul {α : ℝ} {P : E3 → ℝ} {P' : E3 →L[ℝ] ℝ} {q : E3}
    (hq : q ≠ 0) (hP : HasFDerivAt P P' q) :
    HasFDerivAt (fun y : E3 => gPow α y * P y)
      ((2 * α * (‖q‖ ^ 2) ^ (α - 1) * P q) • innerSL ℝ q + gPow α q • P') q := by
  have h := (hasFDerivAt_gPow α hq).mul hP
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

private lemma fderiv_uExt_apply (t : ℝ) {q : E3} (hq : q ≠ 0) (i : Fin 3) :
    fderiv ℝ (uExt t) q (eVec i) =
      Real.exp (-2 * t) *
        (-((‖q‖ ^ 2) ^ (-(3 / 2 : ℝ))) * P1 q * q i +
          gPow (-(1 / 2 : ℝ)) q * (4 * (if i = 0 then (1 : ℝ) else 0))) +
      Real.exp (-12 * t) *
        (-3 * (‖q‖ ^ 2) ^ (-(5 / 2 : ℝ)) * P3 q * q i +
          gPow (-(3 / 2 : ℝ)) q *
            ((33 * (q 0) ^ 2 - 29 * (q 1) ^ 2 - 4 * (q 2) ^ 2) * (if i = 0 then (1 : ℝ) else 0) +
             (-58 * q 0 * q 1) * (if i = 1 then (1 : ℝ) else 0) +
             (-8 * q 0 * q 2) * (if i = 2 then (1 : ℝ) else 0))) := by
  have h1 := (hasFDerivAt_gPow_mul (α := -(1 / 2 : ℝ)) hq (hasFDerivAt_P1 q)).const_mul
    (Real.exp (-2 * t))
  have h3 := (hasFDerivAt_gPow_mul (α := -(3 / 2 : ℝ)) hq (hasFDerivAt_P3 q)).const_mul
    (Real.exp (-12 * t))
  have hall : HasFDerivAt (uExt t) _ q := h1.add h3
  rw [hall.fderiv]
  have he_i : ∀ j : Fin 3, innerSL ℝ (eVec j) (eVec i) = if i = j then (1 : ℝ) else 0 := by
    intro j
    rw [innerSL_eVec_apply, eVec, EuclideanSpace.single, PiLp.single_apply]
    simp only [eq_comm]
  have hq_i : innerSL ℝ q (eVec i) = q i := by
    rw [innerSL_apply_apply, inner_eVec]
  have ha1 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have ha3 : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    he_i, hq_i, ha1, ha3]
  ring

private lemma second_partial_uExt_at_sphere (t : ℝ) (p : S2) (i : Fin 3) :
    fderiv ℝ (fun y : E3 => fderiv ℝ (uExt t) y (eVec i)) (p : E3) (eVec i) =
      Real.exp (-2 * t) *
        ((-1 + 3 * ((p : E3) i) ^ 2) * P1 p - 2 * (p : E3) i * (4 * (if i = 0 then (1 : ℝ) else 0))) +
      Real.exp (-12 * t) *
        ((-3 + 15 * ((p : E3) i) ^ 2) * P3 p -
          6 * (p : E3) i *
            ((33 * ((p : E3) 0) ^ 2 - 29 * ((p : E3) 1) ^ 2 - 4 * ((p : E3) 2) ^ 2) *
                (if i = 0 then (1 : ℝ) else 0) +
             (-58 * (p : E3) 0 * (p : E3) 1) * (if i = 1 then (1 : ℝ) else 0) +
             (-8 * (p : E3) 0 * (p : E3) 2) * (if i = 2 then (1 : ℝ) else 0)) +
          (66 * (p : E3) 0 * (if i = 0 then (1 : ℝ) else 0) +
           (-58 * (p : E3) 0) * (if i = 1 then (1 : ℝ) else 0) +
           (-8 * (p : E3) 0) * (if i = 2 then (1 : ℝ) else 0))) := by
  have hp_norm : ‖(p : E3)‖ = 1 := by simp
  have hp_ne : (p : E3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp_norm
    norm_num at hp_norm
  have hp_nsq : ‖(p : E3)‖ ^ 2 = 1 := by rw [hp_norm]; norm_num
  let rhs : E3 → ℝ := fun q =>
    Real.exp (-2 * t) *
      (-(gPow (-(3 / 2 : ℝ)) q) * P1 q * q i +
        gPow (-(1 / 2 : ℝ)) q * (4 * (if i = 0 then (1 : ℝ) else 0))) +
    Real.exp (-12 * t) *
      (-3 * gPow (-(5 / 2 : ℝ)) q * P3 q * q i +
        gPow (-(3 / 2 : ℝ)) q *
          ((33 * (q 0) ^ 2 - 29 * (q 1) ^ 2 - 4 * (q 2) ^ 2) * (if i = 0 then (1 : ℝ) else 0) +
           (-58 * q 0 * q 1) * (if i = 1 then (1 : ℝ) else 0) +
           (-8 * q 0 * q 2) * (if i = 2 then (1 : ℝ) else 0)))
  have hev : (fun y : E3 => fderiv ℝ (uExt t) y (eVec i)) =ᶠ[𝓝 (p : E3)] rhs := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp_ne] with y hy
    exact fderiv_uExt_apply t hy i
  rw [hev.fderiv_eq]
  have hc0 := hasFDerivAt_coord 0 (p : E3)
  have hc1 := hasFDerivAt_coord 1 (p : E3)
  have hc2 := hasFDerivAt_coord 2 (p : E3)
  have hci := hasFDerivAt_coord i (p : E3)
  have hg1 := hasFDerivAt_gPow (-(1 / 2 : ℝ)) hp_ne
  have hg3 := hasFDerivAt_gPow (-(3 / 2 : ℝ)) hp_ne
  have hg5 := hasFDerivAt_gPow (-(5 / 2 : ℝ)) hp_ne
  have hP1 := hasFDerivAt_P1 (p : E3)
  have hP3 := hasFDerivAt_P3 (p : E3)
  have hterm1a := ((hg3.neg).mul hP1).mul hci
  have hterm1b := hg1.mul (hasFDerivAt_const (4 * (if i = 0 then (1 : ℝ) else 0)) (p : E3))
  have hterm1 := (hterm1a.add hterm1b).const_mul (Real.exp (-2 * t))
  have hgradP3_0 : HasFDerivAt (fun q : E3 => 33 * (q 0) ^ 2 - 29 * (q 1) ^ 2 - 4 * (q 2) ^ 2)
      ((66 * (p : E3) 0) • innerSL ℝ (eVec 0) -
       (58 * (p : E3) 1) • innerSL ℝ (eVec 1) -
       (8 * (p : E3) 2) • innerSL ℝ (eVec 2)) (p : E3) := by
    have h := (((hc0.pow 2).const_mul 33).sub ((hc1.pow 2).const_mul 29)).sub
      ((hc2.pow 2).const_mul 4)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have hgradP3_1 : HasFDerivAt (fun q : E3 => -58 * q 0 * q 1)
      ((-58 * (p : E3) 1) • innerSL ℝ (eVec 0) + (-58 * (p : E3) 0) • innerSL ℝ (eVec 1)) (p : E3) := by
    have h := (hc0.const_mul (-58)).mul hc1
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have hgradP3_2 : HasFDerivAt (fun q : E3 => -8 * q 0 * q 2)
      ((-8 * (p : E3) 2) • innerSL ℝ (eVec 0) + (-8 * (p : E3) 0) • innerSL ℝ (eVec 2)) (p : E3) := by
    have h := (hc0.const_mul (-8)).mul hc2
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  have hgradP3_i := ((hgradP3_0.mul (hasFDerivAt_const (if i = 0 then (1 : ℝ) else 0) (p : E3))).add
    (hgradP3_1.mul (hasFDerivAt_const (if i = 1 then (1 : ℝ) else 0) (p : E3)))).add
    (hgradP3_2.mul (hasFDerivAt_const (if i = 2 then (1 : ℝ) else 0) (p : E3)))
  have hterm3a := ((hg5.const_mul (-3)).mul hP3).mul hci
  have hterm3b := hg3.mul hgradP3_i
  have hterm3 := (hterm3a.add hterm3b).const_mul (Real.exp (-12 * t))
  have hrhs : HasFDerivAt rhs _ (p : E3) := hterm1.add hterm3
  rw [hrhs.fderiv]
  have hnorm_e : ∀ j : Fin 3, ‖eVec j‖ = 1 := fun j => by
    simp [eVec]
  have hinner_ee : ∀ j k : Fin 3, @inner ℝ E3 _ (eVec j) (eVec k) = if j = k then (1 : ℝ) else 0 := by
    intro j k
    rw [inner_eVec, eVec, EuclideanSpace.single, PiLp.single_apply]
    simp only [eq_comm]
  have hg_one : ∀ α : ℝ, gPow α (p : E3) = 1 := by
    intro α
    simp [gPow]
  fin_cases i <;>
    simp [inner_eVec, hnorm_e, hinner_ee, hg_one, P1, P3] <;>
    ring

private lemma sphereLaplacian_uSol (t : ℝ) (p : S2) :
    sphereLaplacian (uSol t) p =
      -2 * Real.exp (-2 * t) * P1 p + (-12) * Real.exp (-12 * t) * P3 p := by
  have hp_norm : ‖(p : E3)‖ = 1 := by simp
  have hp_ne : (p : E3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp_norm
    norm_num at hp_norm
  unfold sphereLaplacian
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ (radialExt (uSol t)) y (EuclideanSpace.single i (1 : ℝ)))
        (p : E3) (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (fun y => fderiv ℝ (uExt t) y (eVec i)) (p : E3) (eVec i) := by
    intro i
    change fderiv ℝ (fun y => fderiv ℝ (radialExt (uSol t)) y (eVec i)) (p : E3) (eVec i) = _
    have hev : (fun y => fderiv ℝ (radialExt (uSol t)) y (eVec i)) =ᶠ[𝓝 (p : E3)]
        (fun y => fderiv ℝ (uExt t) y (eVec i)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp_ne] with y hy
      rw [(radialExt_uSol_eventuallyEq t hy).fderiv_eq]
    rw [hev.fderiv_eq]
  simp_rw [hterm, second_partial_uExt_at_sphere]
  rw [Fin.sum_univ_three]
  have hsq : ((p : E3) 0) ^ 2 + ((p : E3) 1) ^ 2 + ((p : E3) 2) ^ 2 = 1 := by
    rw [← norm_sq_eq_E3, hp_norm]
    norm_num
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, mul_one, mul_zero, add_zero, zero_add]
  unfold P1 P3
  linear_combination
    (3 * Real.exp (-2 * t) * (4 * (p : E3) 0) +
      15 * Real.exp (-12 * t) *
        (11 * ((p : E3) 0) ^ 3 - 29 * (p : E3) 0 * ((p : E3) 1) ^ 2 -
          4 * (p : E3) 0 * ((p : E3) 2) ^ 2)) * hsq

private lemma hasDerivAt_uSol (t : ℝ) (p : S2) :
    HasDerivAt (fun s => uSol s p) (sphereLaplacian (uSol t) p) t := by
  rw [sphereLaplacian_uSol]
  have h1 : HasDerivAt (fun s => Real.exp (-2 * s) * P1 p) (-2 * Real.exp (-2 * t) * P1 p) t := by
    have h := (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).mul_const (P1 p)
    refine h.congr_deriv ?_
    dsimp only [id]
    ring
  have h3 : HasDerivAt (fun s => Real.exp (-12 * s) * P3 p)
      ((-12) * Real.exp (-12 * t) * P3 p) t := by
    have h := (((hasDerivAt_id t).const_mul (-12 : ℝ)).exp).mul_const (P3 p)
    refine h.congr_deriv ?_
    dsimp only [id]
    ring
  exact h1.add h3

private lemma crit_iff (t : ℝ) (p : S2) :
    p ∈ criticalPoints (uSol t) ↔
      let a := (p : E3) 0
      let b := (p : E3) 1
      let c := (p : E3) 2
      let eps := 4 * (Real.exp (10 * t) - 1)
      let M := eps * a + 45 * a ^ 3 - 75 * a * b ^ 2
      (eps + 45 * a ^ 2 - 25 * b ^ 2) - M * a = 0 ∧
      -50 * a * b - M * b = 0 ∧
      -M * c = 0 := by
  have hp_norm : ‖(p : E3)‖ = 1 := by simp
  have hp_ne : (p : E3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp_norm
    norm_num at hp_norm
  have hp_nsq : ‖(p : E3)‖ ^ 2 = 1 := by rw [hp_norm]; norm_num
  have hsq : ((p : E3) 0) ^ 2 + ((p : E3) 1) ^ 2 + ((p : E3) 2) ^ 2 = 1 := by
    rw [← norm_sq_eq_E3, hp_norm]
    norm_num
  have hf_eq : fderiv ℝ (radialExt (uSol t)) (p : E3) = fderiv ℝ (uExt t) (p : E3) :=
    (radialExt_uSol_eventuallyEq t hp_ne).fderiv_eq
  have heval : ∀ i : Fin 3,
      Real.exp (12 * t) * fderiv ℝ (uExt t) (p : E3) (eVec i) =
        let a := (p : E3) 0
        let b := (p : E3) 1
        let c := (p : E3) 2
        let eps := 4 * (Real.exp (10 * t) - 1)
        let M := eps * a + 45 * a ^ 3 - 75 * a * b ^ 2
        if i = 0 then (eps + 45 * a ^ 2 - 25 * b ^ 2) - M * a
        else if i = 1 then -50 * a * b - M * b
        else -M * c := by
    have hg1 : gPow (-(1 / 2 : ℝ)) (p : E3) = 1 := by simp [gPow]
    have hg3 : gPow (-(3 / 2 : ℝ)) (p : E3) = 1 := by simp [gPow]
    have hexp1 : Real.exp (12 * t) * Real.exp (-2 * t) = Real.exp (10 * t) := by
      rw [← Real.exp_add]; ring_nf
    have hexp2 : Real.exp (12 * t) * Real.exp (-12 * t) = 1 := by
      rw [← Real.exp_add]; simp
    intro i
    fin_cases i
    · change Real.exp (12 * t) * fderiv ℝ (uExt t) (p : E3) (eVec 0) =
        (4 * (Real.exp (10 * t) - 1) + 45 * ((p : E3) 0) ^ 2 - 25 * ((p : E3) 1) ^ 2) -
          (4 * (Real.exp (10 * t) - 1) * (p : E3) 0 + 45 * ((p : E3) 0) ^ 3 -
            75 * (p : E3) 0 * ((p : E3) 1) ^ 2) * (p : E3) 0
      rw [fderiv_uExt_apply t hp_ne 0]
      simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, hp_nsq, Real.one_rpow, hg1, hg3,
        P1, P3]
      linear_combination
        (4 - 4 * ((p : E3) 0) ^ 2) * hexp1 +
        ((-3 * (11 * ((p : E3) 0) ^ 3 - 29 * (p : E3) 0 * ((p : E3) 1) ^ 2 -
            4 * (p : E3) 0 * ((p : E3) 2) ^ 2) * (p : E3) 0 +
          (33 * ((p : E3) 0) ^ 2 - 29 * ((p : E3) 1) ^ 2 - 4 * ((p : E3) 2) ^ 2))) * hexp2 +
        (12 * ((p : E3) 0) ^ 2 - 4) * hsq
    · change Real.exp (12 * t) * fderiv ℝ (uExt t) (p : E3) (eVec 1) =
        -50 * (p : E3) 0 * (p : E3) 1 -
          (4 * (Real.exp (10 * t) - 1) * (p : E3) 0 + 45 * ((p : E3) 0) ^ 3 -
            75 * (p : E3) 0 * ((p : E3) 1) ^ 2) * (p : E3) 1
      rw [fderiv_uExt_apply t hp_ne 1]
      simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, hp_nsq, Real.one_rpow, hg1, hg3,
        P1, P3]
      linear_combination
        (-4 * (p : E3) 0 * (p : E3) 1) * hexp1 +
        ((-3 * (11 * ((p : E3) 0) ^ 3 - 29 * (p : E3) 0 * ((p : E3) 1) ^ 2 -
            4 * (p : E3) 0 * ((p : E3) 2) ^ 2) * (p : E3) 1 +
          (-58 * (p : E3) 0 * (p : E3) 1))) * hexp2 +
        (12 * (p : E3) 0 * (p : E3) 1) * hsq
    · change Real.exp (12 * t) * fderiv ℝ (uExt t) (p : E3) (eVec 2) =
        -(4 * (Real.exp (10 * t) - 1) * (p : E3) 0 + 45 * ((p : E3) 0) ^ 3 -
            75 * (p : E3) 0 * ((p : E3) 1) ^ 2) * (p : E3) 2
      rw [fderiv_uExt_apply t hp_ne 2]
      simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, hp_nsq, Real.one_rpow, hg1, hg3,
        P1, P3]
      linear_combination
        (-4 * (p : E3) 0 * (p : E3) 2) * hexp1 +
        ((-3 * (11 * ((p : E3) 0) ^ 3 - 29 * (p : E3) 0 * ((p : E3) 1) ^ 2 -
            4 * (p : E3) 0 * ((p : E3) 2) ^ 2) * (p : E3) 2 +
          (-8 * (p : E3) 0 * (p : E3) 2))) * hexp2 +
        (12 * (p : E3) 0 * (p : E3) 2) * hsq
  have hexp_pos : Real.exp (12 * t) ≠ 0 := (Real.exp_pos _).ne'
  simp only [criticalPoints, Set.mem_ofPred_eq, hf_eq]
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · have := heval 0; rw [h0] at this; simpa using this.symm
    · have := heval 1; rw [h0] at this; simpa using this.symm
    · have := heval 2; rw [h0] at this; simpa using this.symm
  · rintro ⟨h0, h1, h2⟩
    ext v
    have hv : v = v 0 • eVec 0 + v 1 • eVec 1 + v 2 • eVec 2 := by
      ext j
      fin_cases j <;> simp [eVec]
    have hi0 : fderiv ℝ (uExt t) (p : E3) (eVec 0) = 0 := by
      have := heval 0; simp only [ite_true] at this
      exact (mul_eq_zero.1 (this.trans h0)).resolve_left hexp_pos
    have hi1 : fderiv ℝ (uExt t) (p : E3) (eVec 1) = 0 := by
      have := heval 1; simp only [Fin.reduceEq, ite_false, ite_true] at this
      exact (mul_eq_zero.1 (this.trans h1)).resolve_left hexp_pos
    have hi2 : fderiv ℝ (uExt t) (p : E3) (eVec 2) = 0 := by
      have := heval 2; simp only [Fin.reduceEq, ite_false] at this
      exact (mul_eq_zero.1 (this.trans h2)).resolve_left hexp_pos
    conv_lhs => rw [hv]
    simp [map_add, map_smul, hi0, hi1, hi2]

private noncomputable def mkS2 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 ![a, b, c], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnsq : ‖(WithLp.toLp 2 ![a, b, c] : E3)‖ ^ 2 = 1 := by
      rw [norm_sq_eq_E3]
      simpa using h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : E3)]⟩

private lemma mkS2_0 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ((mkS2 a b c h : S2) : E3) 0 = a := rfl

private lemma mkS2_1 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ((mkS2 a b c h : S2) : E3) 1 = b := rfl

private lemma mkS2_2 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ((mkS2 a b c h : S2) : E3) 2 = c := rfl

private lemma mkS2_mem_crit {t a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    {eps : ℝ} (heps : 4 * (Real.exp (10 * t) - 1) = eps)
    (h0 : (eps + 45 * a ^ 2 - 25 * b ^ 2) - (eps * a + 45 * a ^ 3 - 75 * a * b ^ 2) * a = 0)
    (h1 : -50 * a * b - (eps * a + 45 * a ^ 3 - 75 * a * b ^ 2) * b = 0)
    (h2 : -(eps * a + 45 * a ^ 3 - 75 * a * b ^ 2) * c = 0) :
    mkS2 a b c h ∈ criticalPoints (uSol t) := by
  rw [crit_iff]
  dsimp only
  rw [heps, mkS2_0, mkS2_1, mkS2_2]
  exact ⟨h0, h1, h2⟩

private lemma eq_mkS2 {p : S2} {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h0 : (p : E3) 0 = a) (h1 : (p : E3) 1 = b) (h2 : (p : E3) 2 = c) :
    p = mkS2 a b c h := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simpa [mkS2] using (by first | exact h0 | exact h1 | exact h2)

private lemma crit_zero_encard_le : (criticalPoints (uSol 0)).encard ≤ 8 := by
  let r5 := Real.sqrt (5 / 24)
  let r19 := Real.sqrt (19 / 24)
  have hr5 : r5 ^ 2 = 5 / 24 := Real.sq_sqrt (by norm_num)
  have hr19 : r19 ^ 2 = 19 / 24 := Real.sq_sqrt (by norm_num)
  let p1 := mkS2 0 0 1 (by norm_num)
  let p2 := mkS2 0 0 (-1) (by norm_num)
  let p3 := mkS2 1 0 0 (by norm_num)
  let p4 := mkS2 (-1) 0 0 (by norm_num)
  let p5 := mkS2 r5 r19 0 (by linarith)
  let p6 := mkS2 r5 (-r19) 0 (by linarith)
  let p7 := mkS2 (-r5) r19 0 (by linarith)
  let p8 := mkS2 (-r5) (-r19) 0 (by linarith)
  let f8 : Fin 8 → S2 := fun k =>
    match k with
    | ⟨0, _⟩ => p1
    | ⟨1, _⟩ => p2
    | ⟨2, _⟩ => p3
    | ⟨3, _⟩ => p4
    | ⟨4, _⟩ => p5
    | ⟨5, _⟩ => p6
    | ⟨6, _⟩ => p7
    | ⟨7, _⟩ => p8
  have hsub : criticalPoints (uSol 0) ⊆ Set.range f8 := by
    intro p hp
    rw [crit_iff] at hp
    simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, zero_add] at hp
    rcases hp with ⟨h0, h1, h2⟩
    set a := (p : E3) 0
    set b := (p : E3) 1
    set c := (p : E3) 2
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      have hp_norm : ‖(p : E3)‖ = 1 := by simp
      rw [← norm_sq_eq_E3, hp_norm]; norm_num
    set M := 45 * a ^ 3 - 75 * a * b ^ 2
    have hMc : M = 0 ∨ c = 0 := mul_eq_zero.1 (by linarith)
    rcases hMc with hM0 | hc0
    · rw [hM0] at h0 h1
      have hab : a = 0 ∨ b = 0 := mul_eq_zero.1 (by linarith)
      have ha0 : a = 0 := by rcases hab with ha0 | hb0; exact ha0; nlinarith [sq_nonneg a]
      have hb0 : b = 0 := by rcases hab with ha0 | hb0; nlinarith [sq_nonneg b]; exact hb0
      have hc_sq : c ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.1 hc_sq with hc | hc
      · exact ⟨0, (eq_mkS2 _ ha0 hb0 hc).symm⟩
      · exact ⟨1, (eq_mkS2 _ ha0 hb0 hc).symm⟩
    · have h1' : b * (M + 50 * a) = 0 := by linarith
      rcases mul_eq_zero.1 h1' with hb0 | hMa
      · have ha_sq : a ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.1 ha_sq with ha | ha
        · exact ⟨2, (eq_mkS2 _ ha hb0 hc0).symm⟩
        · exact ⟨3, (eq_mkS2 _ ha hb0 hc0).symm⟩
      · have hM_eq : M = -50 * a := by linarith
        rw [hM_eq] at h0
        have ha_sq : a ^ 2 = r5 ^ 2 := by
          linear_combination (h0 + 25 * hsq - 25 * c * hc0) / 120 - hr5
        have hb_sq : b ^ 2 = r19 ^ 2 := by
          linear_combination hsq - c * hc0 - ha_sq - hr5 - hr19
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha_sq with ha | ha <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb_sq with hb | hb
        · exact ⟨4, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨5, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨6, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨7, (eq_mkS2 _ ha hb hc0).symm⟩
  calc
    (criticalPoints (uSol 0)).encard ≤ (Set.range f8).encard := Set.encard_le_encard hsub
    _ = (f8 '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin 8)).encard := Set.encard_image_le f8 Set.univ
    _ = 8 := by simp

private noncomputable def sgnInt (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private noncomputable def sgnTriple (p : S2) : ℤ × ℤ × ℤ :=
  (sgnInt ((p : E3) 0), sgnInt ((p : E3) 1), sgnInt ((p : E3) 2))

private lemma crit_t1_finite_and_ge :
    let t₁ : ℝ := Real.log (13 / 4) / 10
    0 < t₁ ∧ (criticalPoints (uSol t₁)).Finite ∧ 10 ≤ (criticalPoints (uSol t₁)).encard := by
  let t₁ : ℝ := Real.log (13 / 4) / 10
  have ht₁_pos : 0 < t₁ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have heps : 4 * (Real.exp (10 * t₁) - 1) = 9 := by
    have h10 : 10 * t₁ = Real.log (13 / 4) := by dsimp [t₁]; ring
    rw [h10, Real.exp_log (by norm_num)]
    norm_num
  let r2 := Real.sqrt (2 / 15)
  let r13 := Real.sqrt (13 / 15)
  have hr2 : r2 ^ 2 = 2 / 15 := Real.sq_sqrt (by norm_num)
  have hr13 : r13 ^ 2 = 13 / 15 := Real.sq_sqrt (by norm_num)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.2 (by norm_num)
  have hr13_pos : 0 < r13 := Real.sqrt_pos.2 (by norm_num)
  let q0 := mkS2 0 (3 / 5) (4 / 5) (by norm_num)
  let q1 := mkS2 0 (3 / 5) (-(4 / 5)) (by norm_num)
  let q2 := mkS2 0 (-(3 / 5)) (4 / 5) (by norm_num)
  let q3 := mkS2 0 (-(3 / 5)) (-(4 / 5)) (by norm_num)
  let q4 := mkS2 1 0 0 (by norm_num)
  let q5 := mkS2 (-1) 0 0 (by norm_num)
  let q6 := mkS2 r2 r13 0 (by linarith)
  let q7 := mkS2 r2 (-r13) 0 (by linarith)
  let q8 := mkS2 (-r2) r13 0 (by linarith)
  let q9 := mkS2 (-r2) (-r13) 0 (by linarith)
  let f10 : Fin 10 → S2 := fun k =>
    match k with
    | ⟨0, _⟩ => q0
    | ⟨1, _⟩ => q1
    | ⟨2, _⟩ => q2
    | ⟨3, _⟩ => q3
    | ⟨4, _⟩ => q4
    | ⟨5, _⟩ => q5
    | ⟨6, _⟩ => q6
    | ⟨7, _⟩ => q7
    | ⟨8, _⟩ => q8
    | ⟨9, _⟩ => q9
  have hf10_mem : ∀ k : Fin 10, f10 k ∈ criticalPoints (uSol t₁) := by
    have heq4 : ∀ {a b : ℝ} (ha : a ^ 2 = 2 / 15) (hb : b ^ 2 = 13 / 15)
        (h : a ^ 2 + b ^ 2 + 0 ^ 2 = 1), mkS2 a b 0 h ∈ criticalPoints (uSol t₁) := by
      intro a b ha hb h
      refine mkS2_mem_crit h heps ?_ ?_ (by ring)
      · have hpoly : (9 + 45 * a ^ 2 - 25 * b ^ 2) - (9 * a + 45 * a ^ 3 - 75 * a * b ^ 2) * a =
            9 + 36 * a ^ 2 - 25 * b ^ 2 - 45 * (a ^ 2) ^ 2 + 75 * a ^ 2 * b ^ 2 := by ring
        rw [hpoly, ha, hb]
        norm_num
      · have hpoly : -50 * a * b - (9 * a + 45 * a ^ 3 - 75 * a * b ^ 2) * b =
            (-59 - 45 * a ^ 2 + 75 * b ^ 2) * (a * b) := by ring
        rw [hpoly, ha, hb]
        norm_num
    intro k
    fin_cases k
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact mkS2_mem_crit _ heps (by norm_num) (by norm_num) (by norm_num)
    · exact heq4 hr2 hr13 _
    · exact heq4 hr2 (by rw [neg_sq]; exact hr13) _
    · exact heq4 (by rw [neg_sq]; exact hr2) hr13 _
    · exact heq4 (by rw [neg_sq]; exact hr2) (by rw [neg_sq]; exact hr13) _
  let tags : Fin 10 → ℤ × ℤ × ℤ := fun k =>
    match k with
    | ⟨0, _⟩ => (0, 1, 1)
    | ⟨1, _⟩ => (0, 1, -1)
    | ⟨2, _⟩ => (0, -1, 1)
    | ⟨3, _⟩ => (0, -1, -1)
    | ⟨4, _⟩ => (1, 0, 0)
    | ⟨5, _⟩ => (-1, 0, 0)
    | ⟨6, _⟩ => (1, 1, 0)
    | ⟨7, _⟩ => (1, -1, 0)
    | ⟨8, _⟩ => (-1, 1, 0)
    | ⟨9, _⟩ => (-1, -1, 0)
  have htag_eq : ∀ k : Fin 10, sgnTriple (f10 k) = tags k := by
    have hsgn_pos : ∀ {x : ℝ}, 0 < x → sgnInt x = 1 := fun hx => if_pos hx
    have hsgn_neg : ∀ {x : ℝ}, x < 0 → sgnInt x = -1 := fun hx => by
      unfold sgnInt; rw [if_neg (not_lt.2 (le_of_lt hx)), if_pos hx]
    have hsgn_zero : sgnInt 0 = 0 := by unfold sgnInt; simp
    have hsgn_mk : ∀ {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1),
        sgnTriple (mkS2 a b c h) = (sgnInt a, sgnInt b, sgnInt c) := fun _ => rfl
    intro k
    fin_cases k <;>
      simp [f10, tags, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, hsgn_mk,
        hsgn_zero, hsgn_pos, hsgn_neg, hr2_pos, hr13_pos]
  have htags_inj : Function.Injective tags := by decide
  have hf10_inj : Function.Injective f10 := by
    intro i j hij
    apply htags_inj
    rw [← htag_eq i, ← htag_eq j, hij]
  have hsub_fin : criticalPoints (uSol t₁) ⊆ Set.range f10 := by
    intro p hp
    rw [crit_iff] at hp
    dsimp only at hp
    rw [heps] at hp
    rcases hp with ⟨h0, h1, h2⟩
    set a := (p : E3) 0
    set b := (p : E3) 1
    set c := (p : E3) 2
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      have hp_norm : ‖(p : E3)‖ = 1 := by simp
      rw [← norm_sq_eq_E3, hp_norm]; norm_num
    set M := 9 * a + 45 * a ^ 3 - 75 * a * b ^ 2
    have hMc : M = 0 ∨ c = 0 := mul_eq_zero.1 (by linarith)
    rcases hMc with hM0 | hc0
    · rw [hM0] at h0 h1
      have hab : a * b = 0 := by linarith
      rcases mul_eq_zero.1 hab with ha0 | hb0
      · have hb_sq : b ^ 2 = (3 / 5 : ℝ) ^ 2 := by nlinarith
        have hc_sq : c ^ 2 = (4 / 5 : ℝ) ^ 2 := by nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb_sq with hb | hb <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc_sq with hc | hc
        · exact ⟨0, (eq_mkS2 _ ha0 hb hc).symm⟩
        · exact ⟨1, (eq_mkS2 _ ha0 hb hc).symm⟩
        · exact ⟨2, (eq_mkS2 _ ha0 hb hc).symm⟩
        · exact ⟨3, (eq_mkS2 _ ha0 hb hc).symm⟩
      · exfalso
        nlinarith [sq_nonneg a]
    · have h1' : b * (M + 50 * a) = 0 := by linarith
      rcases mul_eq_zero.1 h1' with hb0 | hMa
      · have ha_sq : a ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.1 ha_sq with ha | ha
        · exact ⟨4, (eq_mkS2 _ ha hb0 hc0).symm⟩
        · exact ⟨5, (eq_mkS2 _ ha hb0 hc0).symm⟩
      · have hM_eq : M = -50 * a := by linarith
        rw [hM_eq] at h0
        have ha_sq : a ^ 2 = r2 ^ 2 := by
          linear_combination (h0 + 25 * hsq - 25 * c * hc0) / 120 - hr2
        have hb_sq : b ^ 2 = r13 ^ 2 := by
          linear_combination hsq - c * hc0 - ha_sq - hr2 - hr13
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha_sq with ha | ha <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb_sq with hb | hb
        · exact ⟨6, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨7, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨8, (eq_mkS2 _ ha hb hc0).symm⟩
        · exact ⟨9, (eq_mkS2 _ ha hb hc0).symm⟩
  refine ⟨ht₁_pos, (Set.finite_range f10).subset hsub_fin, ?_⟩
  have hrange_sub : Set.range f10 ⊆ criticalPoints (uSol t₁) := by
    rintro _ ⟨k, rfl⟩
    exact hf10_mem k
  have h10 : (10 : ℕ∞) ≤ (Set.range f10).encard := by
    have hc : (10 : ℕ∞) = ENat.card (Fin 10) := by simp
    rw [hc]
    exact hf10_inj.encard_range
  exact h10.trans (Set.encard_le_encard hrange_sub)

end OMA.P_mo_448354

theorem OMA.solution : type_of% @OMA.S_mo_448354.main := by
  open OMA.S_mo_448354 OMA.P_mo_448354 in
  refine ⟨2, le_rfl, uSol, fun t _ => contDiffOn_radialExt_uSol t,
    fun t _ p => hasDerivAt_uSol t p, ?_⟩
  obtain ⟨ht₁_pos, hfin, hge⟩ := crit_t1_finite_and_ge
  refine ⟨Real.log (13 / 4) / 10, ht₁_pos, hfin, ?_⟩
  have hle : (criticalPoints (uSol 0)).encard ≤ 8 := crit_zero_encard_le
  have hlt : (8 : ℕ∞) < 10 := by norm_num
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt hge)
