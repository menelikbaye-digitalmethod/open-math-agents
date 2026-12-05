import OMAStatements.S_mo_428725
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_428725

namespace OMA.P_mo_428725

/-! ## Section 1: Geometry, complex coordinates, and equilateral characterization -/

/-- Check whether three points form a nondegenerate equilateral triangle. -/
def IsEquil (x y z : Point) : Prop :=
  ∃ r : ℝ, 0 < r ∧ sqDist x y = r ∧ sqDist y z = r ∧ sqDist x z = r

noncomputable def thirdPlusR (x y : Point) : Point :=
  ((x.1 + y.1 - Real.sqrt 3 * (y.2 - x.2)) / 2,
   (x.2 + y.2 + Real.sqrt 3 * (y.1 - x.1)) / 2)

noncomputable def thirdMinusR (x y : Point) : Point :=
  ((x.1 + y.1 + Real.sqrt 3 * (y.2 - x.2)) / 2,
   (x.2 + y.2 - Real.sqrt 3 * (y.1 - x.1)) / 2)

lemma sqDist_symm (x y : Point) : sqDist x y = sqDist y x := by
  unfold sqDist; ring

lemma sqDist_pos_iff (x y : Point) : 0 < sqDist x y ↔ x ≠ y := by
  unfold sqDist
  constructor
  · intro h hxy; subst hxy; linarith
  · intro hxy
    by_contra h
    push Not at h
    have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have hx : x.1 = y.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hy : x.2 = y.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact hxy (Prod.ext hx hy)

lemma sqDist_thirdPlusR (x y : Point) :
    sqDist x (thirdPlusR x y) = sqDist x y ∧ sqDist y (thirdPlusR x y) = sqDist x y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold sqDist thirdPlusR
  constructor <;> dsimp only <;>
    linear_combination ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / 4 * hs

lemma sqDist_thirdMinusR (x y : Point) :
    sqDist x (thirdMinusR x y) = sqDist x y ∧ sqDist y (thirdMinusR x y) = sqDist x y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold sqDist thirdMinusR
  constructor <;> dsimp only <;>
    linear_combination ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / 4 * hs

lemma isEquil_iff_third (x y z : Point) :
    IsEquil x y z ↔ x ≠ y ∧ (z = thirdPlusR x y ∨ z = thirdMinusR x y) := by
  constructor
  · rintro ⟨r, hr, hxy, hyz, hxz⟩
    have hne : x ≠ y := (sqDist_pos_iff x y).mp (hxy.symm ▸ hr)
    refine ⟨hne, ?_⟩
    set u1 : ℝ := y.1 - x.1
    set u2 : ℝ := y.2 - x.2
    set v1 : ℝ := z.1 - (x.1 + y.1) / 2
    set v2 : ℝ := z.2 - (x.2 + y.2) / 2
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu : u1 ^ 2 + u2 ^ 2 = r := by
      unfold sqDist at hxy; dsimp only [u1, u2]; linarith
    have horth : u1 * v1 + u2 * v2 = 0 := by
      unfold sqDist at hyz hxz; dsimp only [u1, u2, v1, v2]; linarith
    have hv : 4 * (v1 ^ 2 + v2 ^ 2) = 3 * r := by
      unfold sqDist at hyz hxz hxy; dsimp only [v1, v2]; linarith
    have h1 : (u1 ^ 2 + u2 ^ 2) * (4 * v1 ^ 2 - 3 * u2 ^ 2) = 0 := by
      linear_combination 4 * (u1 * v1 - u2 * v2) * horth + u2 ^ 2 * hv - 3 * u2 ^ 2 * hu
    have h2 : (u1 ^ 2 + u2 ^ 2) * (4 * v2 ^ 2 - 3 * u1 ^ 2) = 0 := by
      linear_combination 4 * (u2 * v2 - u1 * v1) * horth + u1 ^ 2 * hv - 3 * u1 ^ 2 * hu
    have hr0 : u1 ^ 2 + u2 ^ 2 ≠ 0 := by linarith
    have hv1sq : (2 * v1 - Real.sqrt 3 * u2) * (2 * v1 + Real.sqrt 3 * u2) = 0 := by
      have := (mul_eq_zero.mp h1).resolve_left hr0
      linear_combination this - u2 ^ 2 * hs
    have hv2sq : (2 * v2 - Real.sqrt 3 * u1) * (2 * v2 + Real.sqrt 3 * u1) = 0 := by
      have := (mul_eq_zero.mp h2).resolve_left hr0
      linear_combination this - u1 ^ 2 * hs
    rcases mul_eq_zero.mp hv1sq with h1m | h1p <;> rcases mul_eq_zero.mp hv2sq with h2m | h2p
    · have hprod : Real.sqrt 3 * (u1 * u2) = 0 := by
        linear_combination horth - (u1 / 2) * h1m - (u2 / 2) * h2m
      have hs0 : Real.sqrt 3 ≠ 0 := by positivity
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs0) with hu1 | hu2
      · right; apply Prod.ext <;> dsimp only [thirdMinusR]
        · linear_combination (1 / 2 : ℝ) * h1m
        · linear_combination (1 / 2 : ℝ) * h2m + Real.sqrt 3 * hu1
      · left; apply Prod.ext <;> dsimp only [thirdPlusR]
        · linear_combination (1 / 2 : ℝ) * h1m + Real.sqrt 3 * hu2
        · linear_combination (1 / 2 : ℝ) * h2m
    · right; apply Prod.ext <;> dsimp only [thirdMinusR]
      · linear_combination (1 / 2 : ℝ) * h1m
      · linear_combination (1 / 2 : ℝ) * h2p
    · left; apply Prod.ext <;> dsimp only [thirdPlusR]
      · linear_combination (1 / 2 : ℝ) * h1p
      · linear_combination (1 / 2 : ℝ) * h2m
    · have hprod : Real.sqrt 3 * (u1 * u2) = 0 := by
        linear_combination -horth + (u1 / 2) * h1p + (u2 / 2) * h2p
      have hs0 : Real.sqrt 3 ≠ 0 := by positivity
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs0) with hu1 | hu2
      · left; apply Prod.ext <;> dsimp only [thirdPlusR]
        · linear_combination (1 / 2 : ℝ) * h1p
        · linear_combination (1 / 2 : ℝ) * h2p - Real.sqrt 3 * hu1
      · right; apply Prod.ext <;> dsimp only [thirdMinusR]
        · linear_combination (1 / 2 : ℝ) * h1p - Real.sqrt 3 * hu2
        · linear_combination (1 / 2 : ℝ) * h2p
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨sqDist x y, (sqDist_pos_iff x y).mpr hne, rfl,
        (sqDist_thirdPlusR x y).2.symm ▸ rfl, (sqDist_thirdPlusR x y).1⟩
    · exact ⟨sqDist x y, (sqDist_pos_iff x y).mpr hne, rfl,
        (sqDist_thirdMinusR x y).2.symm ▸ rfl, (sqDist_thirdMinusR x y).1⟩

def toC (p : Point) : ℂ := ⟨p.1, p.2⟩

lemma toC_injective : Function.Injective toC := by
  intro a b h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

noncomputable def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
noncomputable def om2 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma om_sq : om ^ 2 = om2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [om, om2, sq] <;> linarith

lemma om2_sq_add : om2 ^ 2 + om2 + 1 = 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [om2, sq] <;> linarith

lemma om2_cube : om2 ^ 3 = 1 := by
  linear_combination (om2 - 1) * om2_sq_add

lemma om_cube : om ^ 3 = -1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [om, pow_succ]
  · linear_combination -(3 / 8 : ℝ) * hs
  · linear_combination -(1 / 8 : ℝ) * Real.sqrt 3 * hs

lemma om_eq_exp : om = Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [om]

lemma toC_thirdPlusR (x y : Point) :
    toC (thirdPlusR x y) = -om2 * toC x - om2 ^ 2 * toC y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [toC, thirdPlusR, om2, sq]
  · linear_combination -(y.1 / 4) * hs
  · linear_combination -(y.2 / 4) * hs

lemma toC_thirdMinusR (x y : Point) :
    toC (thirdMinusR x y) = -om2 ^ 2 * toC x - om2 * toC y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [toC, thirdMinusR, om2, sq]
  · linear_combination -(x.1 / 4) * hs
  · linear_combination -(x.2 / 4) * hs

lemma isEquil_of_complex_eq {x y z : Point} (hne : x ≠ y) {W : ℂ}
    (hW : W = om2 ∨ W = om2 ^ 2)
    (hsum : toC x + W * toC y + W ^ 2 * toC z = 0) :
    IsEquil x y z := by
  rw [isEquil_iff_third]
  refine ⟨hne, ?_⟩
  rcases hW with rfl | rfl
  · left
    apply toC_injective
    rw [toC_thirdPlusR]
    linear_combination om2 * hsum - toC z * om2_cube
  · right
    apply toC_injective
    rw [toC_thirdMinusR]
    have h4 : om2 ^ 4 = om2 := by linear_combination om2 * om2_cube
    have h6 : om2 ^ 6 = 1 := by linear_combination (om2 ^ 3 + 1) * om2_cube
    linear_combination om2 ^ 2 * hsum - toC z * h6 - toC y * h4

lemma isEquil_card3_iff {x y z : Point} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (∃ r : ℝ, 0 < r ∧ ∀ a ∈ ({x, y, z} : Finset Point), ∀ b ∈ ({x, y, z} : Finset Point),
      a ≠ b → sqDist a b = r) ↔ IsEquil x y z := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, h x (by simp) y (by simp) hxy, h y (by simp) z (by simp) hyz,
      h x (by simp) z (by simp) hxz⟩
  · rintro ⟨r, hr, h1, h2, h3⟩
    refine ⟨r, hr, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h3
    · rw [sqDist_symm]; exact h1
    · exact absurd rfl hab
    · exact h2
    · rw [sqDist_symm]; exact h3
    · rw [sqDist_symm]; exact h2
    · exact absurd rfl hab

/-! ### Complex intersection formula and invariance -/

lemma meet_neg_left (a u b v : Point) : meet a (-u) b v = meet a u b v := by
  unfold meet det
  have h1 : (-u.1) * v.2 - (-u.2) * v.1 = -(u.1 * v.2 - u.2 * v.1) := by ring
  simp only [Prod.fst_neg, Prod.snd_neg, h1, neg_eq_zero]
  split_ifs with h
  · rfl
  · congr 1; apply Prod.ext <;> dsimp only <;> field_simp

lemma meet_neg_right (a u b v : Point) : meet a u b (-v) = meet a u b v := by
  unfold meet det
  have h1 : u.1 * (-v.2) - u.2 * (-v.1) = -(u.1 * v.2 - u.2 * v.1) := by ring
  have h2 : (b - a).1 * (-v.2) - (b - a).2 * (-v.1) = -((b - a).1 * v.2 - (b - a).2 * v.1) := by ring
  simp only [Prod.fst_neg, Prod.snd_neg, h1, h2, neg_eq_zero]
  split_ifs with h
  · rfl
  · congr 1; apply Prod.ext <;> dsimp only <;> field_simp

lemma meet_unique {a u b v p : Point} (hdet : det u v ≠ 0)
    (h1 : det (p - a) u = 0) (h2 : det (p - b) v = 0) :
    meet a u b v = some p := by
  unfold meet
  rw [if_neg hdet]
  dsimp only
  congr 1
  unfold det at hdet h1 h2 ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
  apply Prod.ext <;> dsimp only <;> rw [← sub_eq_zero, ← mul_eq_zero_iff_left hdet]
  · field_simp [hdet]; linear_combination v.1 * h1 - u.1 * h2
  · field_simp [hdet]; linear_combination v.2 * h1 - u.2 * h2

lemma toC_unit (θ : ℝ) : toC (Real.cos θ, Real.sin θ) = Complex.exp (Complex.I * θ) := by
  rw [mul_comm, Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [toC, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

lemma star_exp_I (θ : ℝ) : star (Complex.exp (Complex.I * θ)) = (Complex.exp (Complex.I * θ))⁻¹ := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_I]

lemma det_complex (u v : Point) :
    (det u v : ℂ) = (star (toC u) * toC v - toC u * star (toC v)) / (2 * Complex.I) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  rw [eq_div_iff hI]
  apply Complex.ext
  · simp [det, toC]
  · simp [det, toC]; ring

lemma toC_meet {a u b v p : Point} (hmeet : meet a u b v = some p)
    (_hden : star (toC u) * toC v - toC u * star (toC v) ≠ 0) :
    toC p = toC a + toC u *
      ((star (toC b - toC a) * toC v - (toC b - toC a) * star (toC v)) /
       (star (toC u) * toC v - toC u * star (toC v))) := by
  have h0 : det u v ≠ 0 := by
    intro hc; unfold meet at hmeet; rw [if_pos hc] at hmeet; simp at hmeet
  unfold meet at hmeet
  rw [if_neg h0] at hmeet
  dsimp only at hmeet
  have hp : (a.1 + det (b - a) v / det u v * u.1, a.2 + det (b - a) v / det u v * u.2) = p :=
    Option.some.inj hmeet
  subst hp
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hdu : (det u v : ℂ) = (star (toC u) * toC v - toC u * star (toC v)) / (2 * Complex.I) :=
    det_complex u v
  have hba : toC (b - a) = toC b - toC a := by
    apply Complex.ext <;> simp [toC]
  have hdba : (det (b - a) v : ℂ) =
      (star (toC b - toC a) * toC v - (toC b - toC a) * star (toC v)) / (2 * Complex.I) := by
    rw [← hba]; exact det_complex (b - a) v
  have hpC : toC (a.1 + det (b - a) v / det u v * u.1, a.2 + det (b - a) v / det u v * u.2) =
      toC a + ((det (b - a) v : ℂ) / (det u v : ℂ)) * toC u := by
    apply Complex.ext <;> simp [toC]
  rw [hpC, hdba, hdu]
  field_simp

/-! ### Unified proof of all 36 two-vertex equilateral triangles -/

lemma two_vertex_equilateral_complex (A B : Point) (θ₁ θ₂ : ℝ)
    (P0 P1 P2 : Point)
    (h0 : meet A (Real.cos θ₁, Real.sin θ₁) B (Real.cos θ₂, Real.sin θ₂) = some P0)
    (h1 : meet A (Real.cos (θ₁ + Real.pi / 3), Real.sin (θ₁ + Real.pi / 3))
               B (Real.cos (θ₂ + Real.pi / 3), Real.sin (θ₂ + Real.pi / 3)) = some P1)
    (h2 : meet A (Real.cos (θ₁ + 2 * Real.pi / 3), Real.sin (θ₁ + 2 * Real.pi / 3))
               B (Real.cos (θ₂ + 2 * Real.pi / 3), Real.sin (θ₂ + 2 * Real.pi / 3)) = some P2) :
    toC P0 + om2 * toC P1 + om2 ^ 2 * toC P2 = 0 := by
  have hdet0 : det (Real.cos θ₁, Real.sin θ₁) (Real.cos θ₂, Real.sin θ₂) ≠ 0 := by
    intro hc; unfold meet at h0; rw [if_pos hc] at h0; simp at h0
  set u : ℂ := Complex.exp (Complex.I * θ₁)
  set v : ℂ := Complex.exp (Complex.I * θ₂)
  have hom0 : om ≠ 0 := by rw [om_eq_exp]; exact Complex.exp_ne_zero _
  have hstar_om : star om = om⁻¹ := by rw [om_eq_exp, star_exp_I]
  have hden0 : star u * v - u * star v ≠ 0 := by
    intro hc
    have := det_complex (Real.cos θ₁, Real.sin θ₁) (Real.cos θ₂, Real.sin θ₂)
    rw [toC_unit, toC_unit, hc, zero_div] at this
    exact hdet0 (Complex.ofReal_eq_zero.mp this)
  have hU0 : toC (Real.cos θ₁, Real.sin θ₁) = u := toC_unit θ₁
  have hV0 : toC (Real.cos θ₂, Real.sin θ₂) = v := toC_unit θ₂
  have hU1 : toC (Real.cos (θ₁ + Real.pi / 3), Real.sin (θ₁ + Real.pi / 3)) = u * om := by
    rw [toC_unit, om_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hV1 : toC (Real.cos (θ₂ + Real.pi / 3), Real.sin (θ₂ + Real.pi / 3)) = v * om := by
    rw [toC_unit, om_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hU2 : toC (Real.cos (θ₁ + 2 * Real.pi / 3), Real.sin (θ₁ + 2 * Real.pi / 3)) = u * om ^ 2 := by
    rw [toC_unit, om_eq_exp, sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hV2 : toC (Real.cos (θ₂ + 2 * Real.pi / 3), Real.sin (θ₂ + 2 * Real.pi / 3)) = v * om ^ 2 := by
    rw [toC_unit, om_eq_exp, sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hden1 : star (u * om) * (v * om) - (u * om) * star (v * om) = star u * v - u * star v := by
    rw [star_mul, star_mul, hstar_om]; field_simp
  have hden2 : star (u * om ^ 2) * (v * om ^ 2) - (u * om ^ 2) * star (v * om ^ 2) =
      star u * v - u * star v := by
    rw [star_mul, star_mul, star_pow, hstar_om]; field_simp
  have hp0 := toC_meet h0 (by rwa [hU0, hV0])
  have hp1 := toC_meet h1 (by rw [hU1, hV1, hden1]; exact hden0)
  have hp2 := toC_meet h2 (by rw [hU2, hV2, hden2]; exact hden0)
  rw [hU0, hV0] at hp0
  rw [hU1, hV1, hden1] at hp1
  rw [hU2, hV2, hden2] at hp2
  rw [hp0, hp1, hp2]
  simp only [star_mul, star_pow, hstar_om]
  have hom_sq : om ^ 2 = om2 := om_sq
  have hsum : om2 ^ 2 + om2 + 1 = 0 := om2_sq_add
  have hcube : om2 ^ 3 = 1 := om2_cube
  set D : ℂ := star u * v - u * star v
  have hD : D ≠ 0 := hden0
  have h1' : u * om * ((star (toC B - toC A) * (v * om) - (toC B - toC A) * (om⁻¹ * star v)) / D) =
      (u * star (toC B - toC A) * v * om2 - u * (toC B - toC A) * star v) / D := by
    rw [← hom_sq]; field_simp
  have h2' : u * om ^ 2 * ((star (toC B - toC A) * (v * om ^ 2) - (toC B - toC A) * (om⁻¹ ^ 2 * star v)) / D) =
      (u * star (toC B - toC A) * v * om2 ^ 2 - u * (toC B - toC A) * star v) / D := by
    rw [← hom_sq]; field_simp
  change (toC A + u * ((star (toC B - toC A) * v - (toC B - toC A) * star v) / D)) +
    om2 * (toC A + u * om * ((star (toC B - toC A) * (v * om) - (toC B - toC A) * (om⁻¹ * star v)) / D)) +
    om2 ^ 2 * (toC A + u * om ^ 2 * ((star (toC B - toC A) * (v * om ^ 2) - (toC B - toC A) * (om⁻¹ ^ 2 * star v)) / D)) = 0
  rw [h1', h2']
  have h4 : om2 ^ 4 = om2 := by linear_combination om2 * hcube
  linear_combination
    toC A * hsum - u * (toC B - toC A) * star v / D * hsum +
    u * star (toC B - toC A) * v / D * (hsum + h4)

/-! ### Unified proof of all 18 three-vertex Morley equilateral triangles -/

lemma morley_alg {a b ζ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ≠ 0)
    (hW : ζ ^ 4 + ζ ^ 2 + 1 = 0)
    (hD : a ^ 6 * b ^ 6 - 1 ≠ 0)
    (hd01 : a⁻¹ * b⁻¹ - a * b ≠ 0)
    (hd02 : (a ^ 2)⁻¹ * (a ^ 2 * ζ * b⁻¹) - a ^ 2 * (a ^ 2 * ζ * b⁻¹)⁻¹ ≠ 0)
    (hd12 : (b ^ 2) * (a * ζ ^ 2 * (b ^ 2)⁻¹) - (b ^ 2)⁻¹ * (a * ζ ^ 2 * (b ^ 2)⁻¹)⁻¹ ≠ 0) :
    let s := (b ^ 3 - (b ^ 3)⁻¹) / ((a * b) ^ 3 - ((a * b) ^ 3)⁻¹)
    let V2 := s * a ^ 3
    let V2c := s * (a ^ 3)⁻¹
    let c := ζ / (a * b)
    let P01 := a * ((b⁻¹ - b) / (a⁻¹ * b⁻¹ - a * b))
    let P02 := a ^ 2 * ((V2c * (a ^ 3 * c) - V2 * (a ^ 3 * c)⁻¹) /
      ((a ^ 2)⁻¹ * (a ^ 3 * c) - a ^ 2 * (a ^ 3 * c)⁻¹))
    let P12 := 1 + b⁻¹ ^ 2 * (((V2c - 1) * (a ^ 3 * c ^ 2) - (V2 - 1) * (a ^ 3 * c ^ 2)⁻¹) /
      ((b⁻¹ ^ 2)⁻¹ * (a ^ 3 * c ^ 2) - b⁻¹ ^ 2 * (a ^ 3 * c ^ 2)⁻¹))
    P01 + ζ ^ 2 * P12 + ζ ^ 4 * P02 = 0 := by
  intro s V2 V2c c P01 P02 P12
  set A : ℂ := a ^ 2
  set B : ℂ := b ^ 2
  set W : ℂ := ζ ^ 2
  have hW2 : W ^ 2 + W + 1 = 0 := by dsimp only [W]; linear_combination hW
  have hDAB : A ^ 3 * B ^ 3 - 1 ≠ 0 := by
    dsimp only [A, B]; convert hD using 1; ring
  have h1ab : 1 - a ^ 2 * b ^ 2 ≠ 0 := by
    intro hc; apply hd01; field_simp; linear_combination hc
  have hzb : W - B ≠ 0 := by
    intro hc; apply hd02; dsimp only [A, B, W] at hc ⊢; field_simp; linear_combination hc
  have haz : A * W ^ 2 - 1 ≠ 0 := by
    intro hc; apply hd12; dsimp only [A, B, W] at hc ⊢; field_simp; linear_combination hc
  have hP01 : P01 = A * (B - 1) * (A ^ 2 * B ^ 2 + A * B + 1) / (A ^ 3 * B ^ 3 - 1) := by
    rw [eq_div_iff hDAB]
    dsimp only [P01, A, B]
    have hden01 : a⁻¹ * b⁻¹ - a * b = (1 - a ^ 2 * b ^ 2) / (a * b) := by field_simp
    rw [hden01]
    field_simp [h1ab]
    ring
  have hs_eq : s = a ^ 3 * (B ^ 3 - 1) / (A ^ 3 * B ^ 3 - 1) := by
    dsimp only [s, A, B]
    have hden : (a * b) ^ 3 - ((a * b) ^ 3)⁻¹ = (a ^ 6 * b ^ 6 - 1) / (a ^ 3 * b ^ 3) := by
      field_simp
    rw [hden]
    have h1 : (a ^ 2) ^ 3 * (b ^ 2) ^ 3 - 1 = a ^ 6 * b ^ 6 - 1 := by ring
    rw [h1]
    field_simp [hD]
  have hV2 : V2 = A ^ 3 * (B ^ 3 - 1) / (A ^ 3 * B ^ 3 - 1) := by
    dsimp only [V2]; rw [hs_eq]; dsimp only [A]; ring
  have hV2c : V2c = (B ^ 3 - 1) / (A ^ 3 * B ^ 3 - 1) := by
    dsimp only [V2c]; rw [hs_eq]; field_simp
  have hP02 : P02 = A ^ 2 * (A * B - W) * (B ^ 2 + B * W + W ^ 2) / (A ^ 3 * B ^ 3 - 1) := by
    have hc1 : a ^ 3 * c = a ^ 2 * ζ * b⁻¹ := by dsimp only [c]; field_simp
    have hP02' : P02 = A ^ 2 * (B ^ 3 - 1) * (W - A * B) / ((A ^ 3 * B ^ 3 - 1) * (W - B)) := by
      dsimp only [P02]
      rw [hc1, hV2, hV2c]
      have hden02 : (a ^ 2)⁻¹ * (a ^ 2 * ζ * b⁻¹) - a ^ 2 * (a ^ 2 * ζ * b⁻¹)⁻¹ =
          (W - B) / (b * ζ) := by dsimp only [B, W]; field_simp
      rw [hden02]
      dsimp only [A, B, W] at hDAB hzb ⊢
      field_simp [hDAB, hzb]
    rw [hP02', div_eq_div_iff (mul_ne_zero hDAB hzb) hDAB]
    have hfac : A ^ 2 * (B ^ 3 - 1) * (W - A * B) -
        (W - B) * (A ^ 2 * (A * B - W) * (B ^ 2 + B * W + W ^ 2)) = 0 := by
      linear_combination (-A ^ 2 * W + A ^ 2 * W ^ 2 + A ^ 3 * B - A ^ 3 * B * W) * hW2
    linear_combination (A ^ 3 * B ^ 3 - 1) * hfac
  have hP12 : P12 = ((A ^ 3 * B ^ 3 - 1) - (A ^ 2 * W + A * W ^ 2 + 1) * (A * B * W ^ 2 - 1)) /
      (A ^ 3 * B ^ 3 - 1) := by
    have hc2 : a ^ 3 * c ^ 2 = a * ζ ^ 2 * (b ^ 2)⁻¹ := by dsimp only [c]; field_simp
    have hP12' : P12 = 1 - (A ^ 3 - 1) * (A * B * W ^ 2 - 1) / ((A ^ 3 * B ^ 3 - 1) * (A * W ^ 2 - 1)) := by
      dsimp only [P12]
      rw [hc2, hV2, hV2c]
      have hden12 : (b⁻¹ ^ 2)⁻¹ * (a * ζ ^ 2 * (b ^ 2)⁻¹) - b⁻¹ ^ 2 * (a * ζ ^ 2 * (b ^ 2)⁻¹)⁻¹ =
          (A * W ^ 2 - 1) / (a * W) := by dsimp only [A, W]; field_simp
      rw [hden12]
      dsimp only [A, B, W] at hDAB haz ⊢
      have hprod : ((a ^ 2) ^ 3 * (b ^ 2) ^ 3 - 1) * (a ^ 2 * (ζ ^ 2) ^ 2 - 1) ≠ 0 :=
        mul_ne_zero hDAB haz
      rw [← sub_eq_zero, ← mul_eq_zero_iff_left hprod]
      field_simp [hDAB, haz]
      ring
    rw [hP12']
    have hfac : A ^ 3 - 1 = (A * W ^ 2 - 1) * (A ^ 2 * W + A * W ^ 2 + 1) := by
      linear_combination (A ^ 2 * W - A ^ 2 * W ^ 2 + A ^ 3 - A ^ 3 * W) * hW2
    rw [hfac]
    field_simp [hDAB, haz]
  rw [hP01, hP02, hP12]
  have hζ4 : ζ ^ 4 = W ^ 2 := by dsimp only [W]; ring
  rw [hζ4]
  change _ + W * _ + W ^ 2 * _ = 0
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, div_eq_zero_iff]
  left
  linear_combination
    (-A + A * W + A * B - A * B * W + A ^ 2 * W ^ 2 - A ^ 2 * W ^ 3 -
     A ^ 2 * B + A ^ 2 * B * W - A ^ 2 * B * W ^ 3 + A ^ 2 * B ^ 2 -
     A ^ 2 * B ^ 2 * W - A ^ 3 * B ^ 2 + A ^ 3 * B ^ 2 * W + A ^ 3 * B ^ 3) * hW2


/-! ## Section 2: Canonical indexing of the 108 crossings and the 54 generic equilaterals -/

def edgeVerts (e : Fin 3) : Fin 3 × Fin 3 :=
  match e.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | _ => (1, 2)

def idxOf (e : Fin 3) (k1 k2 : Fin 6) : Fin 108 :=
  ⟨e.val * 36 + k1.val * 6 + k2.val, by omega⟩

def pairOf (i : Fin 108) : (Fin 3 × Fin 6) × (Fin 3 × Fin 6) :=
  let e : Fin 3 := ⟨i.val / 36, by omega⟩
  let v := edgeVerts e
  let k1 : Fin 6 := ⟨(i.val % 36) / 6, by omega⟩
  let k2 : Fin 6 := ⟨i.val % 6, by omega⟩
  ((v.1, k1), (v.2, k2))

lemma pairOf_idxOf (e : Fin 3) (k1 k2 : Fin 6) :
    pairOf (idxOf e k1 k2) = (((edgeVerts e).1, k1), ((edgeVerts e).2, k2)) := by
  have h1 : (e.val * 36 + k1.val * 6 + k2.val) / 36 = e.val := by omega
  have h2 : ((e.val * 36 + k1.val * 6 + k2.val) % 36) / 6 = k1.val := by omega
  have h3 : (e.val * 36 + k1.val * 6 + k2.val) % 6 = k2.val := by omega
  unfold pairOf idxOf
  simp [h1, h2, h3]

lemma image_pairOf :
    (Finset.univ : Finset (Fin 108)).image pairOf =
      (Finset.univ : Finset ((Fin 3 × Fin 6) × (Fin 3 × Fin 6))).filter fun p => p.1.1 < p.2.1 := by
  ext ⟨⟨v1, k1⟩, ⟨v2, k2⟩⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi⟩
    unfold pairOf at hi
    injection hi with h1 h2
    have hv1 : (edgeVerts ⟨i.val / 36, by omega⟩).1 = v1 := congrArg Prod.fst h1
    have hv2 : (edgeVerts ⟨i.val / 36, by omega⟩).2 = v2 := congrArg Prod.fst h2
    rw [← hv1, ← hv2]
    have hlt_e : ∀ e : Fin 3, (edgeVerts e).1 < (edgeVerts e).2 := by decide
    exact hlt_e ⟨i.val / 36, by omega⟩
  · intro hlt
    rcases v1 with ⟨a, ha⟩; rcases v2 with ⟨b, hb⟩
    have hab : a < b := hlt
    interval_cases a <;> interval_cases b
    · exact ⟨idxOf 0 k1 k2, by rw [pairOf_idxOf]; rfl⟩
    · exact ⟨idxOf 1 k1 k2, by rw [pairOf_idxOf]; rfl⟩
    · exact ⟨idxOf 2 k1 k2, by rw [pairOf_idxOf]; rfl⟩

noncomputable def rawMeet (z : Point) (i : Fin 108) : Option Point :=
  let p := pairOf i
  meet (vertex z p.1.1) (direction z p.1.1 p.1.2) (vertex z p.2.1) (direction z p.2.1 p.2.2)

lemma crossings_eq_image (z : Point) :
    crossings z = ((Finset.univ : Finset (Fin 108)).image (rawMeet z)).eraseNone := by
  classical
  unfold crossings
  dsimp only
  rw [← image_pairOf, Finset.image_image]
  rfl

/-- Direction angle before adding offset `(k/2)*pi/3`. -/
noncomputable def baseTheta (z : Point) (v : Fin 3) (m : ℕ) : ℝ :=
  if v = 0 then (m : ℝ) * z.1 / 3
  else if v = 1 then Real.pi - (m : ℝ) * z.2 / 3
  else Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3

lemma direction_eq (z : Point) (v : Fin 3) (k : Fin 6) :
    direction z v k =
      (Real.cos (baseTheta z v (k.val % 2 + 1) + (k.val / 2 : ℕ) * Real.pi / 3),
       Real.sin (baseTheta z v (k.val % 2 + 1) + (k.val / 2 : ℕ) * Real.pi / 3)) := by
  unfold direction baseTheta
  rfl

lemma direction_shift (z : Point) (v : Fin 3) (m : Fin 2) (d : Fin 3) (j : Fin 3) :
    let k : Fin 6 := ⟨2 * ((d.val + j.val) % 3) + m.val, by omega⟩
    direction z v k =
      (Real.cos (baseTheta z v (m.val + 1) + (d.val : ℕ) * Real.pi / 3 + (j.val : ℕ) * Real.pi / 3),
       Real.sin (baseTheta z v (m.val + 1) + (d.val : ℕ) * Real.pi / 3 + (j.val : ℕ) * Real.pi / 3)) ∨
    direction z v k =
      -(Real.cos (baseTheta z v (m.val + 1) + (d.val : ℕ) * Real.pi / 3 + (j.val : ℕ) * Real.pi / 3),
        Real.sin (baseTheta z v (m.val + 1) + (d.val : ℕ) * Real.pi / 3 + (j.val : ℕ) * Real.pi / 3)) := by
  intro k
  rw [direction_eq]
  have hm : k.val % 2 + 1 = m.val + 1 := by dsimp only [k]; omega
  have ho : k.val / 2 = (d.val + j.val) % 3 := by dsimp only [k]; omega
  rw [hm, ho]
  by_cases hlt : d.val + j.val < 3
  · left
    rw [Nat.mod_eq_of_lt hlt]
    push_cast
    congr 1 <;> ring_nf
  · right
    have hmod : (d.val + j.val) % 3 = d.val + j.val - 3 := by omega
    rw [hmod]
    have hcast : ((d.val + j.val - 3 : ℕ) : ℝ) = (d.val : ℝ) + (j.val : ℝ) - 3 := by
      have : 3 ≤ d.val + j.val := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast]
    have heq : baseTheta z v (m.val + 1) + ((d.val : ℝ) + (j.val : ℝ) - 3) * Real.pi / 3 =
        (baseTheta z v (m.val + 1) + (d.val : ℕ) * Real.pi / 3 + (j.val : ℕ) * Real.pi / 3) - Real.pi := by
      ring
    rw [heq]
    apply Prod.ext <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

lemma two_vertex_triple_equil (z : Point) (e : Fin 3) (m1 m2 : Fin 2) (d : Fin 3)
    (P : Fin 108 → Point) (hP : ∀ i, rawMeet z i = some (P i))
    (hinj : Function.Injective P) :
    let i0 := idxOf e ⟨m1.val, by omega⟩ ⟨2 * d.val + m2.val, by omega⟩
    let i1 := idxOf e ⟨2 + m1.val, by omega⟩ ⟨2 * ((d.val + 1) % 3) + m2.val, by omega⟩
    let i2 := idxOf e ⟨4 + m1.val, by omega⟩ ⟨2 * ((d.val + 2) % 3) + m2.val, by omega⟩
    IsEquil (P i0) (P i1) (P i2) := by
  intro i0 i1 i2
  set v1 := (edgeVerts e).1
  set v2 := (edgeVerts e).2
  set θ₁ := baseTheta z v1 (m1.val + 1)
  set θ₂ := baseTheta z v2 (m2.val + 1) + (d.val : ℕ) * Real.pi / 3
  have hmeet_j : ∀ j : Fin 3,
      meet (vertex z v1) (Real.cos (θ₁ + (j.val : ℕ) * Real.pi / 3), Real.sin (θ₁ + (j.val : ℕ) * Real.pi / 3))
           (vertex z v2) (Real.cos (θ₂ + (j.val : ℕ) * Real.pi / 3), Real.sin (θ₂ + (j.val : ℕ) * Real.pi / 3)) =
        some (P (idxOf e ⟨2 * j.val + m1.val, by omega⟩ ⟨2 * ((d.val + j.val) % 3) + m2.val, by omega⟩)) := by
    intro j
    have hraw := hP (idxOf e ⟨2 * j.val + m1.val, by omega⟩ ⟨2 * ((d.val + j.val) % 3) + m2.val, by omega⟩)
    unfold rawMeet at hraw
    rw [pairOf_idxOf] at hraw
    dsimp only at hraw
    have hd1 : direction z v1 ⟨2 * j.val + m1.val, by omega⟩ =
        (Real.cos (θ₁ + (j.val : ℕ) * Real.pi / 3), Real.sin (θ₁ + (j.val : ℕ) * Real.pi / 3)) := by
      rw [direction_eq]
      have h1 : (2 * j.val + m1.val) % 2 + 1 = m1.val + 1 := by omega
      have h2 : (2 * j.val + m1.val) / 2 = j.val := by omega
      rw [h1, h2]
    have hd2 := direction_shift z v2 m2 d j
    dsimp only at hd2
    rw [hd1] at hraw
    rcases hd2 with hd2 | hd2
    · rw [hd2] at hraw; exact hraw
    · rw [hd2, meet_neg_right] at hraw; exact hraw
  have hm0 : meet (vertex z v1) (Real.cos θ₁, Real.sin θ₁)
      (vertex z v2) (Real.cos θ₂, Real.sin θ₂) = some (P i0) := by
    have h := hmeet_j 0
    have hi : idxOf e ⟨2 * (0 : Fin 3).val + m1.val, by omega⟩ ⟨2 * ((d.val + (0 : Fin 3).val) % 3) + m2.val, by omega⟩ = i0 := by
      ext; simp [idxOf, i0, Nat.mod_eq_of_lt d.isLt]
    rw [hi] at h
    simpa using h
  have hm1 : meet (vertex z v1) (Real.cos (θ₁ + Real.pi / 3), Real.sin (θ₁ + Real.pi / 3))
      (vertex z v2) (Real.cos (θ₂ + Real.pi / 3), Real.sin (θ₂ + Real.pi / 3)) = some (P i1) := by
    have h := hmeet_j 1
    have hi : idxOf e ⟨2 * (1 : Fin 3).val + m1.val, by omega⟩ ⟨2 * ((d.val + (1 : Fin 3).val) % 3) + m2.val, by omega⟩ = i1 := by
      ext; simp [idxOf, i1]
    rw [hi] at h
    simpa using h
  have hm2 : meet (vertex z v1) (Real.cos (θ₁ + 2 * Real.pi / 3), Real.sin (θ₁ + 2 * Real.pi / 3))
      (vertex z v2) (Real.cos (θ₂ + 2 * Real.pi / 3), Real.sin (θ₂ + 2 * Real.pi / 3)) = some (P i2) := by
    have h := hmeet_j 2
    have hi : idxOf e ⟨2 * (2 : Fin 3).val + m1.val, by omega⟩ ⟨2 * ((d.val + (2 : Fin 3).val) % 3) + m2.val, by omega⟩ = i2 := by
      ext; simp [idxOf, i2]
    rw [hi] at h
    simpa using h
  have hsum := two_vertex_equilateral_complex (vertex z v1) (vertex z v2) θ₁ θ₂ (P i0) (P i1) (P i2) hm0 hm1 hm2
  have hne : P i0 ≠ P i1 := by
    intro hc; have := hinj hc
    have hval := congrArg Fin.val this
    simp only [idxOf, i0, i1] at hval; omega
  exact isEquil_of_complex_eq hne (Or.inl rfl) hsum

lemma exp_I_neg_eq_neg {θ φ : ℝ} (h : ∃ k : ℤ, θ = φ + k * Real.pi) :
    (Real.cos θ, Real.sin θ) = (Real.cos φ, Real.sin φ) ∨
    (Real.cos θ, Real.sin θ) = -(Real.cos φ, Real.sin φ) := by
  rcases h with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have : φ + ((m + m : ℤ) : ℝ) * Real.pi = φ + (m : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [this]
    apply Prod.ext <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · right
    have : φ + ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (φ + Real.pi) + (m : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this]
    apply Prod.ext <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_pi, Real.sin_add_pi]

lemma meet_of_dir_sign {a u u' b v v' : Point} {p : Point}
    (hu : u = u' ∨ u = -u') (hv : v = v' ∨ v = -v')
    (h : meet a u b v = some p) : meet a u' b v' = some p := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact h
  · rwa [meet_neg_right] at h
  · rwa [meet_neg_left] at h
  · rwa [meet_neg_left, meet_neg_right] at h

lemma exp_I_sub_inv (t : ℝ) :
    Complex.exp (Complex.I * t) - (Complex.exp (Complex.I * t))⁻¹ = 2 * Complex.I * (Real.sin t : ℂ) := by
  rw [← Complex.exp_neg, mul_comm Complex.I (t : ℂ), ← neg_mul,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
  ring

lemma morley_triple_equil (z : Point) (hz : z ∈ shapes)
    (o0 o1 o2 : Fin 3) (hs : (o0.val + 2 * o1.val + o2.val) % 3 ≠ 2)
    (P : Fin 108 → Point) (hP : ∀ i, rawMeet z i = some (P i))
    (hinj : Function.Injective P) :
    let i01 := idxOf 0 ⟨2 * o0.val, by omega⟩ ⟨2 * o1.val, by omega⟩
    let i02 := idxOf 1 ⟨2 * ((3 - o0.val) % 3) + 1, by omega⟩ ⟨2 * o2.val, by omega⟩
    let i12 := idxOf 2 ⟨2 * ((3 - o1.val) % 3) + 1, by omega⟩ ⟨2 * ((3 - o2.val) % 3) + 1, by omega⟩
    IsEquil (P i01) (P i12) (P i02) := by
  intro i01 i02 i12
  set α : ℝ := z.1 / 3 + (o0.val : ℝ) * Real.pi / 3
  set β : ℝ := z.2 / 3 - (o1.val : ℝ) * Real.pi / 3
  set γ : ℝ := (Real.pi - z.1 - z.2) / 3 + (o2.val : ℝ) * Real.pi / 3
  set a : ℂ := Complex.exp (Complex.I * α)
  set b : ℂ := Complex.exp (Complex.I * β)
  set c : ℂ := Complex.exp (Complex.I * γ)
  set ζ : ℂ := a * b * c
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hb0 : b ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hζ0 : ζ ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  have hζ_eq : ζ = om ^ (1 + o0.val + 2 * o1.val + o2.val) * Complex.exp (Complex.I * ((-o1.val : ℤ) * Real.pi)) := by
    have hsum_ang : α + β + γ = ((1 + o0.val + 2 * o1.val + o2.val : ℕ) : ℝ) * (Real.pi / 3) + (-o1.val : ℤ) * Real.pi := by
      dsimp only [α, β, γ]; push_cast; ring
    dsimp only [ζ, a, b, c]
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add,
        ← Complex.ofReal_add, hsum_ang, om_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hζ_sq : ζ ^ 2 = om2 ∨ ζ ^ 2 = om2 ^ 2 := by
    have hexp_sq : Complex.exp (Complex.I * ((-o1.val : ℤ) * Real.pi)) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (2 : ℕ) * (Complex.I * ((-o1.val : ℤ) * Real.pi)) = (-o1.val : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hsq : ζ ^ 2 = om2 ^ (1 + o0.val + 2 * o1.val + o2.val) := by
      rw [hζ_eq, mul_pow, hexp_sq, mul_one, ← pow_mul, mul_comm, pow_mul, om_sq]
    rw [hsq]
    set n : ℕ := 1 + o0.val + 2 * o1.val + o2.val
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by dsimp only [n]; omega
    have hpow : om2 ^ n = om2 ^ (n % 3) := by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, om2_cube, one_pow, one_mul]
    rw [hpow]
    rcases hmod with h | h <;> rw [h]
    · left; simp
    · right; rfl
  have hW : ζ ^ 4 + ζ ^ 2 + 1 = 0 := by
    have h4 : (ζ ^ 2) ^ 2 = ζ ^ 4 := by ring
    rw [← h4]
    rcases hζ_sq with h | h <;> rw [h]
    · exact om2_sq_add
    · linear_combination om2_sq_add + om2 * om2_cube
  have hsin_pos : 0 < Real.sin (z.1 + z.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1, hz.2.1]) hz.2.2
  have hsin_ne : Real.sin (z.1 + z.2) ≠ 0 := ne_of_gt hsin_pos
  have hsign_inv : ∀ n : ℕ, ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    intro n; rw [← inv_pow, inv_neg, inv_one]
  have hab3_eq : (a * b) ^ 3 = (-1 : ℂ) ^ (o0.val + o1.val) * Complex.exp (Complex.I * ((z.1 + z.2 : ℝ) : ℂ)) := by
    dsimp only [a, b]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    have hang : (3 : ℕ) * (Complex.I * α + Complex.I * β) =
        Complex.I * ((z.1 + z.2 : ℝ) : ℂ) + ((o0.val - o1.val : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      dsimp only [α, β]; push_cast; ring
    rw [hang, Complex.exp_add, mul_comm (Complex.exp (Complex.I * ((z.1 + z.2 : ℝ) : ℂ)))]
    congr 1
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rcases Nat.even_or_odd (o0.val + o1.val) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even ((o0.val : ℤ) - (o1.val : ℤ)) := ⟨(k : ℤ) - o1.val, by omega⟩
      have hevn : Even (o0.val + o1.val) := ⟨k, hk⟩
      rw [hev.neg_one_zpow, hevn.neg_one_pow]
    · have hodd : Odd ((o0.val : ℤ) - (o1.val : ℤ)) := ⟨(k : ℤ) - o1.val, by omega⟩
      have hoddn : Odd (o0.val + o1.val) := ⟨k, hk⟩
      rw [hodd.neg_one_zpow, hoddn.neg_one_pow]
  have ha3_eq : a ^ 3 = (-1 : ℂ) ^ o0.val * Complex.exp (Complex.I * z.1) := by
    dsimp only [a]
    rw [← Complex.exp_nat_mul]
    have hang : (3 : ℕ) * (Complex.I * α) = Complex.I * z.1 + (o0.val : ℕ) * (Real.pi * Complex.I) := by
      dsimp only [α]; push_cast; ring
    rw [hang, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_comm]
  have hb3_eq : b ^ 3 = (-1 : ℂ) ^ o1.val * Complex.exp (Complex.I * z.2) := by
    dsimp only [b]
    rw [← Complex.exp_nat_mul]
    have hang : (3 : ℕ) * (Complex.I * β) = Complex.I * z.2 + ((-o1.val : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      dsimp only [β]; push_cast; ring
    rw [hang, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]
    congr 1
    rw [zpow_neg, zpow_natCast, hsign_inv]
  have hV2_s : ((Real.sin z.2 / Real.sin (z.1 + z.2) : ℝ) : ℂ) * (-1 : ℂ) ^ o0.val =
      (b ^ 3 - (b ^ 3)⁻¹) / ((a * b) ^ 3 - ((a * b) ^ 3)⁻¹) := by
    rw [hb3_eq, hab3_eq, mul_inv, mul_inv, hsign_inv, hsign_inv, ← mul_sub, ← mul_sub,
        exp_I_sub_inv z.2, exp_I_sub_inv (z.1 + z.2)]
    have hI0 : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hs0 : (Real.sin (z.1 + z.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    have hpow : (-1 : ℂ) ^ (o0.val + o1.val) = (-1 : ℂ) ^ o0.val * (-1 : ℂ) ^ o1.val := pow_add _ _ _
    have hpm : (-1 : ℂ) ^ o0.val * (-1 : ℂ) ^ o0.val = 1 := by rw [← mul_pow]; simp
    have hpm1 : (-1 : ℂ) ^ o1.val ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpm0 : (-1 : ℂ) ^ o0.val ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow, Complex.ofReal_div]
    field_simp [hI0, hs0, hpm0, hpm1]
    linear_combination (Real.sin z.2 : ℂ) * hpm
  have hD : a ^ 6 * b ^ 6 - 1 ≠ 0 := by
    intro hc
    have h1 : (a * b) ^ 3 - ((a * b) ^ 3)⁻¹ = 0 := by
      have hab3 : (a * b) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero ha0 hb0)
      rw [← mul_eq_zero_iff_right hab3, sub_mul, inv_mul_cancel₀ hab3]
      linear_combination hc
    rw [hab3_eq, mul_inv, hsign_inv, ← mul_sub, exp_I_sub_inv (z.1 + z.2)] at h1
    have hpm : (-1 : ℂ) ^ (o0.val + o1.val) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 := (mul_eq_zero.mp h1).resolve_left hpm
    have hI0 : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact hsin_ne (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hI0))
  set s : ℂ := (b ^ 3 - (b ^ 3)⁻¹) / ((a * b) ^ 3 - ((a * b) ^ 3)⁻¹)
  have htoC_smul : ∀ (r θ : ℝ), toC (r * Real.cos θ, r * Real.sin θ) = (r : ℂ) * Complex.exp (Complex.I * θ) := by
    intro r θ; rw [← toC_unit θ]; apply Complex.ext <;> simp [toC]
  have hstar_smul : ∀ (r θ : ℝ), star (toC (r * Real.cos θ, r * Real.sin θ)) = (r : ℂ) * (Complex.exp (Complex.I * θ))⁻¹ := by
    intro r θ; rw [htoC_smul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_exp_I, mul_comm]
  have hV2_form : vertex z 2 = (Real.sin z.2 / Real.sin (z.1 + z.2) * Real.cos z.1,
                                Real.sin z.2 / Real.sin (z.1 + z.2) * Real.sin z.1) := by
    simp [vertex]
  have htoC_V2 : toC (vertex z 2) = s * a ^ 3 := by
    rw [hV2_form, htoC_smul, ha3_eq, ← hV2_s]
    have hpm : (-1 : ℂ) ^ o0.val * (-1 : ℂ) ^ o0.val = 1 := by rw [← mul_pow]; simp
    linear_combination ((Real.sin z.2 / Real.sin (z.1 + z.2) : ℝ) : ℂ) * Complex.exp (Complex.I * z.1) * hpm.symm
  have hstar_V2 : star (toC (vertex z 2)) = s * (a ^ 3)⁻¹ := by
    rw [hV2_form, hstar_smul, ha3_eq, mul_inv, hsign_inv, ← hV2_s]
    have hpm : (-1 : ℂ) ^ o0.val * (-1 : ℂ) ^ o0.val = 1 := by rw [← mul_pow]; simp
    linear_combination ((Real.sin z.2 / Real.sin (z.1 + z.2) : ℝ) : ℂ) * (Complex.exp (Complex.I * z.1))⁻¹ * hpm.symm
  have hm01 : meet (vertex z 0) (Real.cos α, Real.sin α) (vertex z 1) (Real.cos (-β), Real.sin (-β)) = some (P i01) := by
    have hr := hP i01; unfold rawMeet at hr; rw [pairOf_idxOf] at hr
    change meet (vertex z 0) (direction z 0 ⟨2 * o0.val, by omega⟩) (vertex z 1) (direction z 1 ⟨2 * o1.val, by omega⟩) = some (P i01) at hr
    refine meet_of_dir_sign ?_ ?_ hr
    · rw [direction_eq]; apply exp_I_neg_eq_neg; refine ⟨0, ?_⟩
      have h1 : (2 * o0.val) % 2 + 1 = 1 := by omega
      have h2 : (2 * o0.val) / 2 = o0.val := by omega
      rw [h1, h2]; simp [baseTheta, α]
    · rw [direction_eq]; apply exp_I_neg_eq_neg; refine ⟨1, ?_⟩
      have h1 : (2 * o1.val) % 2 + 1 = 1 := by omega
      have h2 : (2 * o1.val) / 2 = o1.val := by omega
      rw [h1, h2]; simp [baseTheta, β]; ring
  have hm02 : meet (vertex z 0) (Real.cos (2 * α), Real.sin (2 * α))
      (vertex z 2) (Real.cos (3 * α + γ), Real.sin (3 * α + γ)) = some (P i02) := by
    have hr := hP i02; unfold rawMeet at hr; rw [pairOf_idxOf] at hr
    change meet (vertex z 0) (direction z 0 ⟨2 * ((3 - o0.val) % 3) + 1, by omega⟩) (vertex z 2) (direction z 2 ⟨2 * o2.val, by omega⟩) = some (P i02) at hr
    refine meet_of_dir_sign ?_ ?_ hr
    · rw [direction_eq]; apply exp_I_neg_eq_neg
      have h1 : (2 * ((3 - o0.val) % 3) + 1) % 2 + 1 = 2 := by omega
      have h2 : (2 * ((3 - o0.val) % 3) + 1) / 2 = (3 - o0.val) % 3 := by omega
      rw [h1, h2]
      have hmod_o0 : ∀ v : ℕ, v < 3 → ∃ k : ℤ,
          ((3 - v) % 3 : ℕ) * Real.pi / 3 = (2 * (v : ℝ)) * Real.pi / 3 + (k : ℝ) * Real.pi := by
        intro v hv; interval_cases v
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
      obtain ⟨k, hk⟩ := hmod_o0 o0.val o0.isLt
      refine ⟨k, ?_⟩
      simp only [baseTheta, α, ↓reduceIte]; push_cast; linarith
    · rw [direction_eq]; apply exp_I_neg_eq_neg
      have h1 : (2 * o2.val) % 2 + 1 = 1 := by omega
      have h2 : (2 * o2.val) / 2 = o2.val := by omega
      rw [h1, h2]
      refine ⟨1 - (o0.val : ℤ), ?_⟩
      simp [baseTheta, α, γ]; ring
  have hm12 : meet (vertex z 1) (Real.cos (-2 * β), Real.sin (-2 * β))
      (vertex z 2) (Real.cos (3 * α + 2 * γ), Real.sin (3 * α + 2 * γ)) = some (P i12) := by
    have hr := hP i12; unfold rawMeet at hr; rw [pairOf_idxOf] at hr
    change meet (vertex z 1) (direction z 1 ⟨2 * ((3 - o1.val) % 3) + 1, by omega⟩) (vertex z 2) (direction z 2 ⟨2 * ((3 - o2.val) % 3) + 1, by omega⟩) = some (P i12) at hr
    refine meet_of_dir_sign ?_ ?_ hr
    · rw [direction_eq]; apply exp_I_neg_eq_neg
      have h1 : (2 * ((3 - o1.val) % 3) + 1) % 2 + 1 = 2 := by omega
      have h2 : (2 * ((3 - o1.val) % 3) + 1) / 2 = (3 - o1.val) % 3 := by omega
      rw [h1, h2]
      have hmod_o1 : ∀ v : ℕ, v < 3 → ∃ k : ℤ,
          ((3 - v) % 3 : ℕ) * Real.pi / 3 = (2 * (v : ℝ)) * Real.pi / 3 + (k : ℝ) * Real.pi := by
        intro v hv; interval_cases v
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
      obtain ⟨k, hk⟩ := hmod_o1 o1.val o1.isLt
      refine ⟨1 + k, ?_⟩
      simp only [baseTheta, β, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; push_cast; linarith
    · rw [direction_eq]; apply exp_I_neg_eq_neg
      have h1 : (2 * ((3 - o2.val) % 3) + 1) % 2 + 1 = 2 := by omega
      have h2 : (2 * ((3 - o2.val) % 3) + 1) / 2 = (3 - o2.val) % 3 := by omega
      rw [h1, h2]
      have hmod_o2 : ∀ v : ℕ, v < 3 → ∃ k : ℤ,
          ((3 - v) % 3 : ℕ) * Real.pi / 3 = (2 * (v : ℝ)) * Real.pi / 3 + (k : ℝ) * Real.pi := by
        intro v hv; interval_cases v
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
      obtain ⟨k, hk⟩ := hmod_o2 o2.val o2.isLt
      refine ⟨1 - (o0.val : ℤ) + k, ?_⟩
      simp only [baseTheta, α, γ, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      push_cast; linarith
  have det_ne_of_meet : ∀ {p0 u p1 v q : Point}, meet p0 u p1 v = some q →
      star (toC u) * toC v - toC u * star (toC v) ≠ 0 := by
    intro p0 u p1 v q hm hc
    have hd0 : det u v ≠ 0 := by
      intro h0; unfold meet at hm; rw [if_pos h0] at hm; simp at hm
    have := det_complex u v
    rw [hc, zero_div] at this
    exact hd0 (Complex.ofReal_eq_zero.mp this)
  have hden01_c := det_ne_of_meet hm01
  have hden02_c := det_ne_of_meet hm02
  have hden12_c := det_ne_of_meet hm12
  have hu_a : toC (Real.cos α, Real.sin α) = a := toC_unit α
  have hu_a2 : toC (Real.cos (2 * α), Real.sin (2 * α)) = a ^ 2 := by
    rw [toC_unit, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu_bm1 : toC (Real.cos (-β), Real.sin (-β)) = b⁻¹ := by
    rw [toC_unit, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hu_bm2 : toC (Real.cos (-2 * β), Real.sin (-2 * β)) = b⁻¹ ^ 2 := by
    rw [toC_unit, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hu_a3c : toC (Real.cos (3 * α + γ), Real.sin (3 * α + γ)) = a ^ 3 * c := by
    rw [toC_unit, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hu_a3c2 : toC (Real.cos (3 * α + 2 * γ), Real.sin (3 * α + 2 * γ)) = a ^ 3 * c ^ 2 := by
    rw [toC_unit, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hs_a : star a = a⁻¹ := star_exp_I α
  have hs_b : star b = b⁻¹ := star_exp_I β
  have hs_c : star c = c⁻¹ := star_exp_I γ
  have htoC_V0 : toC (vertex z 0) = 0 := by apply Complex.ext <;> simp [vertex, toC]
  have htoC_V1 : toC (vertex z 1) = 1 := by apply Complex.ext <;> simp [vertex, toC]
  have hc_eq : c = ζ / (a * b) := by dsimp only [ζ]; field_simp
  have hstar_a2 : star (a ^ 2) = (a ^ 2)⁻¹ := by rw [star_pow, hs_a, inv_pow]
  have hstar_bm2 : star (b⁻¹ ^ 2) = (b⁻¹ ^ 2)⁻¹ := by rw [star_pow, star_inv₀, hs_b, inv_inv, inv_pow, inv_inv]
  have hstar_a3c : star (a ^ 3 * c) = (a ^ 3 * c)⁻¹ := by rw [star_mul, star_pow, hs_a, hs_c, mul_inv, inv_pow, mul_comm]
  have hstar_a3c2 : star (a ^ 3 * c ^ 2) = (a ^ 3 * c ^ 2)⁻¹ := by
    rw [star_mul, star_pow, star_pow, hs_a, hs_c, mul_inv, inv_pow, inv_pow, mul_comm]
  have hp01 : toC (P i01) = a * ((b⁻¹ - b) / (a⁻¹ * b⁻¹ - a * b)) := by
    have h := toC_meet hm01 hden01_c
    rw [htoC_V0, htoC_V1, hu_a, hu_bm1, hs_a, star_inv₀, hs_b, inv_inv] at h
    simpa using h
  have hp02 : toC (P i02) = a ^ 2 * ((s * (a ^ 3)⁻¹ * (a ^ 3 * c) - s * a ^ 3 * (a ^ 3 * c)⁻¹) /
      ((a ^ 2)⁻¹ * (a ^ 3 * c) - a ^ 2 * (a ^ 3 * c)⁻¹)) := by
    have h := toC_meet hm02 hden02_c
    rw [htoC_V0, hu_a2, hu_a3c, sub_zero, hstar_V2, htoC_V2, hstar_a2, hstar_a3c] at h
    simpa using h
  have hp12 : toC (P i12) = 1 + b⁻¹ ^ 2 * (((s * (a ^ 3)⁻¹ - 1) * (a ^ 3 * c ^ 2) - (s * a ^ 3 - 1) * (a ^ 3 * c ^ 2)⁻¹) /
      ((b⁻¹ ^ 2)⁻¹ * (a ^ 3 * c ^ 2) - b⁻¹ ^ 2 * (a ^ 3 * c ^ 2)⁻¹)) := by
    have h := toC_meet hm12 hden12_c
    rw [htoC_V1, hu_bm2, hu_a3c2, star_sub, star_one, hstar_V2, htoC_V2, hstar_bm2, hstar_a3c2] at h
    exact h
  have hd01 : a⁻¹ * b⁻¹ - a * b ≠ 0 := by
    rw [hu_a, hu_bm1, hs_a, star_inv₀, hs_b, inv_inv] at hden01_c; exact hden01_c
  have hd02 : (a ^ 2)⁻¹ * (a ^ 2 * ζ * b⁻¹) - a ^ 2 * (a ^ 2 * ζ * b⁻¹)⁻¹ ≠ 0 := by
    rw [hu_a2, hu_a3c, hstar_a2, hstar_a3c] at hden02_c
    have hca : a ^ 3 * c = a ^ 2 * ζ * b⁻¹ := by rw [hc_eq]; field_simp
    rwa [hca] at hden02_c
  have hd12 : (b ^ 2) * (a * ζ ^ 2 * (b ^ 2)⁻¹) - (b ^ 2)⁻¹ * (a * ζ ^ 2 * (b ^ 2)⁻¹)⁻¹ ≠ 0 := by
    rw [hu_bm2, hu_a3c2, hstar_bm2, hstar_a3c2] at hden12_c
    have hca : a ^ 3 * c ^ 2 = a * ζ ^ 2 * (b ^ 2)⁻¹ := by rw [hc_eq]; field_simp
    have hbm : (b⁻¹ ^ 2)⁻¹ = b ^ 2 := by rw [inv_pow, inv_inv]
    have hbm' : b⁻¹ ^ 2 = (b ^ 2)⁻¹ := inv_pow b 2
    rwa [hca, hbm, hbm'] at hden12_c
  have hsum := morley_alg ha0 hb0 hζ0 hW hD hd01 hd02 hd12
  dsimp only at hsum
  rw [← hc_eq] at hsum
  have hsum' : toC (P i01) + ζ ^ 2 * toC (P i12) + (ζ ^ 2) ^ 2 * toC (P i02) = 0 := by
    rw [hp01, hp02, hp12]
    convert hsum using 2; ring
  have hne : P i01 ≠ P i12 := by
    intro hc; have := hinj hc
    have hval := congrArg Fin.val this
    simp only [idxOf, i01, i12] at hval; omega
  exact isEquil_of_complex_eq hne hζ_sq hsum'

/-! ### Explicit Finset of the 54 generic index triples -/

def sort3 (a b c : Nat) : Nat :=
  let (a1, b1) := if a ≤ b then (a, b) else (b, a)
  let (b2, c2) := if b1 ≤ c then (b1, c) else (c, b1)
  let (a3, b3) := if a1 ≤ b2 then (a1, b2) else (b2, a1)
  a3 * 16384 + b3 * 128 + c2

def tripleKey (i j k : Fin 108) : Nat := sort3 i.val j.val k.val

def generic54TriplesList : List (Fin 108 × Fin 108 × Fin 108) :=
  let tv := (List.finRange 3).flatMap fun e =>
    (List.finRange 2).flatMap fun m1 =>
      (List.finRange 2).flatMap fun m2 =>
        (List.finRange 3).map fun d =>
          (idxOf e ⟨m1.val, by omega⟩ ⟨2 * d.val + m2.val, by omega⟩,
           idxOf e ⟨2 + m1.val, by omega⟩ ⟨2 * ((d.val + 1) % 3) + m2.val, by omega⟩,
           idxOf e ⟨4 + m1.val, by omega⟩ ⟨2 * ((d.val + 2) % 3) + m2.val, by omega⟩)
  let mo := (List.finRange 3).flatMap fun o0 =>
    (List.finRange 3).flatMap fun o1 =>
      (List.finRange 3).filterMap fun o2 =>
        if (o0.val + 2 * o1.val + o2.val) % 3 ≠ 2 then
          some (idxOf 0 ⟨2 * o0.val, by omega⟩ ⟨2 * o1.val, by omega⟩,
                idxOf 1 ⟨2 * ((3 - o0.val) % 3) + 1, by omega⟩ ⟨2 * o2.val, by omega⟩,
                idxOf 2 ⟨2 * ((3 - o1.val) % 3) + 1, by omega⟩ ⟨2 * ((3 - o2.val) % 3) + 1, by omega⟩)
        else none
  tv ++ mo

def generic54Keys : List Nat :=
  generic54TriplesList.map fun ⟨a, b, c⟩ => tripleKey a b c

def generic54 : Finset (Finset (Fin 108)) :=
  (generic54TriplesList.map fun ⟨a, b, c⟩ => ({a, b, c} : Finset (Fin 108))).toFinset

lemma sort3_ord (a b c : Fin 108) :
    ∃ p q r : Fin 108, p.val ≤ q.val ∧ q.val ≤ r.val ∧
      ({a, b, c} : Finset (Fin 108)) = {p, q, r} ∧
      sort3 a.val b.val c.val = p.val * 16384 + q.val * 128 + r.val := by
  by_cases h1 : a.val ≤ b.val
  · by_cases h2 : b.val ≤ c.val
    · exact ⟨a, b, c, h1, h2, rfl, by simp [sort3, h1, h2]⟩
    · by_cases h3 : a.val ≤ c.val
      · exact ⟨a, c, b, h3, by omega, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
      · exact ⟨c, a, b, by omega, h1, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
  · by_cases h2 : a.val ≤ c.val
    · have hba : b.val ≤ a.val := by omega
      exact ⟨b, a, c, hba, h2, by ext w; simp; tauto, by simp [sort3, h1, h2, hba]⟩
    · by_cases h3 : b.val ≤ c.val
      · exact ⟨b, c, a, h3, by omega, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
      · exact ⟨c, b, a, by omega, by omega, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩

lemma sort3_eq_iff {a b c a' b' c' : Fin 108} :
    sort3 a.val b.val c.val = sort3 a'.val b'.val c'.val →
    ({a, b, c} : Finset (Fin 108)) = {a', b', c'} := by
  intro h
  obtain ⟨p, q, r, _, _, h1, hk1⟩ := sort3_ord a b c
  obtain ⟨p', q', r', _, _, h2, hk2⟩ := sort3_ord a' b' c'
  rw [hk1, hk2] at h
  have hp : p = p' := Fin.ext (by omega)
  have hq : q = q' := Fin.ext (by omega)
  have hr : r = r' := Fin.ext (by omega)
  rw [h1, h2, hp, hq, hr]

lemma finset3_eq_imp_sort3_eq {a b c a' b' c' : Fin 108}
    (hd : a ≠ b ∧ b ≠ c ∧ a ≠ c) (hd' : a' ≠ b' ∧ b' ≠ c' ∧ a' ≠ c')
    (heq : ({a, b, c} : Finset (Fin 108)) = {a', b', c'}) :
    sort3 a.val b.val c.val = sort3 a'.val b'.val c'.val := by
  obtain ⟨p, q, r, hpq, hqr, h1, hk1⟩ := sort3_ord a b c
  obtain ⟨p', q', r', hpq', hqr', h2, hk2⟩ := sort3_ord a' b' c'
  have hc1 : ({p, q, r} : Finset (Fin 108)).card = 3 := by
    rw [← h1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd.2.1]
    · simp [hd.1, hd.2.2]
  have hc2 : ({p', q', r'} : Finset (Fin 108)).card = 3 := by
    rw [← h2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd'.2.1]
    · simp [hd'.1, hd'.2.2]
  have hpqr_lt : p.val < q.val ∧ q.val < r.val := by
    have hne1 : p ≠ q := by intro h; subst h; simp at hc1; have := Finset.card_le_two (a := p) (b := r); omega
    have hne2 : q ≠ r := by intro h; subst h; simp at hc1; have := Finset.card_le_two (a := p) (b := q); omega
    exact ⟨by omega, by omega⟩
  have hpqr'_lt : p'.val < q'.val ∧ q'.val < r'.val := by
    have hne1 : p' ≠ q' := by intro h; subst h; simp at hc2; have := Finset.card_le_two (a := p') (b := r'); omega
    have hne2 : q' ≠ r' := by intro h; subst h; simp at hc2; have := Finset.card_le_two (a := p') (b := q'); omega
    exact ⟨by omega, by omega⟩
  have hset : ({p, q, r} : Finset (Fin 108)) = {p', q', r'} := by rw [← h1, ← h2, heq]
  have hmem : ∀ x, x ∈ ({p, q, r} : Finset (Fin 108)) ↔ x ∈ ({p', q', r'} : Finset (Fin 108)) := by
    intro x; rw [hset]
  have hp_in := (hmem p).mp (by simp); have hq_in := (hmem q).mp (by simp); have hr_in := (hmem r).mp (by simp)
  have hp'_in := (hmem p').mpr (by simp); have hq'_in := (hmem q').mpr (by simp); have hr'_in := (hmem r').mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in hr_in hp'_in hq'_in hr'_in
  have hpeq : p.val = p'.val := by
    have hle1 : p'.val ≤ p.val := by rcases hp_in with rfl | rfl | rfl <;> omega
    have hle2 : p.val ≤ p'.val := by rcases hp'_in with rfl | rfl | rfl <;> omega
    omega
  have hreq : r.val = r'.val := by
    have hle1 : r.val ≤ r'.val := by rcases hr_in with rfl | rfl | rfl <;> omega
    have hle2 : r'.val ≤ r.val := by rcases hr'_in with rfl | rfl | rfl <;> omega
    omega
  have hqeq : q.val = q'.val := by
    rcases hq_in with h | h | h
    · have := congrArg Fin.val h; omega
    · exact congrArg Fin.val h
    · have := congrArg Fin.val h; omega
  rw [hk1, hk2, hpeq, hqeq, hreq]

lemma generic54_list_props :
    generic54TriplesList.length = 54 ∧
    generic54Keys.Nodup ∧
    generic54TriplesList.all (fun ⟨a, b, c⟩ => a != b && b != c && a != c) = true := by decide

lemma generic54_card : generic54.card = 54 := by
  have ⟨hlen, hnodup, hdist⟩ := generic54_list_props
  have hnodup_sets : (generic54TriplesList.map fun ⟨a, b, c⟩ => ({a, b, c} : Finset (Fin 108))).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi_mem : generic54TriplesList[i.val] ∈ generic54TriplesList := List.getElem_mem _
    have hj_mem : generic54TriplesList[j.val] ∈ generic54TriplesList := List.getElem_mem _
    have hdi := List.all_eq_true.mp hdist _ hi_mem
    have hdj := List.all_eq_true.mp hdist _ hj_mem
    simp only [Bool.and_eq_true, bne_iff_ne] at hdi hdj
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    have hkey := finset3_eq_imp_sort3_eq ⟨hdi.1.1, hdi.1.2, hdi.2⟩ ⟨hdj.1.1, hdj.1.2, hdj.2⟩ hij
    have hnk := List.nodup_iff_injective_get.mp hnodup
    have hi_lt : i.val < generic54TriplesList.length := by simpa using i.isLt
    have hj_lt : j.val < generic54TriplesList.length := by simpa using j.isLt
    have hi' : (⟨i.val, by simp [generic54Keys, hi_lt]⟩ : Fin generic54Keys.length) =
               ⟨j.val, by simp [generic54Keys, hj_lt]⟩ := by
      apply hnk
      simpa [generic54Keys, tripleKey] using hkey
    exact Fin.ext (congrArg Fin.val hi')
  unfold generic54
  rw [List.toFinset_card_of_nodup hnodup_sets, List.length_map, hlen]

lemma generic54_card3 : ∀ s ∈ generic54, s.card = 3 := by
  have hdist := generic54_list_props.2.2
  intro s hs
  unfold generic54 at hs
  rw [List.mem_toFinset, List.mem_map] at hs
  rcases hs with ⟨⟨a, b, c⟩, hmem, rfl⟩
  have hd := List.all_eq_true.mp hdist _ hmem
  simp only [Bool.and_eq_true, bne_iff_ne] at hd
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hd.1.2]
  · simp [hd.1.1, hd.2]

lemma mem_generic54_of_key {i j k : Fin 108} (h : generic54Keys.contains (tripleKey i j k) = true) :
    ({i, j, k} : Finset (Fin 108)) ∈ generic54 := by
  rw [List.contains_iff_exists_mem_beq] at h
  rcases h with ⟨key, hmem, hbeq⟩
  have hkeq : key = tripleKey i j k := (by simpa using hbeq : tripleKey i j k = key).symm
  unfold generic54Keys at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨a, b, c⟩, htmem, htk⟩
  have hset := sort3_eq_iff (htk.trans hkeq).symm
  rw [hset]
  unfold generic54
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨(a, b, c), htmem, rfl⟩

/-! ## Section 3: Polymorphic `meetPoly`, polynomial openness/density, and generic upper bound -/

def cmulR {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def cconjR {R : Type*} [CommRing R] (a : R × R) : R × R := (a.1, -a.2)

def cpowR {R : Type*} [CommRing R] (a : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => cmulR (cpowR a n) a

def W2R {R : Type*} [CommRing R] (s3 : R) : ℕ → R × R
  | 0 => (2, 0)
  | 1 => (1, s3)
  | _ => (-1, s3)

def vertPoly {R : Type*} [CommRing R] (c1 s1 c2 s2 : R) (v : Fin 3) : R × R × R :=
  let u3 := cpowR (c1, s1) 3
  let v3 := cpowR (c2, s2) 3
  match v.val with
  | 0 => (0, 0, 1)
  | 1 => (1, 0, 1)
  | _ => (v3.2 * u3.1, v3.2 * u3.2, u3.1 * v3.2 + u3.2 * v3.1)

def dirPoly {R : Type*} [CommRing R] (c1 s1 c2 s2 s3 : R) (v : Fin 3) (k : Fin 6) : R × R :=
  let u := (c1, s1)
  let vv := (c2, s2)
  let m := k.val % 2 + 1
  let off := W2R s3 (k.val / 2)
  let base :=
    match v.val with
    | 0 => cpowR u m
    | 1 =>
      let bm := cconjR (cpowR vv m)
      (-bm.1, -bm.2)
    | _ =>
      let wm := W2R s3 m
      let b1 := cmulR wm (cmulR (cpowR u (3 - m)) (cconjR (cpowR vv m)))
      (-b1.1, -b1.2)
  cmulR base off

def meetPoly {R : Type*} [CommRing R] (c1 s1 c2 s2 s3 : R) (i : Fin 108) : R × R × R :=
  let p := pairOf i
  let a := vertPoly c1 s1 c2 s2 p.1.1
  let b := vertPoly c1 s1 c2 s2 p.2.1
  let du := dirPoly c1 s1 c2 s2 s3 p.1.1 p.1.2
  let dv := dirPoly c1 s1 c2 s2 s3 p.2.1 p.2.2
  let dt := du.1 * dv.2 - du.2 * dv.1
  let numT := (b.1 * a.2.2 - a.1 * b.2.2) * dv.2 - (b.2.1 * a.2.2 - a.2.1 * b.2.2) * dv.1
  (a.1 * b.2.2 * dt + numT * du.1, a.2.1 * b.2.2 * dt + numT * du.2, a.2.2 * b.2.2 * dt)

lemma map_cmulR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R × R) :
    (f (cmulR a b).1, f (cmulR a b).2) = cmulR (f a.1, f a.2) (f b.1, f b.2) := by
  simp [cmulR]

lemma map_cpowR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R × R) (n : ℕ) :
    (f (cpowR a n).1, f (cpowR a n).2) = cpowR (f a.1, f a.2) n := by
  induction n with
  | zero => simp [cpowR]
  | succ n ih =>
    simp only [cpowR, map_cmulR, ih]

lemma map_W2R {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s3 : R) (j : ℕ) :
    (f (W2R s3 j).1, f (W2R s3 j).2) = W2R (f s3) j := by
  match j with
  | 0 => simp [W2R, map_ofNat]
  | 1 => simp [W2R]
  | n + 2 => simp [W2R]

lemma map_vertPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c1 s1 c2 s2 : R) (v : Fin 3) :
    let r := vertPoly c1 s1 c2 s2 v
    (f r.1, f r.2.1, f r.2.2) = vertPoly (f c1) (f s1) (f c2) (f s2) v := by
  have hu := map_cpowR f (c1, s1) 3
  have hv := map_cpowR f (c2, s2) 3
  have hu1 : f (cpowR (c1, s1) 3).1 = (cpowR (f c1, f s1) 3).1 := congrArg Prod.fst hu
  have hu2 : f (cpowR (c1, s1) 3).2 = (cpowR (f c1, f s1) 3).2 := congrArg Prod.snd hu
  have hv1 : f (cpowR (c2, s2) 3).1 = (cpowR (f c2, f s2) 3).1 := congrArg Prod.fst hv
  have hv2 : f (cpowR (c2, s2) 3).2 = (cpowR (f c2, f s2) 3).2 := congrArg Prod.snd hv
  fin_cases v <;> simp [vertPoly, hu1, hu2, hv1, hv2]

lemma map_dirPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c1 s1 c2 s2 s3 : R) (v : Fin 3) (k : Fin 6) :
    let r := dirPoly c1 s1 c2 s2 s3 v k
    (f r.1, f r.2) = dirPoly (f c1) (f s1) (f c2) (f s2) (f s3) v k := by
  unfold dirPoly
  dsimp only
  rw [map_cmulR, map_W2R]
  congr 1
  fin_cases v
  · exact map_cpowR f (c1, s1) _
  · have h := map_cpowR f (c2, s2) (k.val % 2 + 1)
    have h1 : f (cpowR (c2, s2) (k.val % 2 + 1)).1 = (cpowR (f c2, f s2) (k.val % 2 + 1)).1 := congrArg Prod.fst h
    have h2 : f (cpowR (c2, s2) (k.val % 2 + 1)).2 = (cpowR (f c2, f s2) (k.val % 2 + 1)).2 := congrArg Prod.snd h
    simp [cconjR, h1, h2]
  · have hu := map_cpowR f (c1, s1) (3 - (k.val % 2 + 1))
    have hv := map_cpowR f (c2, s2) (k.val % 2 + 1)
    have hw := map_W2R f s3 (k.val % 2 + 1)
    have hv1 : f (cpowR (c2, s2) (k.val % 2 + 1)).1 = (cpowR (f c2, f s2) (k.val % 2 + 1)).1 := congrArg Prod.fst hv
    have hv2 : f (cpowR (c2, s2) (k.val % 2 + 1)).2 = (cpowR (f c2, f s2) (k.val % 2 + 1)).2 := congrArg Prod.snd hv
    have h1 : (f (cconjR (cpowR (c2, s2) (k.val % 2 + 1))).1,
               f (cconjR (cpowR (c2, s2) (k.val % 2 + 1))).2) =
        cconjR (cpowR (f c2, f s2) (k.val % 2 + 1)) := by
      simp [cconjR, hv1, hv2]
    have h2 : (f (cmulR (W2R s3 (k.val % 2 + 1))
                  (cmulR (cpowR (c1, s1) (3 - (k.val % 2 + 1))) (cconjR (cpowR (c2, s2) (k.val % 2 + 1))))).1,
               f (cmulR (W2R s3 (k.val % 2 + 1))
                  (cmulR (cpowR (c1, s1) (3 - (k.val % 2 + 1))) (cconjR (cpowR (c2, s2) (k.val % 2 + 1))))).2) =
        cmulR (W2R (f s3) (k.val % 2 + 1))
          (cmulR (cpowR (f c1, f s1) (3 - (k.val % 2 + 1))) (cconjR (cpowR (f c2, f s2) (k.val % 2 + 1)))) := by
      rw [map_cmulR, map_cmulR, hw, hu, h1]
    have h21 := congrArg Prod.fst h2
    have h22 := congrArg Prod.snd h2
    dsimp only at h21 h22
    apply Prod.ext <;> simp only [map_neg, h21, h22]

lemma map_meetPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c1 s1 c2 s2 s3 : R) (i : Fin 108) :
    let r := meetPoly c1 s1 c2 s2 s3 i
    (f r.1, f r.2.1, f r.2.2) = meetPoly (f c1) (f s1) (f c2) (f s2) (f s3) i := by
  unfold meetPoly
  dsimp only
  have ha := map_vertPoly f c1 s1 c2 s2 (pairOf i).1.1
  have hb := map_vertPoly f c1 s1 c2 s2 (pairOf i).2.1
  have hu := map_dirPoly f c1 s1 c2 s2 s3 (pairOf i).1.1 (pairOf i).1.2
  have hv := map_dirPoly f c1 s1 c2 s2 s3 (pairOf i).2.1 (pairOf i).2.2
  dsimp only at ha hb hu hv
  have ha1 := congrArg Prod.fst ha; have ha2 := congrArg (fun x => x.2.1) ha; have ha3 := congrArg (fun x => x.2.2) ha
  have hb1 := congrArg Prod.fst hb; have hb2 := congrArg (fun x => x.2.1) hb; have hb3 := congrArg (fun x => x.2.2) hb
  have hu1 := congrArg Prod.fst hu; have hu2 := congrArg Prod.snd hu
  have hv1 := congrArg Prod.fst hv; have hv2 := congrArg Prod.snd hv
  dsimp only at ha1 ha2 ha3 hb1 hb2 hb3 hu1 hu2 hv1 hv2
  simp [ha1, ha2, ha3, hb1, hb2, hb3, hu1, hu2, hv1, hv2]

/-! ### Relating `meetPoly` in `ℝ` to `rawMeet z` -/

lemma cpowR_cos_sin (lam θ : ℝ) (n : ℕ) :
    cpowR (lam * Real.cos θ, lam * Real.sin θ) n =
      (lam ^ n * Real.cos (n * θ), lam ^ n * Real.sin (n * θ)) := by
  induction n with
  | zero => simp [cpowR]
  | succ n ih =>
    simp only [cpowR, ih, cmulR, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.cos_add, Real.sin_add, pow_succ]
    apply Prod.ext <;> ring

lemma W2R_cos_sin (j : ℕ) (hj : j ≤ 2) :
    W2R (Real.sqrt 3) j = (2 * Real.cos ((j : ℝ) * Real.pi / 3), 2 * Real.sin ((j : ℝ) * Real.pi / 3)) := by
  interval_cases j
  · simp [W2R]
  · apply Prod.ext
    · simp [W2R, Real.cos_pi_div_three]
    · simp [W2R, Real.sin_pi_div_three]; ring
  · have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    apply Prod.ext <;> simp [W2R, hc, hs] <;> ring

lemma cmulR_cos_sin (r1 θ1 r2 θ2 : ℝ) :
    cmulR (r1 * Real.cos θ1, r1 * Real.sin θ1) (r2 * Real.cos θ2, r2 * Real.sin θ2) =
      (r1 * r2 * Real.cos (θ1 + θ2), r1 * r2 * Real.sin (θ1 + θ2)) := by
  simp only [cmulR, Real.cos_add, Real.sin_add]
  apply Prod.ext <;> ring

lemma vertPoly_real {z : Point} (hz : z ∈ shapes) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (v : Fin 3) :
    let r := vertPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) v
    0 < r.2.2 ∧ r.1 = r.2.2 * (vertex z v).1 ∧ r.2.1 = r.2.2 * (vertex z v).2 := by
  fin_cases v
  · simp [vertPoly, vertex]
  · simp [vertPoly, vertex]
  · simp only [vertPoly, cpowR_cos_sin]
    have h1 : (3 : ℕ) * (z.1 / 3) = z.1 := by push_cast; ring
    have h2 : (3 : ℕ) * (z.2 / 3) = z.2 := by push_cast; ring
    rw [h1, h2]
    have hsin : Real.sin (z.1 + z.2) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1, hz.2.1]) hz.2.2
    have hden : lam1 ^ 3 * Real.cos z.1 * (lam2 ^ 3 * Real.sin z.2) +
        lam1 ^ 3 * Real.sin z.1 * (lam2 ^ 3 * Real.cos z.2) =
        lam1 ^ 3 * lam2 ^ 3 * Real.sin (z.1 + z.2) := by
      rw [Real.sin_add]; ring
    rw [hden]
    have hV2 : vertex z 2 = (Real.sin z.2 / Real.sin (z.1 + z.2) * Real.cos z.1,
                             Real.sin z.2 / Real.sin (z.1 + z.2) * Real.sin z.1) := by simp [vertex]
    refine ⟨by positivity, ?_, ?_⟩
    · change lam2 ^ 3 * Real.sin z.2 * (lam1 ^ 3 * Real.cos z.1) =
        lam1 ^ 3 * lam2 ^ 3 * Real.sin (z.1 + z.2) * (vertex z 2).1
      rw [hV2]; dsimp only; field_simp [ne_of_gt hsin]
    · change lam2 ^ 3 * Real.sin z.2 * (lam1 ^ 3 * Real.sin z.1) =
        lam1 ^ 3 * lam2 ^ 3 * Real.sin (z.1 + z.2) * (vertex z 2).2
      rw [hV2]; dsimp only; field_simp [ne_of_gt hsin]

lemma dirPoly_real (z : Point) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (v : Fin 3) (k : Fin 6) :
    ∃ c : ℝ, 0 < c ∧
      dirPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
              (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) v k =
        (c * (direction z v k).1, c * (direction z v k).2) := by
  unfold dirPoly direction
  dsimp only
  set m := k.val % 2 + 1
  have hm : m ≤ 2 := by omega
  have hoff : k.val / 2 ≤ 2 := by omega
  rw [W2R_cos_sin (k.val / 2) hoff]
  fin_cases v
  · refine ⟨lam1 ^ m * 2, by positivity, ?_⟩
    change cmulR (cpowR (lam1 * Real.cos (z.1 / 3), lam1 * Real.sin (z.1 / 3)) m)
                 (2 * Real.cos ((k.val / 2 : ℕ) * Real.pi / 3), 2 * Real.sin ((k.val / 2 : ℕ) * Real.pi / 3)) =
           (lam1 ^ m * 2 * Real.cos ((m : ℝ) * z.1 / 3 + (k.val / 2 : ℕ) * Real.pi / 3),
            lam1 ^ m * 2 * Real.sin ((m : ℝ) * z.1 / 3 + (k.val / 2 : ℕ) * Real.pi / 3))
    rw [cpowR_cos_sin, cmulR_cos_sin]
    have hang : (m : ℝ) * (z.1 / 3) + (k.val / 2 : ℕ) * Real.pi / 3 =
        (m : ℝ) * z.1 / 3 + (k.val / 2 : ℕ) * Real.pi / 3 := by ring
    rw [hang]
  · refine ⟨lam2 ^ m * 2, by positivity, ?_⟩
    change cmulR (-(cconjR (cpowR (lam2 * Real.cos (z.2 / 3), lam2 * Real.sin (z.2 / 3)) m)).1,
                  -(cconjR (cpowR (lam2 * Real.cos (z.2 / 3), lam2 * Real.sin (z.2 / 3)) m)).2)
                 (2 * Real.cos ((k.val / 2 : ℕ) * Real.pi / 3), 2 * Real.sin ((k.val / 2 : ℕ) * Real.pi / 3)) =
           (lam2 ^ m * 2 * Real.cos (Real.pi - (m : ℝ) * z.2 / 3 + (k.val / 2 : ℕ) * Real.pi / 3),
            lam2 ^ m * 2 * Real.sin (Real.pi - (m : ℝ) * z.2 / 3 + (k.val / 2 : ℕ) * Real.pi / 3))
    rw [cpowR_cos_sin]
    have hneg : (-(cconjR (lam2 ^ m * Real.cos ((m : ℝ) * (z.2 / 3)),
                           lam2 ^ m * Real.sin ((m : ℝ) * (z.2 / 3)))).1,
                 -(cconjR (lam2 ^ m * Real.cos ((m : ℝ) * (z.2 / 3)),
                           lam2 ^ m * Real.sin ((m : ℝ) * (z.2 / 3)))).2) =
        (lam2 ^ m * Real.cos (Real.pi - (m : ℝ) * z.2 / 3),
         lam2 ^ m * Real.sin (Real.pi - (m : ℝ) * z.2 / 3)) := by
      have : (m : ℝ) * (z.2 / 3) = (m : ℝ) * z.2 / 3 := by ring
      rw [this]; apply Prod.ext <;> simp [cconjR, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [hneg, cmulR_cos_sin]
  · refine ⟨2 * (lam1 ^ (3 - m) * lam2 ^ m) * 2, by positivity, ?_⟩
    change cmulR (-(cmulR (W2R (Real.sqrt 3) m)
                    (cmulR (cpowR (lam1 * Real.cos (z.1 / 3), lam1 * Real.sin (z.1 / 3)) (3 - m))
                           (cconjR (cpowR (lam2 * Real.cos (z.2 / 3), lam2 * Real.sin (z.2 / 3)) m)))).1,
                  -(cmulR (W2R (Real.sqrt 3) m)
                    (cmulR (cpowR (lam1 * Real.cos (z.1 / 3), lam1 * Real.sin (z.1 / 3)) (3 - m))
                           (cconjR (cpowR (lam2 * Real.cos (z.2 / 3), lam2 * Real.sin (z.2 / 3)) m)))).2)
                 (2 * Real.cos ((k.val / 2 : ℕ) * Real.pi / 3), 2 * Real.sin ((k.val / 2 : ℕ) * Real.pi / 3)) =
           (2 * (lam1 ^ (3 - m) * lam2 ^ m) * 2 * Real.cos (Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3 + (k.val / 2 : ℕ) * Real.pi / 3),
            2 * (lam1 ^ (3 - m) * lam2 ^ m) * 2 * Real.sin (Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3 + (k.val / 2 : ℕ) * Real.pi / 3))
    rw [W2R_cos_sin m hm, cpowR_cos_sin, cpowR_cos_sin]
    have hconj : cconjR (lam2 ^ m * Real.cos ((m : ℝ) * (z.2 / 3)),
                         lam2 ^ m * Real.sin ((m : ℝ) * (z.2 / 3))) =
        (lam2 ^ m * Real.cos (-((m : ℝ) * (z.2 / 3))),
         lam2 ^ m * Real.sin (-((m : ℝ) * (z.2 / 3)))) := by
      apply Prod.ext <;> simp [cconjR, Real.cos_neg, Real.sin_neg]
    rw [hconj, cmulR_cos_sin, cmulR_cos_sin]
    have hneg : (-(2 * (lam1 ^ (3 - m) * lam2 ^ m) *
          Real.cos ((m : ℝ) * Real.pi / 3 + (((3 - m : ℕ) : ℝ) * (z.1 / 3) + -((m : ℝ) * (z.2 / 3))))),
        -(2 * (lam1 ^ (3 - m) * lam2 ^ m) *
          Real.sin ((m : ℝ) * Real.pi / 3 + (((3 - m : ℕ) : ℝ) * (z.1 / 3) + -((m : ℝ) * (z.2 / 3)))))) =
        (2 * (lam1 ^ (3 - m) * lam2 ^ m) *
          Real.cos (Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3),
         2 * (lam1 ^ (3 - m) * lam2 ^ m) *
          Real.sin (Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3)) := by
      have hcast : ((3 - m : ℕ) : ℝ) = 3 - (m : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have hang : Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3 =
          ((m : ℝ) * Real.pi / 3 + (((3 - m : ℕ) : ℝ) * (z.1 / 3) + -((m : ℝ) * (z.2 / 3)))) + Real.pi := by
        rw [hcast]; ring
      rw [hang, Real.cos_add_pi, Real.sin_add_pi]
      apply Prod.ext <;> ring
    rw [hneg, cmulR_cos_sin]

lemma meetPoly_real {z : Point} (hz : z ∈ shapes) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (i : Fin 108) :
    let r := meetPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) i
    (r.2.2 ≠ 0 → rawMeet z i = some (r.1 / r.2.2, r.2.1 / r.2.2)) := by
  intro r hr
  unfold rawMeet
  set p := pairOf i
  obtain ⟨ha_pos, ha1, ha2⟩ := vertPoly_real hz hlam1 hlam2 p.1.1
  obtain ⟨hb_pos, hb1, hb2⟩ := vertPoly_real hz hlam1 hlam2 p.2.1
  obtain ⟨cu, hcu_pos, hdu⟩ := dirPoly_real z hlam1 hlam2 p.1.1 p.1.2
  obtain ⟨cv, hcv_pos, hdv⟩ := dirPoly_real z hlam1 hlam2 p.2.1 p.2.2
  have hdt : (dirPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) p.1.1 p.1.2).1 *
             (dirPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) p.2.1 p.2.2).2 -
             (dirPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) p.1.1 p.1.2).2 *
             (dirPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                      (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) (Real.sqrt 3) p.2.1 p.2.2).1 =
      cu * cv * det (direction z p.1.1 p.1.2) (direction z p.2.1 p.2.2) := by
    rw [hdu, hdv]; unfold det; ring
  have hdet_ne : det (direction z p.1.1 p.1.2) (direction z p.2.1 p.2.2) ≠ 0 := by
    intro h0
    apply hr
    dsimp only [r, meetPoly]
    rw [hdt, h0]; ring
  unfold meet
  rw [if_neg hdet_ne]
  dsimp only
  congr 1
  dsimp only [r, meetPoly]
  have ha_ne : (vertPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                         (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) p.1.1).2.2 ≠ 0 := ne_of_gt ha_pos
  have hb_ne : (vertPoly (lam1 * Real.cos (z.1 / 3)) (lam1 * Real.sin (z.1 / 3))
                         (lam2 * Real.cos (z.2 / 3)) (lam2 * Real.sin (z.2 / 3)) p.2.1).2.2 ≠ 0 := ne_of_gt hb_pos
  have hcu_ne : cu ≠ 0 := ne_of_gt hcu_pos
  have hcv_ne : cv ≠ 0 := ne_of_gt hcv_pos
  have hp_eq : pairOf i = p := rfl
  simp only [hp_eq]
  unfold det at hdet_ne
  apply Prod.ext <;> dsimp only <;>
    (rw [ha1, ha2, hb1, hb2, hdu, hdv]; unfold det; simp only [Prod.fst_sub, Prod.snd_sub];
     rw [← sub_eq_zero, ← mul_eq_zero_iff_left hdet_ne];
     field_simp [ha_ne, hb_ne, hcu_ne, hcv_ne, hdet_ne]; ring)

/-! ### Dense open non-vanishing for 2-variable polynomials -/

lemma mvPoly_continuous (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : ℝ × ℝ => MvPolynomial.eval ![x.1, x.2] p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact hp.mul continuous_fst
    · exact hp.mul continuous_snd

lemma mvPoly_dense_ne_zero (p : MvPolynomial (Fin 2) ℝ) (x₀ : ℝ × ℝ)
    (h0 : MvPolynomial.eval ![x₀.1, x₀.2] p ≠ 0) :
    Dense {x : ℝ × ℝ | MvPolynomial.eval ![x.1, x.2] p ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  set q : Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then Polynomial.C x.1 + Polynomial.C (x₀.1 - x.1) * Polynomial.X
      else Polynomial.C x.2 + Polynomial.C (x₀.2 - x.2) * Polynomial.X) p
  have hq_eval_all : ∀ (r : MvPolynomial (Fin 2) ℝ) (s : ℝ),
      Polynomial.eval s (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then Polynomial.C x.1 + Polynomial.C (x₀.1 - x.1) * Polynomial.X
        else Polynomial.C x.2 + Polynomial.C (x₀.2 - x.2) * Polynomial.X) r) =
      MvPolynomial.eval ![x.1 + (x₀.1 - x.1) * s, x.2 + (x₀.2 - x.2) * s] r := by
    intro r s
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p1 p2 h1 h2 => simp only [map_add, Polynomial.eval_add, h1, h2]
    | mul_X p1 i h1 =>
      simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, h1]
      fin_cases i <;> simp
  have hq_eval : ∀ s : ℝ, Polynomial.eval s q =
      MvPolynomial.eval ![x.1 + (x₀.1 - x.1) * s, x.2 + (x₀.2 - x.2) * s] p := hq_eval_all p
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h1 := hq_eval 1
    rw [hq0, Polynomial.eval_zero] at h1
    simp only [mul_one, add_sub_cancel] at h1
    exact h0 h1.symm
  set δ : ℝ := ε / (|x₀.1 - x.1| + |x₀.2 - x.2| + 1)
  have hδ : 0 < δ := by positivity
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hfin : {s : ℝ | Polynomial.eval s q = 0}.Finite := Polynomial.finite_setOfPred_isRoot hq_ne
  obtain ⟨s, hs_mem, hs_ne⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨(x.1 + (x₀.1 - x.1) * s, x.2 + (x₀.2 - x.2) * s), ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hs0 : 0 < s := hs_mem.1
    have hsδ : s < δ := hs_mem.2
    have hden_pos : 0 < |x₀.1 - x.1| + |x₀.2 - x.2| + 1 := by positivity
    constructor
    · dsimp only; rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hs0]
      calc |x₀.1 - x.1| * s ≤ |x₀.1 - x.1| * δ := mul_le_mul_of_nonneg_left (le_of_lt hsδ) (abs_nonneg _)
        _ < (|x₀.1 - x.1| + |x₀.2 - x.2| + 1) * δ := by
          apply mul_lt_mul_of_pos_right _ hδ; linarith [abs_nonneg (x₀.2 - x.2)]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hden_pos)
    · dsimp only; rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hs0]
      calc |x₀.2 - x.2| * s ≤ |x₀.2 - x.2| * δ := mul_le_mul_of_nonneg_left (le_of_lt hsδ) (abs_nonneg _)
        _ < (|x₀.1 - x.1| + |x₀.2 - x.2| + 1) * δ := by
          apply mul_lt_mul_of_pos_right _ hδ; linarith [abs_nonneg (x₀.1 - x.1)]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hden_pos)
  · simp only [Set.mem_ofPred_eq] at hs_ne ⊢
    rw [← hq_eval s]
    exact hs_ne

lemma isOpen_mvPoly_ne_zero (p : MvPolynomial (Fin 2) ℝ) :
    IsOpen {x : ℝ × ℝ | MvPolynomial.eval ![x.1, x.2] p ≠ 0} :=
  isOpen_ne_fun (mvPoly_continuous p) continuous_const

lemma dense_open_biInter {α : Type*} (s : Finset α) (U : α → Set (ℝ × ℝ))
    (hopen : ∀ a ∈ s, IsOpen (U a)) (hdense : ∀ a ∈ s, Dense (U a)) :
    IsOpen (⋂ a ∈ s, U a) ∧ Dense (⋂ a ∈ s, U a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dense_univ]
  | @insert a s ha ih =>
    have h1 := ih (fun b hb => hopen b (Finset.mem_insert_of_mem hb))
                  (fun b hb => hdense b (Finset.mem_insert_of_mem hb))
    rw [Finset.set_biInter_insert]
    exact ⟨(hopen a (Finset.mem_insert_self a s)).inter h1.1,
      (hdense a (Finset.mem_insert_self a s)).inter_of_isOpen_left h1.2 (hopen a (Finset.mem_insert_self a s))⟩

/-! ### Ring `Z3 ≃ ℤ[√3]`, mod-`1000151` homomorphism, and BST exclusion -/

structure Z3 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

lemma Z3.ext {x y : Z3} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def Z3.zero : Z3 := ⟨0, 0⟩
def Z3.one : Z3 := ⟨1, 0⟩
def Z3.add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def Z3.neg (x : Z3) : Z3 := ⟨-x.a, -x.b⟩
def Z3.sub (x y : Z3) : Z3 := ⟨x.a - y.a, x.b - y.b⟩
def Z3.mul (x y : Z3) : Z3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero Z3 := ⟨Z3.zero⟩
instance : One Z3 := ⟨Z3.one⟩
instance : Add Z3 := ⟨Z3.add⟩
instance : Neg Z3 := ⟨Z3.neg⟩
instance : Sub Z3 := ⟨Z3.sub⟩
instance : Mul Z3 := ⟨Z3.mul⟩

@[simp] lemma Z3.zero_a : (0 : Z3).a = 0 := rfl
@[simp] lemma Z3.zero_b : (0 : Z3).b = 0 := rfl
@[simp] lemma Z3.one_a : (1 : Z3).a = 1 := rfl
@[simp] lemma Z3.one_b : (1 : Z3).b = 0 := rfl
@[simp] lemma Z3.add_a (x y : Z3) : (x + y).a = x.a + y.a := rfl
@[simp] lemma Z3.add_b (x y : Z3) : (x + y).b = x.b + y.b := rfl
@[simp] lemma Z3.neg_a (x : Z3) : (-x).a = -x.a := rfl
@[simp] lemma Z3.neg_b (x : Z3) : (-x).b = -x.b := rfl
@[simp] lemma Z3.sub_a (x y : Z3) : (x - y).a = x.a - y.a := rfl
@[simp] lemma Z3.sub_b (x y : Z3) : (x - y).b = x.b - y.b := rfl
@[simp] lemma Z3.mul_a (x y : Z3) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
@[simp] lemma Z3.mul_b (x y : Z3) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing Z3 where
  add_assoc x y z := by apply Z3.ext <;> simp <;> ring
  zero_add x := by apply Z3.ext <;> simp
  add_zero x := by apply Z3.ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by apply Z3.ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel x := by apply Z3.ext <;> simp
  sub_eq_add_neg x y := by apply Z3.ext <;> simp <;> ring
  mul_assoc x y z := by apply Z3.ext <;> simp <;> ring
  one_mul x := by apply Z3.ext <;> simp
  mul_one x := by apply Z3.ext <;> simp
  left_distrib x y z := by apply Z3.ext <;> simp <;> ring
  right_distrib x y z := by apply Z3.ext <;> simp <;> ring
  zero_mul x := by apply Z3.ext <;> simp
  mul_zero x := by apply Z3.ext <;> simp
  mul_comm x y := by apply Z3.ext <;> simp <;> ring

noncomputable def Z3.toReal : Z3 →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3
  map_one' := by simp
  map_mul' x y := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Z3.mul_a, Z3.mul_b]; push_cast
    linear_combination (x.b : ℝ) * (y.b : ℝ) * hs.symm
  map_zero' := by simp
  map_add' x y := by simp only [Z3.add_a, Z3.add_b]; push_cast; ring

lemma Z3.toReal_injective : Function.Injective Z3.toReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsq : (x.a : ℝ) ^ 2 = 3 * (x.b : ℝ) ^ 2 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (x.a : ℝ) = -(x.b : ℝ) * Real.sqrt 3 := by change (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3 = 0 at hx; linarith
    rw [h1]; linear_combination (x.b : ℝ) ^ 2 * hs
  have hint : x.a ^ 2 = 3 * x.b ^ 2 := by exact_mod_cast hsq
  have h0 : x.a = 0 ∧ x.b = 0 := by
    have hnat : x.a.natAbs ^ 2 = 3 * x.b.natAbs ^ 2 := by
      have : ((x.a.natAbs ^ 2 : ℕ) : ℤ) = ((3 * x.b.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; simp [sq_abs, hint]
      exact_mod_cast this
    suffices ∀ n m : ℕ, n ^ 2 = 3 * m ^ 2 → n = 0 ∧ m = 0 by
      obtain ⟨h1, h2⟩ := this x.a.natAbs x.b.natAbs hnat
      exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m hnm
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨rfl, by nlinarith⟩
      · have hd3 : 3 ∣ n := by
          have : 3 ∣ n * n := ⟨m ^ 2, by linarith⟩
          exact (Nat.Prime.dvd_mul Nat.prime_three).mp this |>.elim id id
        rcases hd3 with ⟨n', rfl⟩
        have hm3 : 3 ∣ m := by
          have h9 : 9 * n' ^ 2 = 3 * m ^ 2 := by rw [← hnm]; ring
          have hm2 : m * m = m ^ 2 := by ring
          have : 3 ∣ m * m := ⟨n' ^ 2, by omega⟩
          exact (Nat.Prime.dvd_mul Nat.prime_three).mp this |>.elim id id
        rcases hm3 with ⟨m', rfl⟩
        have hlt : n' < 3 * n' := by omega
        have hrec_eq : n' ^ 2 = 3 * m' ^ 2 := by
          have h9 : 9 * n' ^ 2 = 27 * m' ^ 2 := by
            calc 9 * n' ^ 2 = (3 * n') ^ 2 := by ring
              _ = 3 * (3 * m') ^ 2 := hnm
              _ = 27 * m' ^ 2 := by ring
          omega
        obtain ⟨hn', hm'⟩ := ih n' hlt m' hrec_eq
        exact ⟨by omega, by omega⟩
  exact Z3.ext h0.1 h0.2

abbrev QGen : ℕ := 1000151
abbrev RGen : ZMod QGen := 766206

lemma RGen_sq : RGen * RGen = 3 := by decide

def Z3.toZMod : Z3 →+* ZMod QGen where
  toFun x := (x.a : ZMod QGen) + (x.b : ZMod QGen) * RGen
  map_one' := by simp
  map_mul' x y := by
    simp only [Z3.mul_a, Z3.mul_b]; push_cast
    linear_combination (x.b : ZMod QGen) * (y.b : ZMod QGen) * RGen_sq.symm
  map_zero' := by simp
  map_add' x y := by simp only [Z3.add_a, Z3.add_b]; push_cast; ring

lemma Z3.toReal_ne_zero_of_toZMod {x : Z3} (h : Z3.toZMod x ≠ 0) : Z3.toReal x ≠ 0 := by
  intro hr
  have hx0 : x = 0 := Z3.toReal_injective (by rw [hr, map_zero])
  exact h (by rw [hx0, map_zero])

/-! ### Invariant-free BST and NSet for kernel-verified O(N²) exclusion -/

inductive BST where
  | leaf : BST
  | node : Nat → Nat → Nat → BST → BST → BST

def BST.lookup : BST → Nat → Nat → Option Nat
  | .leaf, _, _ => none
  | .node kx ky v l r, x, y =>
    if x < kx then l.lookup x y
    else if kx < x then r.lookup x y
    else if y < ky then l.lookup x y
    else if ky < y then r.lookup x y
    else some v

inductive NSet where
  | leaf : NSet
  | node : Nat → NSet → NSet → NSet

def NSet.mem : NSet → Nat → Bool
  | .leaf, _ => false
  | .node k l r, x =>
    if x < k then l.mem x
    else if k < x then r.mem x
    else true

def NSet.all (p : Nat → Bool) : NSet → Bool
  | .leaf => true
  | .node k l r => p k && l.all p && r.all p

lemma NSet.mem_imp {s : NSet} {p : Nat → Bool} (h : s.all p = true) {x : Nat}
    (hx : s.mem x = true) : p x = true := by
  induction s with
  | leaf => simp [NSet.mem] at hx
  | node k l r ihl ihr =>
    simp only [NSet.all, Bool.and_eq_true] at h
    unfold NSet.mem at hx
    split_ifs at hx with h1 h2
    · exact ihl h.1.2 hx
    · exact ihr h.2 hx
    · have : x = k := by omega
      subst this; exact h.1.1

def NSet.toListAux : NSet → List Nat → List Nat
  | .leaf, acc => acc
  | .node k l r, acc => l.toListAux (k :: r.toListAux acc)

lemma NSet.mem_toListAux_of_acc (s : NSet) :
    ∀ (acc : List Nat) (y : Nat), y ∈ acc → y ∈ s.toListAux acc := by
  induction s with
  | leaf => intro acc y hy; exact hy
  | node k l r ihl ihr =>
    intro acc y hy
    exact ihl _ _ (List.mem_cons_of_mem _ (ihr _ _ hy))

lemma NSet.mem_toListAux {s : NSet} {acc : List Nat} {x : Nat}
    (hx : s.mem x = true) : x ∈ s.toListAux acc := by
  induction s generalizing acc with
  | leaf => simp [NSet.mem] at hx
  | node k l r ihl ihr =>
    unfold NSet.mem at hx
    unfold NSet.toListAux
    split_ifs at hx with h1 h2
    · exact ihl hx
    · exact NSet.mem_toListAux_of_acc l _ _ (List.mem_cons_of_mem _ (ihr hx))
    · have : x = k := by omega
      subst this; exact NSet.mem_toListAux_of_acc l _ _ (List.mem_cons_self ..)

def checkHit (bst : BST) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (x, y) :: rest, i => (bst.lookup x y == some i) && checkHit bst rest (i + 1)

lemma checkHit_spec (bst : BST) (l : List (Nat × Nat)) (start : Nat)
    (h : checkHit bst l start = true) :
    ∀ k (hk : k < l.length), bst.lookup (l[k]).1 (l[k]).2 = some (start + k) := by
  induction l generalizing start with
  | nil => intro k hk; simp at hk
  | cons p rest ih =>
    simp only [checkHit, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using ih (start + 1) h.2 k' hk'

def checkPairMod (Q INV2 HS3 : Nat) (bst : BST) (eqSet : NSet)
    (i xi yi : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (xj, yj) :: rest, j =>
    let mx := ((xi + xj) * INV2) % Q
    let my := ((yi + yj) * INV2) % Q
    let dx := (xj + Q - xi) % Q
    let dy := (yj + Q - yi) % Q
    let cx1 := (mx + Q - (dy * HS3) % Q) % Q
    let cy1 := (my + (dx * HS3) % Q) % Q
    let ok1 := match bst.lookup cx1 cy1 with
      | none => true
      | some k => eqSet.mem (sort3 i j k)
    let cx2 := (mx + (dy * HS3) % Q) % Q
    let cy2 := (my + Q - (dx * HS3) % Q) % Q
    let ok2 := match bst.lookup cx2 cy2 with
      | none => true
      | some k => eqSet.mem (sort3 i j k)
    ok1 && ok2 && checkPairMod Q INV2 HS3 bst eqSet i xi yi rest (j + 1)

def checkAllMod (Q INV2 HS3 : Nat) (bst : BST) (eqSet : NSet) :
    List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (xi, yi) :: rest, i =>
    checkPairMod Q INV2 HS3 bst eqSet i xi yi rest (i + 1) &&
      checkAllMod Q INV2 HS3 bst eqSet rest (i + 1)

lemma checkPairMod_spec (Q INV2 HS3 : Nat) (bst : BST) (eqSet : NSet)
    (i xi yi : Nat) (l : List (Nat × Nat)) (start : Nat)
    (h : checkPairMod Q INV2 HS3 bst eqSet i xi yi l start = true) :
    ∀ t (ht : t < l.length),
      let xj := (l[t]).1; let yj := (l[t]).2
      let mx := ((xi + xj) * INV2) % Q; let my := ((yi + yj) * INV2) % Q
      let dx := (xj + Q - xi) % Q; let dy := (yj + Q - yi) % Q
      (∀ k, bst.lookup ((mx + Q - (dy * HS3) % Q) % Q) ((my + (dx * HS3) % Q) % Q) = some k →
        eqSet.mem (sort3 i (start + t) k) = true) ∧
      (∀ k, bst.lookup ((mx + (dy * HS3) % Q) % Q) ((my + Q - (dx * HS3) % Q) % Q) = some k →
        eqSet.mem (sort3 i (start + t) k) = true) := by
  induction l generalizing start with
  | nil => intro t ht; simp at ht
  | cons p rest ih =>
    simp only [checkPairMod, Bool.and_eq_true] at h
    intro t ht
    cases t with
    | zero =>
      dsimp only [List.getElem_cons_zero, Nat.add_zero]
      constructor
      · intro k hk; have h1 := h.1.1; rw [hk] at h1; exact h1
      · intro k hk; have h2 := h.1.2; rw [hk] at h2; exact h2
    | succ t' =>
      have ht' : t' < rest.length := by simpa using ht
      have hrec := ih (start + 1) h.2 t' ht'
      simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hrec

lemma checkAllMod_spec (Q INV2 HS3 : Nat) (bst : BST) (eqSet : NSet)
    (l : List (Nat × Nat)) (start : Nat)
    (h : checkAllMod Q INV2 HS3 bst eqSet l start = true) :
    ∀ a b (ha : a < l.length) (hb : b < l.length), a < b →
      let xi := (l[a]).1; let yi := (l[a]).2
      let xj := (l[b]).1; let yj := (l[b]).2
      let mx := ((xi + xj) * INV2) % Q; let my := ((yi + yj) * INV2) % Q
      let dx := (xj + Q - xi) % Q; let dy := (yj + Q - yi) % Q
      (∀ k, bst.lookup ((mx + Q - (dy * HS3) % Q) % Q) ((my + (dx * HS3) % Q) % Q) = some k →
        eqSet.mem (sort3 (start + a) (start + b) k) = true) ∧
      (∀ k, bst.lookup ((mx + (dy * HS3) % Q) % Q) ((my + Q - (dx * HS3) % Q) % Q) = some k →
        eqSet.mem (sort3 (start + a) (start + b) k) = true) := by
  induction l generalizing start with
  | nil => intro a _ ha; simp at ha
  | cons p rest ih =>
    simp only [checkAllMod, Bool.and_eq_true] at h
    intro a b ha hb hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < rest.length := by simpa using hb
        have hp := checkPairMod_spec Q INV2 HS3 bst eqSet start p.1 p.2 rest (start + 1) h.1 b' hb'
        simpa [Nat.add_assoc, Nat.add_comm 1 b'] using hp
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have ha' : a' < rest.length := by simpa using ha
        have hb' : b' < rest.length := by simpa using hb
        have hrec := ih (start + 1) h.2 a' b' ha' hb' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 a', Nat.add_comm 1 b'] using hrec

def genPtsMod : List (Nat × Nat) := [
  (122826, 865628), (212242, 46519), (631760, 3555), (206108, 176601), (357940, 524285), (670709, 224358), (161490, 849518), (193012, 511356), (341202, 819230), (47559, 207562), (210049, 443571), (647968, 437885), (969292, 346242), (29141, 769055), (494900, 8644), (37350, 295706), (222071, 901925), (276115, 783158), (893251, 127888), (205598, 322167), (234609, 693209), (178145, 530303), (130040, 987913), (543076, 197837), (646397, 64052), (17854, 822460), (172996, 360019), (800378, 479377), (882502, 582087), (250485, 136953), (28835, 821445), (909593, 91320), (396928, 5213), (646662, 692564), (103978, 150337), (128920, 288398), (235916, 592559), (175433, 160241), (923722, 425975), (915158, 554761), (480874, 789880), (196939, 638448), (443770, 214248), (805019, 709271), (995663, 161037), (608575, 615223), (481891, 569256), (42663, 746930), (857399, 243832), (193614, 799590), (496153, 703594), (611913, 837905), (539537, 669398), (306812, 15811), (525974, 38887), (295210, 278170), (313388, 968074), (285286, 426527), (757174, 133726), (160272, 684315), (229527, 842867), (800093, 294272), (212694, 595805), (32050, 93767), (446686, 671430), (478257, 50521), (722765, 590242), (528238, 355280), (282459, 583910), (918336, 418604), (977751, 397057), (765956, 357631), (922884, 32195), (677716, 467732), (31396, 737032), (283983, 48366), (153613, 936146), (983219, 423785), (953286, 316208), (326866, 494042), (738277, 255671), (913327, 692688), (906662, 85871), (231652, 1732), (463880, 238679), (734275, 322640), (868640, 792763), (5114, 842455), (404191, 27283), (548263, 349814), (448411, 722150), (573208, 635405), (926121, 630069), (843878, 216071), (445471, 713735), (145634, 911810), (637250, 202620), (218647, 374049), (167461, 360092), (961489, 78812), (4239, 510825), (509882, 214199), (393591, 563543), (407873, 714081), (586048, 76263), (26586, 191280), (502618, 551374), (31509, 799479)
]

def genInvDen : List Nat := [
  580497, 258124, 826840, 689505, 484050, 885924, 413156, 691463, 165237, 80101, 145107, 896556, 516101, 114227, 580497, 258124, 826840, 689505, 855044, 103595, 413156, 691463, 165237, 80101, 173311, 310646, 516101, 114227, 580497, 258124, 834914, 920050, 855044, 103595, 413156, 691463, 6705, 121594, 908518, 270759, 310229, 635086, 361269, 58497, 503765, 317085, 140150, 236231, 689922, 365065, 6705, 121594, 908518, 270759, 860001, 763920, 361269, 58497, 503765, 317085, 91633, 729392, 689922, 365065, 6705, 121594, 496386, 683066, 860001, 763920, 361269, 58497, 766877, 62009, 131050, 463723, 903206, 17384, 711864, 555553, 823024, 112988, 182317, 320323, 96945, 982767, 766877, 62009, 131050, 463723, 817834, 679828, 711864, 555553, 823024, 112988, 869101, 536428, 96945, 982767, 766877, 62009, 177127, 887163, 817834, 679828, 711864, 555553
]

def genBST : BST := (.node 445471 713735 94 (.node 205598 322167 19 (.node 122826 865628 0 (.node 31396 737032 74 (.node 26586 191280 105 (.node 5114 842455 87 (.node 4239 510825 100 BST.leaf BST.leaf) (.node 17854 822460 25 BST.leaf BST.leaf)) (.node 29141 769055 13 (.node 28835 821445 30 BST.leaf BST.leaf) BST.leaf)) (.node 42663 746930 47 (.node 32050 93767 63 (.node 31509 799479 107 BST.leaf BST.leaf) (.node 37350 295706 15 BST.leaf BST.leaf)) (.node 103978 150337 34 (.node 47559 207562 9 BST.leaf BST.leaf) BST.leaf))) (.node 167461 360092 98 (.node 153613 936146 76 (.node 130040 987913 22 (.node 128920 288398 35 BST.leaf BST.leaf) (.node 145634 911810 95 BST.leaf BST.leaf)) (.node 161490 849518 6 (.node 160272 684315 59 BST.leaf BST.leaf) BST.leaf)) (.node 193012 511356 7 (.node 175433 160241 37 (.node 172996 360019 26 BST.leaf BST.leaf) (.node 178145 530303 21 BST.leaf BST.leaf)) (.node 196939 638448 41 (.node 193614 799590 49 BST.leaf BST.leaf) BST.leaf)))) (.node 283983 48366 75 (.node 229527 842867 60 (.node 212694 595805 62 (.node 210049 443571 10 (.node 206108 176601 3 BST.leaf BST.leaf) (.node 212242 46519 1 BST.leaf BST.leaf)) (.node 222071 901925 16 (.node 218647 374049 97 BST.leaf BST.leaf) BST.leaf)) (.node 250485 136953 29 (.node 234609 693209 20 (.node 231652 1732 83 BST.leaf BST.leaf) (.node 235916 592559 36 BST.leaf BST.leaf)) (.node 282459 583910 68 (.node 276115 783158 17 BST.leaf BST.leaf) BST.leaf))) (.node 357940 524285 4 (.node 313388 968074 56 (.node 295210 278170 55 (.node 285286 426527 57 BST.leaf BST.leaf) (.node 306812 15811 53 BST.leaf BST.leaf)) (.node 341202 819230 8 (.node 326866 494042 79 BST.leaf BST.leaf) BST.leaf)) (.node 404191 27283 88 (.node 396928 5213 32 (.node 393591 563543 102 BST.leaf BST.leaf) BST.leaf) (.node 443770 214248 42 (.node 407873 714081 103 BST.leaf BST.leaf) BST.leaf))))) (.node 722765 590242 66 (.node 543076 197837 23 (.node 494900 8644 14 (.node 478257 50521 65 (.node 448411 722150 90 (.node 446686 671430 64 BST.leaf BST.leaf) (.node 463880 238679 84 BST.leaf BST.leaf)) (.node 481891 569256 46 (.node 480874 789880 40 BST.leaf BST.leaf) BST.leaf)) (.node 525974 38887 54 (.node 502618 551374 106 (.node 496153 703594 50 BST.leaf BST.leaf) (.node 509882 214199 101 BST.leaf BST.leaf)) (.node 539537 669398 52 (.node 528238 355280 67 BST.leaf BST.leaf) BST.leaf))) (.node 637250 202620 96 (.node 608575 615223 45 (.node 573208 635405 91 (.node 548263 349814 89 BST.leaf BST.leaf) (.node 586048 76263 104 BST.leaf BST.leaf)) (.node 631760 3555 2 (.node 611913 837905 51 BST.leaf BST.leaf) BST.leaf)) (.node 647968 437885 11 (.node 646662 692564 33 (.node 646397 64052 24 BST.leaf BST.leaf) BST.leaf) (.node 677716 467732 73 (.node 670709 224358 5 BST.leaf BST.leaf) BST.leaf)))) (.node 909593 91320 31 (.node 805019 709271 43 (.node 765956 357631 71 (.node 738277 255671 80 (.node 734275 322640 85 BST.leaf BST.leaf) (.node 757174 133726 58 BST.leaf BST.leaf)) (.node 800378 479377 27 (.node 800093 294272 61 BST.leaf BST.leaf) BST.leaf)) (.node 882502 582087 28 (.node 857399 243832 48 (.node 843878 216071 93 BST.leaf BST.leaf) (.node 868640 792763 86 BST.leaf BST.leaf)) (.node 906662 85871 82 (.node 893251 127888 18 BST.leaf BST.leaf) BST.leaf))) (.node 953286 316208 78 (.node 922884 32195 72 (.node 915158 554761 39 (.node 913327 692688 81 BST.leaf BST.leaf) (.node 918336 418604 69 BST.leaf BST.leaf)) (.node 926121 630069 92 (.node 923722 425975 38 BST.leaf BST.leaf) BST.leaf)) (.node 977751 397057 70 (.node 969292 346242 12 (.node 961489 78812 99 BST.leaf BST.leaf) BST.leaf) (.node 995663 161037 44 (.node 983219 423785 77 BST.leaf BST.leaf) BST.leaf))))))

def genEqSet : NSet := (.node 433513 (.node 117411 (.node 38761 (.node 18333 (.node 5455 (.node 1820 NSet.leaf NSet.leaf) (.node 5715 NSet.leaf NSet.leaf)) (.node 38507 (.node 34840 NSet.leaf NSet.leaf) NSet.leaf)) (.node 71517 (.node 67098 (.node 51353 NSet.leaf NSet.leaf) (.node 71003 NSet.leaf NSet.leaf)) (.node 100898 (.node 83611 NSet.leaf NSet.leaf) NSet.leaf))) (.node 237927 (.node 182689 (.node 150431 (.node 133918 NSet.leaf NSet.leaf) (.node 166176 NSet.leaf NSet.leaf)) (.node 205649 (.node 205135 NSet.leaf NSet.leaf) NSet.leaf)) (.node 400467 (.node 270943 (.node 238187 NSet.leaf NSet.leaf) (.node 271197 NSet.leaf NSet.leaf)) (.node 432999 (.node 400721 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 777157 (.node 661566 (.node 612801 (.node 466015 (.node 465755 NSet.leaf NSet.leaf) (.node 596288 NSet.leaf NSet.leaf)) (.node 645821 (.node 629308 NSet.leaf NSet.leaf) NSet.leaf)) (.node 728386 (.node 695366 (.node 678079 NSet.leaf NSet.leaf) (.node 711879 NSet.leaf NSet.leaf)) (.node 760644 (.node 744899 NSet.leaf NSet.leaf) NSet.leaf))) (.node 1289834 (.node 1240289 (.node 1207269 (.node 1190756 NSet.leaf NSet.leaf) (.node 1223776 NSet.leaf NSet.leaf)) (.node 1272547 (.node 1256034 NSet.leaf NSet.leaf) NSet.leaf)) (.node 1339367 (.node 1322854 (.node 1306347 NSet.leaf NSet.leaf) NSet.leaf) (.node 1371625 (.node 1355112 NSet.leaf NSet.leaf) NSet.leaf)))))


abbrev INV2Gen : Nat := 500076
abbrev HS3Gen : Nat := 383103

def genMeetMod (i : Fin 108) : ZMod QGen × ZMod QGen × ZMod QGen :=
  meetPoly (15 : ZMod QGen) 8 12 5 RGen i

def genCheckTable : Bool :=
  (genPtsMod.length == 108) && (genInvDen.length == 108) &&
  (List.finRange 108).all fun i =>
    let r := genMeetMod i
    let inv := (genInvDen.getD i.val 0 : ZMod QGen)
    let p := genPtsMod.getD i.val (0, 0)
    (p.1 < QGen) && (p.2 < QGen) &&
    (r.2.2 * inv == 1) &&
    (r.1 * inv == (p.1 : ZMod QGen)) &&
    (r.2.1 * inv == (p.2 : ZMod QGen))

lemma gen_checkTable : genCheckTable = true := by decide
lemma gen_checkHit : checkHit genBST genPtsMod 0 = true := by decide
lemma gen_checkAll : checkAllMod QGen INV2Gen HS3Gen genBST genEqSet genPtsMod 0 = true := by decide
lemma gen_eqSet_sub : genEqSet.all (fun k => generic54Keys.contains k) = true := by decide
lemma gen_consts :
    ((2 * INV2Gen : Nat) : ZMod QGen) = 1 ∧
    ((2 * HS3Gen : Nat) : ZMod QGen) = RGen := by decide

lemma gen_table_len : genPtsMod.length = 108 := by
  have h := gen_checkTable
  unfold genCheckTable at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

lemma gen_table_entry (i : Fin 108) :
    let r := genMeetMod i
    let inv := (genInvDen.getD i.val 0 : ZMod QGen)
    let p := genPtsMod[i.val]'(by rw [gen_table_len]; exact i.isLt)
    p.1 < QGen ∧ p.2 < QGen ∧
    r.2.2 * inv = 1 ∧
    r.1 * inv = (p.1 : ZMod QGen) ∧
    r.2.1 * inv = (p.2 : ZMod QGen) := by
  have h := gen_checkTable
  unfold genCheckTable at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_true_eq] at h
  have hi := h.2 i
  have hget : genPtsMod.getD i.val (0, 0) = genPtsMod[i.val]'(by rw [gen_table_len]; exact i.isLt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [gen_table_len]; exact i.isLt)]; rfl
  rw [hget] at hi
  exact ⟨hi.1.1.1.1, hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩

/-! ### Generic witness `(1/4, 1/5)` and full theorem for `good` (`numEquilateral z = 54`) -/

noncomputable def phi (t : ℝ × ℝ) : Point := (6 * Real.arctan t.1, 6 * Real.arctan t.2)
noncomputable def psi (z : Point) : ℝ × ℝ := (Real.tan (z.1 / 6), Real.tan (z.2 / 6))

def U_t : Set (ℝ × ℝ) :=
  {t | 0 < t.1 ∧ 0 < t.2 ∧ 6 * Real.arctan t.1 + 6 * Real.arctan t.2 < Real.pi}

lemma isOpen_U_t : IsOpen U_t := by
  unfold U_t
  refine (isOpen_lt continuous_const continuous_fst).inter ?_
  refine (isOpen_lt continuous_const continuous_snd).inter ?_
  exact isOpen_lt ((continuous_const.mul (Real.continuous_arctan.comp continuous_fst)).add
    (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))) continuous_const

lemma isOpen_shapes : IsOpen shapes := by
  unfold shapes
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

lemma phi_mem_shapes {t : ℝ × ℝ} (ht : t ∈ U_t) : phi t ∈ shapes := by
  refine ⟨?_, ?_, ht.2.2⟩
  · dsimp [phi]; have : 0 < Real.arctan t.1 := Real.arctan_pos.mpr ht.1; linarith
  · dsimp [phi]; have : 0 < Real.arctan t.2 := Real.arctan_pos.mpr ht.2.1; linarith

lemma psi_mem_U_t {z : Point} (hz : z ∈ shapes) : psi z ∈ U_t := by
  have h1 : 0 < z.1 / 6 := by linarith [hz.1]
  have h1' : z.1 / 6 < Real.pi / 2 := by linarith [hz.2.1, hz.2.2, Real.pi_pos]
  have h2 : 0 < z.2 / 6 := by linarith [hz.2.1]
  have h2' : z.2 / 6 < Real.pi / 2 := by linarith [hz.1, hz.2.2, Real.pi_pos]
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h1 h1',
          Real.tan_pos_of_pos_of_lt_pi_div_two h2 h2', ?_⟩
  dsimp only [psi]
  rw [Real.arctan_tan (by linarith) h1', Real.arctan_tan (by linarith) h2']
  have : 6 * (z.1 / 6) + 6 * (z.2 / 6) = z.1 + z.2 := by ring
  rw [this]; exact hz.2.2

lemma phi_psi {z : Point} (hz : z ∈ shapes) : phi (psi z) = z := by
  have h1 : -(Real.pi / 2) < z.1 / 6 := by linarith [hz.1, Real.pi_pos]
  have h1' : z.1 / 6 < Real.pi / 2 := by linarith [hz.2.1, hz.2.2, Real.pi_pos]
  have h2 : -(Real.pi / 2) < z.2 / 6 := by linarith [hz.2.1, Real.pi_pos]
  have h2' : z.2 / 6 < Real.pi / 2 := by linarith [hz.1, hz.2.2, Real.pi_pos]
  apply Prod.ext <;> dsimp [phi, psi]
  · rw [Real.arctan_tan h1 h1']; ring
  · rw [Real.arctan_tan h2 h2']; ring

lemma continuousOn_psi : ContinuousOn psi shapes := by
  refine ContinuousOn.prodMk ?_ ?_
  · refine (Real.continuousOn_tan.comp (continuous_fst.div_const 6).continuousOn ?_)
    intro z hz
    simp only [Set.mem_ofPred_eq]
    have h1 : 0 < z.1 / 6 := by linarith [hz.1]
    have h2 : z.1 / 6 < Real.pi / 2 := by linarith [hz.2.1, hz.2.2, Real.pi_pos]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)
  · refine (Real.continuousOn_tan.comp (continuous_snd.div_const 6).continuousOn ?_)
    intro z hz
    simp only [Set.mem_ofPred_eq]
    have h1 : 0 < z.2 / 6 := by linarith [hz.2.1]
    have h2 : z.2 / 6 < Real.pi / 2 := by linarith [hz.1, hz.2.2, Real.pi_pos]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)

lemma cos_two_arctan (t : ℝ) : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  field_simp [ne_of_gt hpos]; ring

lemma sin_two_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [mul_assoc, div_mul_div_comm, mul_one, Real.mul_self_sqrt (le_of_lt hpos)]
  ring

noncomputable def PPoly (i : Fin 108) :
    MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
  meetPoly (1 - MvPolynomial.X 0 ^ 2) (2 * MvPolynomial.X 0)
           (1 - MvPolynomial.X 1 ^ 2) (2 * MvPolynomial.X 1) (MvPolynomial.C (Real.sqrt 3)) i

noncomputable def witT : ℝ × ℝ := (1 / 4, 1 / 5)

lemma tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  have hsin : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
    have : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
    rw [this, Real.sin_two_mul]
  have hcos : Real.cos (Real.pi / 6) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 := by
    have : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
    rw [this, Real.cos_two_mul]
  have hcp : 0 < Real.cos (Real.pi / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcne : Real.cos (Real.pi / 12) ≠ 0 := ne_of_gt hcp
  have h1 : Real.tan (Real.pi / 12) = Real.sin (Real.pi / 6) / (1 + Real.cos (Real.pi / 6)) := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    field_simp [hcne]; ring
  rw [h1, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) + Real.sqrt 3 / 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  linear_combination (1 / 2 : ℝ) * hs

lemma witT_mem_U_t : witT ∈ U_t := by
  refine ⟨by norm_num [witT], by norm_num [witT], ?_⟩
  have hs3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt1 : (1 / 4 : ℝ) < Real.tan (Real.pi / 12) := by rw [tan_pi_div_twelve]; linarith
  have hlt2 : (1 / 5 : ℝ) < Real.tan (Real.pi / 12) := by rw [tan_pi_div_twelve]; linarith
  have ha_eq : Real.arctan (Real.tan (Real.pi / 12)) = Real.pi / 12 :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h1 : Real.arctan (1 / 4 : ℝ) < Real.pi / 12 := ha_eq ▸ Real.arctan_strictMono hlt1
  have h2 : Real.arctan (1 / 5 : ℝ) < Real.pi / 12 := ha_eq ▸ Real.arctan_strictMono hlt2
  dsimp only [witT]; linarith

lemma eval_PPoly_eq_meetPoly (t : ℝ × ℝ) (i : Fin 108) :
    let r := PPoly i
    (MvPolynomial.eval ![t.1, t.2] r.1,
     MvPolynomial.eval ![t.1, t.2] r.2.1,
     MvPolynomial.eval ![t.1, t.2] r.2.2) =
      meetPoly (1 - t.1 ^ 2) (2 * t.1) (1 - t.2 ^ 2) (2 * t.2) (Real.sqrt 3) i := by
  have h := map_meetPoly (MvPolynomial.eval ![t.1, t.2])
    (1 - MvPolynomial.X 0 ^ 2) (2 * MvPolynomial.X 0)
    (1 - MvPolynomial.X 1 ^ 2) (2 * MvPolynomial.X 1) (MvPolynomial.C (Real.sqrt 3)) i
  dsimp only at h
  simpa [PPoly, map_sub, map_mul, map_pow, map_ofNat] using h

lemma eval_PPoly_rawMeet {t : ℝ × ℝ} (ht : t ∈ U_t) (i : Fin 108) :
    let r := PPoly i
    MvPolynomial.eval ![t.1, t.2] r.2.2 ≠ 0 →
      rawMeet (phi t) i =
        some (MvPolynomial.eval ![t.1, t.2] r.1 / MvPolynomial.eval ![t.1, t.2] r.2.2,
              MvPolynomial.eval ![t.1, t.2] r.2.1 / MvPolynomial.eval ![t.1, t.2] r.2.2) := by
  intro r hr
  have hev := eval_PPoly_eq_meetPoly t i
  have h1 : (1 + t.1 ^ 2) * Real.cos ((phi t).1 / 3) = 1 - t.1 ^ 2 := by
    have : (phi t).1 / 3 = 2 * Real.arctan t.1 := by dsimp [phi]; ring
    rw [this, cos_two_arctan]; field_simp [show (1 + t.1 ^ 2 : ℝ) ≠ 0 by positivity]
  have h2 : (1 + t.1 ^ 2) * Real.sin ((phi t).1 / 3) = 2 * t.1 := by
    have : (phi t).1 / 3 = 2 * Real.arctan t.1 := by dsimp [phi]; ring
    rw [this, sin_two_arctan]; field_simp [show (1 + t.1 ^ 2 : ℝ) ≠ 0 by positivity]
  have h3 : (1 + t.2 ^ 2) * Real.cos ((phi t).2 / 3) = 1 - t.2 ^ 2 := by
    have : (phi t).2 / 3 = 2 * Real.arctan t.2 := by dsimp [phi]; ring
    rw [this, cos_two_arctan]; field_simp [show (1 + t.2 ^ 2 : ℝ) ≠ 0 by positivity]
  have h4 : (1 + t.2 ^ 2) * Real.sin ((phi t).2 / 3) = 2 * t.2 := by
    have : (phi t).2 / 3 = 2 * Real.arctan t.2 := by dsimp [phi]; ring
    rw [this, sin_two_arctan]; field_simp [show (1 + t.2 ^ 2 : ℝ) ≠ 0 by positivity]
  have hm := meetPoly_real (phi_mem_shapes ht) (by positivity : (0 : ℝ) < 1 + t.1 ^ 2)
    (by positivity : (0 : ℝ) < 1 + t.2 ^ 2) i
  rw [h1, h2, h3, h4] at hm
  have hev1 := congrArg Prod.fst hev
  have hev2 := congrArg (fun x => x.2.1) hev
  have hev3 := congrArg (fun x => x.2.2) hev
  dsimp only at hev1 hev2 hev3
  rw [hev1, hev2, hev3]
  exact hm (hev3 ▸ hr)

def witZ3 (i : Fin 108) : Z3 × Z3 × Z3 :=
  meetPoly (15 : Z3) 8 12 5 ⟨0, 1⟩ i

lemma witZ3_toZMod (i : Fin 108) :
    (Z3.toZMod (witZ3 i).1, Z3.toZMod (witZ3 i).2.1, Z3.toZMod (witZ3 i).2.2) = genMeetMod i := by
  have h := map_meetPoly Z3.toZMod (15 : Z3) 8 12 5 ⟨0, 1⟩ i
  have hr : Z3.toZMod ⟨0, 1⟩ = RGen := by change (0 : ZMod QGen) + (1 : ZMod QGen) * RGen = RGen; ring
  dsimp only at h
  rw [map_ofNat, map_ofNat, map_ofNat, map_ofNat, hr] at h
  exact h

lemma witZ3_rawMeet (i : Fin 108) :
    Z3.toReal (witZ3 i).2.2 ≠ 0 ∧
    rawMeet (phi witT) i =
      some (Z3.toReal (witZ3 i).1 / Z3.toReal (witZ3 i).2.2,
            Z3.toReal (witZ3 i).2.1 / Z3.toReal (witZ3 i).2.2) := by
  have ⟨_, _, hinv, _, _⟩ := gen_table_entry i
  have hd_mod : (genMeetMod i).2.2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hinv; exact (by decide : (0 : ZMod QGen) ≠ 1) hinv
  have hd_z3 : Z3.toZMod (witZ3 i).2.2 ≠ 0 := by
    have h3 : Z3.toZMod (witZ3 i).2.2 = (genMeetMod i).2.2 := congrArg (fun x => x.2.2) (witZ3_toZMod i)
    rwa [h3]
  have hd_real : Z3.toReal (witZ3 i).2.2 ≠ 0 := Z3.toReal_ne_zero_of_toZMod hd_z3
  refine ⟨hd_real, ?_⟩
  have hmap := map_meetPoly Z3.toReal (15 : Z3) 8 12 5 ⟨0, 1⟩ i
  have hs3 : Z3.toReal ⟨0, 1⟩ = Real.sqrt 3 := by change ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 3 = Real.sqrt 3; norm_num
  have h1 : (17 : ℝ) * Real.cos ((phi witT).1 / 3) = 15 := by
    have : (phi witT).1 / 3 = 2 * Real.arctan (1 / 4) := by dsimp [phi, witT]; ring
    rw [this, cos_two_arctan]; norm_num
  have h2 : (17 : ℝ) * Real.sin ((phi witT).1 / 3) = 8 := by
    have : (phi witT).1 / 3 = 2 * Real.arctan (1 / 4) := by dsimp [phi, witT]; ring
    rw [this, sin_two_arctan]; norm_num
  have h3 : (13 : ℝ) * Real.cos ((phi witT).2 / 3) = 12 := by
    have : (phi witT).2 / 3 = 2 * Real.arctan (1 / 5) := by dsimp [phi, witT]; ring
    rw [this, cos_two_arctan]; norm_num
  have h4 : (13 : ℝ) * Real.sin ((phi witT).2 / 3) = 5 := by
    have : (phi witT).2 / 3 = 2 * Real.arctan (1 / 5) := by dsimp [phi, witT]; ring
    rw [this, sin_two_arctan]; norm_num
  have hm := meetPoly_real (phi_mem_shapes witT_mem_U_t) (by norm_num : (0 : ℝ) < 17)
    (by norm_num : (0 : ℝ) < 13) i
  rw [h1, h2, h3, h4] at hm
  dsimp only at hmap
  rw [map_ofNat, map_ofNat, map_ofNat, map_ofNat, hs3] at hmap
  have hmap1 := congrArg Prod.fst hmap
  have hmap2 := congrArg (fun x => x.2.1) hmap
  have hmap3 := congrArg (fun x => x.2.2) hmap
  dsimp only at hmap1 hmap2 hmap3
  dsimp only [witZ3] at hd_real ⊢
  rw [hmap1, hmap2, hmap3]
  exact hm (hmap3 ▸ hd_real)

lemma witP_ne_den (i : Fin 108) : MvPolynomial.eval ![witT.1, witT.2] (PPoly i).2.2 ≠ 0 := by
  have ⟨_, hr⟩ := witZ3_rawMeet i
  have hev := eval_PPoly_eq_meetPoly witT i
  have h1 : (1 + witT.1 ^ 2) * Real.cos ((phi witT).1 / 3) = 1 - witT.1 ^ 2 := by
    have : (phi witT).1 / 3 = 2 * Real.arctan witT.1 := by dsimp [phi]; ring
    rw [this, cos_two_arctan]; field_simp [show (1 + witT.1 ^ 2 : ℝ) ≠ 0 by positivity]
  have h2 : (1 + witT.1 ^ 2) * Real.sin ((phi witT).1 / 3) = 2 * witT.1 := by
    have : (phi witT).1 / 3 = 2 * Real.arctan witT.1 := by dsimp [phi]; ring
    rw [this, sin_two_arctan]; field_simp [show (1 + witT.1 ^ 2 : ℝ) ≠ 0 by positivity]
  have h3 : (1 + witT.2 ^ 2) * Real.cos ((phi witT).2 / 3) = 1 - witT.2 ^ 2 := by
    have : (phi witT).2 / 3 = 2 * Real.arctan witT.2 := by dsimp [phi]; ring
    rw [this, cos_two_arctan]; field_simp [show (1 + witT.2 ^ 2 : ℝ) ≠ 0 by positivity]
  have h4 : (1 + witT.2 ^ 2) * Real.sin ((phi witT).2 / 3) = 2 * witT.2 := by
    have : (phi witT).2 / 3 = 2 * Real.arctan witT.2 := by dsimp [phi]; ring
    rw [this, sin_two_arctan]; field_simp [show (1 + witT.2 ^ 2 : ℝ) ≠ 0 by positivity]
  intro h0
  have hd_eq : (meetPoly (1 - witT.1 ^ 2) (2 * witT.1) (1 - witT.2 ^ 2) (2 * witT.2) (Real.sqrt 3) i).2.2 = 0 := by
    rw [← congrArg (fun x => x.2.2) hev]; exact h0
  rw [← h1, ← h2, ← h3, ← h4] at hd_eq
  dsimp only [meetPoly] at hd_eq
  set p := pairOf i
  obtain ⟨ha_pos, _, _⟩ := vertPoly_real (phi_mem_shapes witT_mem_U_t)
    (by positivity : (0 : ℝ) < 1 + witT.1 ^ 2) (by positivity : (0 : ℝ) < 1 + witT.2 ^ 2) p.1.1
  obtain ⟨hb_pos, _, _⟩ := vertPoly_real (phi_mem_shapes witT_mem_U_t)
    (by positivity : (0 : ℝ) < 1 + witT.1 ^ 2) (by positivity : (0 : ℝ) < 1 + witT.2 ^ 2) p.2.1
  obtain ⟨cu, hcu_pos, hdu⟩ := dirPoly_real (phi witT)
    (by positivity : (0 : ℝ) < 1 + witT.1 ^ 2) (by positivity : (0 : ℝ) < 1 + witT.2 ^ 2) p.1.1 p.1.2
  obtain ⟨cv, hcv_pos, hdv⟩ := dirPoly_real (phi witT)
    (by positivity : (0 : ℝ) < 1 + witT.1 ^ 2) (by positivity : (0 : ℝ) < 1 + witT.2 ^ 2) p.2.1 p.2.2
  rw [hdu, hdv] at hd_eq
  have hdt0 : det (direction (phi witT) p.1.1 p.1.2) (direction (phi witT) p.2.1 p.2.2) = 0 := by
    have : (vertPoly ((1 + witT.1 ^ 2) * Real.cos ((phi witT).1 / 3)) ((1 + witT.1 ^ 2) * Real.sin ((phi witT).1 / 3))
                      ((1 + witT.2 ^ 2) * Real.cos ((phi witT).2 / 3)) ((1 + witT.2 ^ 2) * Real.sin ((phi witT).2 / 3)) p.1.1).2.2 *
           (vertPoly ((1 + witT.1 ^ 2) * Real.cos ((phi witT).1 / 3)) ((1 + witT.1 ^ 2) * Real.sin ((phi witT).1 / 3))
                      ((1 + witT.2 ^ 2) * Real.cos ((phi witT).2 / 3)) ((1 + witT.2 ^ 2) * Real.sin ((phi witT).2 / 3)) p.2.1).2.2 *
           (cu * cv) * det (direction (phi witT) p.1.1 p.1.2) (direction (phi witT) p.2.1 p.2.2) = 0 := by
      unfold det; linear_combination hd_eq
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  unfold rawMeet meet at hr
  rw [if_pos hdt0] at hr
  simp at hr

noncomputable def witPt (i : Fin 108) : Point :=
  (Z3.toReal (witZ3 i).1 / Z3.toReal (witZ3 i).2.2,
   Z3.toReal (witZ3 i).2.1 / Z3.toReal (witZ3 i).2.2)

lemma witPt_eq_PPoly (i : Fin 108) :
    witPt i =
      (MvPolynomial.eval ![witT.1, witT.2] (PPoly i).1 / MvPolynomial.eval ![witT.1, witT.2] (PPoly i).2.2,
       MvPolynomial.eval ![witT.1, witT.2] (PPoly i).2.1 / MvPolynomial.eval ![witT.1, witT.2] (PPoly i).2.2) := by
  have h1 := (witZ3_rawMeet i).2
  have h2 := eval_PPoly_rawMeet witT_mem_U_t i (witP_ne_den i)
  rw [h1] at h2
  exact Option.some.inj h2

lemma witPt_injective : Function.Injective witPt := by
  intro i j hij
  have hlen : genPtsMod.length = 108 := gen_table_len
  obtain ⟨hxi_lt, hyi_lt, hii, hxi_e, hyi_e⟩ := gen_table_entry i
  obtain ⟨hxj_lt, hyj_lt, hij_, hxj_e, hyj_e⟩ := gen_table_entry j
  have hdi : Z3.toReal (witZ3 i).2.2 ≠ 0 := (witZ3_rawMeet i).1
  have hdj : Z3.toReal (witZ3 j).2.2 ≠ 0 := (witZ3_rawMeet j).1
  have hx_real : Z3.toReal ((witZ3 i).1 * (witZ3 j).2.2 - (witZ3 j).1 * (witZ3 i).2.2) = 0 := by
    have hfst := congrArg Prod.fst hij
    dsimp [witPt] at hfst
    rw [map_sub, map_mul, map_mul]
    rw [div_eq_div_iff hdi hdj] at hfst
    linarith
  have hy_real : Z3.toReal ((witZ3 i).2.1 * (witZ3 j).2.2 - (witZ3 j).2.1 * (witZ3 i).2.2) = 0 := by
    have hsnd := congrArg Prod.snd hij
    dsimp [witPt] at hsnd
    rw [map_sub, map_mul, map_mul]
    rw [div_eq_div_iff hdi hdj] at hsnd
    linarith
  have hx_z3 : (witZ3 i).1 * (witZ3 j).2.2 - (witZ3 j).1 * (witZ3 i).2.2 = 0 :=
    Z3.toReal_injective (by rw [hx_real, map_zero])
  have hy_z3 : (witZ3 i).2.1 * (witZ3 j).2.2 - (witZ3 j).2.1 * (witZ3 i).2.2 = 0 :=
    Z3.toReal_injective (by rw [hy_real, map_zero])
  have hmi := witZ3_toZMod i; have hmj := witZ3_toZMod j
  have hmi1 := congrArg Prod.fst hmi; have hmi2 := congrArg (fun x => x.2.1) hmi; have hmi3 := congrArg (fun x => x.2.2) hmi
  have hmj1 := congrArg Prod.fst hmj; have hmj2 := congrArg (fun x => x.2.1) hmj; have hmj3 := congrArg (fun x => x.2.2) hmj
  dsimp only at hmi1 hmi2 hmi3 hmj1 hmj2 hmj3
  set ii := (genInvDen.getD i.val 0 : ZMod QGen)
  set ij := (genInvDen.getD j.val 0 : ZMod QGen)
  have hx_mod : ((genPtsMod[i.val]'(by omega)).1 : ZMod QGen) = ((genPtsMod[j.val]'(by omega)).1 : ZMod QGen) := by
    have h0 := congrArg Z3.toZMod hx_z3
    rw [map_sub, map_mul, map_mul, map_zero, hmi1, hmi3, hmj1, hmj3] at h0
    linear_combination -hxi_e + hxj_e + ii * ij * h0 -
      (genMeetMod i).1 * ii * hij_ + (genMeetMod j).1 * ij * hii
  have hy_mod : ((genPtsMod[i.val]'(by omega)).2 : ZMod QGen) = ((genPtsMod[j.val]'(by omega)).2 : ZMod QGen) := by
    have h0 := congrArg Z3.toZMod hy_z3
    rw [map_sub, map_mul, map_mul, map_zero, hmi2, hmi3, hmj2, hmj3] at h0
    linear_combination -hyi_e + hyj_e + ii * ij * h0 -
      (genMeetMod i).2.1 * ii * hij_ + (genMeetMod j).2.1 * ij * hii
  have hnat_x : (genPtsMod[i.val]'(by omega)).1 = (genPtsMod[j.val]'(by omega)).1 := by
    have := congrArg ZMod.val hx_mod
    rwa [ZMod.val_natCast_of_lt hxi_lt, ZMod.val_natCast_of_lt hxj_lt] at this
  have hnat_y : (genPtsMod[i.val]'(by omega)).2 = (genPtsMod[j.val]'(by omega)).2 := by
    have := congrArg ZMod.val hy_mod
    rwa [ZMod.val_natCast_of_lt hyi_lt, ZMod.val_natCast_of_lt hyj_lt] at this
  have hhit_i := checkHit_spec genBST genPtsMod 0 gen_checkHit i.val (by omega)
  have hhit_j := checkHit_spec genBST genPtsMod 0 gen_checkHit j.val (by omega)
  rw [hnat_x, hnat_y, hhit_j] at hhit_i
  simp only [Nat.zero_add, Option.some.injEq] at hhit_i
  exact Fin.ext hhit_i.symm

lemma witPt_not_equil_of_not_mem {i j k : Fin 108} (hij : i < j)
    (hnot : ({i, j, k} : Finset (Fin 108)) ∉ generic54) :
    witPt k ≠ thirdPlusR (witPt i) (witPt j) ∧ witPt k ≠ thirdMinusR (witPt i) (witPt j) := by
  have hlen : genPtsMod.length = 108 := gen_table_len
  obtain ⟨hxi_lt, hyi_lt, hii, hxi_e, hyi_e⟩ := gen_table_entry i
  obtain ⟨hxj_lt, hyj_lt, hij_, hxj_e, hyj_e⟩ := gen_table_entry j
  obtain ⟨hxk_lt, hyk_lt, hik, hxk_e, hyk_e⟩ := gen_table_entry k
  set xi := (genPtsMod[i.val]'(by omega)).1; set yi := (genPtsMod[i.val]'(by omega)).2
  set xj := (genPtsMod[j.val]'(by omega)).1; set yj := (genPtsMod[j.val]'(by omega)).2
  set xk := (genPtsMod[k.val]'(by omega)).1; set yk := (genPtsMod[k.val]'(by omega)).2
  have hdi : Z3.toReal (witZ3 i).2.2 ≠ 0 := (witZ3_rawMeet i).1
  have hdj : Z3.toReal (witZ3 j).2.2 ≠ 0 := (witZ3_rawMeet j).1
  have hdk : Z3.toReal (witZ3 k).2.2 ≠ 0 := (witZ3_rawMeet k).1
  have hmod_rel : ∀ (sgn : ℤ),
      witPt k = (((witPt i).1 + (witPt j).1 - (sgn : ℝ) * Real.sqrt 3 * ((witPt j).2 - (witPt i).2)) / 2,
                 ((witPt i).2 + (witPt j).2 + (sgn : ℝ) * Real.sqrt 3 * ((witPt j).1 - (witPt i).1)) / 2) →
      (2 : ZMod QGen) * (xk : ZMod QGen) = (xi : ZMod QGen) + (xj : ZMod QGen) - (sgn : ZMod QGen) * RGen * ((yj : ZMod QGen) - (yi : ZMod QGen)) ∧
      (2 : ZMod QGen) * (yk : ZMod QGen) = (yi : ZMod QGen) + (yj : ZMod QGen) + (sgn : ZMod QGen) * RGen * ((xj : ZMod QGen) - (xi : ZMod QGen)) := by
    intro sgn heq
    have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
    dsimp [witPt] at hfst hsnd
    set Ai := witZ3 i; set Aj := witZ3 j; set Ak := witZ3 k
    set S : Z3 := ⟨0, sgn⟩
    have hSR : Z3.toReal S = (sgn : ℝ) * Real.sqrt 3 := by change ((0 : ℤ) : ℝ) + (sgn : ℝ) * Real.sqrt 3 = _; simp
    have hSM : Z3.toZMod S = (sgn : ZMod QGen) * RGen := by change ((0 : ℤ) : ZMod QGen) + (sgn : ZMod QGen) * RGen = _; simp
    have hx0 : Z3.toReal (2 * Ak.1 * Ai.2.2 * Aj.2.2 -
        ((Ai.1 * Aj.2.2 + Aj.1 * Ai.2.2) - S * (Aj.2.1 * Ai.2.2 - Ai.2.1 * Aj.2.2)) * Ak.2.2) = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat, hSR]
      have := congrArg (· * (2 * Z3.toReal Ai.2.2 * Z3.toReal Aj.2.2 * Z3.toReal Ak.2.2)) hfst
      field_simp [hdi, hdj, hdk] at this
      linear_combination this
    have hy0 : Z3.toReal (2 * Ak.2.1 * Ai.2.2 * Aj.2.2 -
        ((Ai.2.1 * Aj.2.2 + Aj.2.1 * Ai.2.2) + S * (Aj.1 * Ai.2.2 - Ai.1 * Aj.2.2)) * Ak.2.2) = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat, hSR]
      have := congrArg (· * (2 * Z3.toReal Ai.2.2 * Z3.toReal Aj.2.2 * Z3.toReal Ak.2.2)) hsnd
      field_simp [hdi, hdj, hdk] at this
      linear_combination this
    have hxz : 2 * Ak.1 * Ai.2.2 * Aj.2.2 -
        ((Ai.1 * Aj.2.2 + Aj.1 * Ai.2.2) - S * (Aj.2.1 * Ai.2.2 - Ai.2.1 * Aj.2.2)) * Ak.2.2 = 0 :=
      Z3.toReal_injective (by rw [hx0, map_zero])
    have hyz : 2 * Ak.2.1 * Ai.2.2 * Aj.2.2 -
        ((Ai.2.1 * Aj.2.2 + Aj.2.1 * Ai.2.2) + S * (Aj.1 * Ai.2.2 - Ai.1 * Aj.2.2)) * Ak.2.2 = 0 :=
      Z3.toReal_injective (by rw [hy0, map_zero])
    have hmi := witZ3_toZMod i; have hmj := witZ3_toZMod j; have hmk := witZ3_toZMod k
    have hmi1 := congrArg Prod.fst hmi; have hmi2 := congrArg (fun x => x.2.1) hmi; have hmi3 := congrArg (fun x => x.2.2) hmi
    have hmj1 := congrArg Prod.fst hmj; have hmj2 := congrArg (fun x => x.2.1) hmj; have hmj3 := congrArg (fun x => x.2.2) hmj
    have hmk1 := congrArg Prod.fst hmk; have hmk2 := congrArg (fun x => x.2.1) hmk; have hmk3 := congrArg (fun x => x.2.2) hmk
    dsimp only at hmi1 hmi2 hmi3 hmj1 hmj2 hmj3 hmk1 hmk2 hmk3
    set ii := (genInvDen.getD i.val 0 : ZMod QGen)
    set ij := (genInvDen.getD j.val 0 : ZMod QGen)
    set ik := (genInvDen.getD k.val 0 : ZMod QGen)
    constructor
    · have hm := congrArg Z3.toZMod hxz
      dsimp only [Ai, Aj, Ak] at hm
      simp only [map_sub, map_add, map_mul, map_ofNat, map_zero, hSM,
        hmi1, hmi2, hmi3, hmj1, hmj2, hmj3, hmk1, hmk3] at hm
      have h1 : ii * ij * ik * (2 * (genMeetMod k).1 * (genMeetMod i).2.2 * (genMeetMod j).2.2 -
          (((genMeetMod i).1 * (genMeetMod j).2.2 + (genMeetMod j).1 * (genMeetMod i).2.2) -
            (sgn : ZMod QGen) * RGen * ((genMeetMod j).2.1 * (genMeetMod i).2.2 - (genMeetMod i).2.1 * (genMeetMod j).2.2)) *
          (genMeetMod k).2.2) = 0 := by rw [hm, mul_zero]
      have h2 : 2 * ((genMeetMod k).1 * ik) * ((genMeetMod i).2.2 * ii) * ((genMeetMod j).2.2 * ij) -
          (((genMeetMod i).1 * ii) * ((genMeetMod j).2.2 * ij) + ((genMeetMod j).1 * ij) * ((genMeetMod i).2.2 * ii) -
            (sgn : ZMod QGen) * RGen * (((genMeetMod j).2.1 * ij) * ((genMeetMod i).2.2 * ii) -
              ((genMeetMod i).2.1 * ii) * ((genMeetMod j).2.2 * ij))) * ((genMeetMod k).2.2 * ik) = 0 := by
        linear_combination h1
      rw [hii, hij_, hik, hxi_e, hyi_e, hxj_e, hyj_e, hxk_e] at h2
      change 2 * (xk : ZMod QGen) * 1 * 1 - (((xi : ZMod QGen) * 1 + (xj : ZMod QGen) * 1) - (sgn : ZMod QGen) * RGen * ((yj : ZMod QGen) * 1 - (yi : ZMod QGen) * 1)) * 1 = 0 at h2
      linear_combination h2
    · have hm := congrArg Z3.toZMod hyz
      dsimp only [Ai, Aj, Ak] at hm
      simp only [map_sub, map_add, map_mul, map_ofNat, map_zero, hSM,
        hmi1, hmi2, hmi3, hmj1, hmj2, hmj3, hmk2, hmk3] at hm
      have h1 : ii * ij * ik * (2 * (genMeetMod k).2.1 * (genMeetMod i).2.2 * (genMeetMod j).2.2 -
          (((genMeetMod i).2.1 * (genMeetMod j).2.2 + (genMeetMod j).2.1 * (genMeetMod i).2.2) +
            (sgn : ZMod QGen) * RGen * ((genMeetMod j).1 * (genMeetMod i).2.2 - (genMeetMod i).1 * (genMeetMod j).2.2)) *
          (genMeetMod k).2.2) = 0 := by rw [hm, mul_zero]
      have h2 : 2 * ((genMeetMod k).2.1 * ik) * ((genMeetMod i).2.2 * ii) * ((genMeetMod j).2.2 * ij) -
          (((genMeetMod i).2.1 * ii) * ((genMeetMod j).2.2 * ij) + ((genMeetMod j).2.1 * ij) * ((genMeetMod i).2.2 * ii) +
            (sgn : ZMod QGen) * RGen * (((genMeetMod j).1 * ij) * ((genMeetMod i).2.2 * ii) -
              ((genMeetMod i).1 * ii) * ((genMeetMod j).2.2 * ij))) * ((genMeetMod k).2.2 * ik) = 0 := by
        linear_combination h1
      rw [hii, hij_, hik, hxi_e, hyi_e, hxj_e, hyj_e, hyk_e] at h2
      change 2 * (yk : ZMod QGen) * 1 * 1 - (((yi : ZMod QGen) * 1 + (yj : ZMod QGen) * 1) + (sgn : ZMod QGen) * RGen * ((xj : ZMod QGen) * 1 - (xi : ZMod QGen) * 1)) * 1 = 0 at h2
      linear_combination h2
  have hall := checkAllMod_spec QGen INV2Gen HS3Gen genBST genEqSet genPtsMod 0 gen_checkAll
    i.val j.val (by omega) (by omega) hij
  have hhit_k := checkHit_spec genBST genPtsMod 0 gen_checkHit k.val (by omega)
  simp only [Nat.zero_add] at hall hhit_k
  have h2i : (2 : ZMod QGen) * (INV2Gen : ZMod QGen) = 1 := by simpa using gen_consts.1
  have h2s : (2 : ZMod QGen) * (HS3Gen : ZMod QGen) = RGen := by simpa using gen_consts.2
  have hnat_eq : ∀ (a b : Nat), a < QGen → b < QGen → ((a : ZMod QGen) = (b : ZMod QGen)) → a = b := by
    intro a b ha hb h; have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have hmod_lt : ∀ n : Nat, n % QGen < QGen := fun n => Nat.mod_lt n (by decide)
  have hcast_mod : ∀ n : Nat, ((n % QGen : Nat) : ZMod QGen) = (n : ZMod QGen) := by
    intro n; rw [ZMod.natCast_mod]
  have hcast_sub : ∀ a b : Nat, b < QGen → (((a + QGen - b) % QGen : Nat) : ZMod QGen) = (a : ZMod QGen) - (b : ZMod QGen) := by
    intro a b hb
    rw [hcast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  constructor
  · intro heq
    have ⟨hx, hy⟩ := hmod_rel 1 (by simpa [thirdPlusR] using heq)
    have hcx : (((((xi + xj) * INV2Gen) % QGen + QGen - (((yj + QGen - yi) % QGen * HS3Gen) % QGen)) % QGen : Nat) : ZMod QGen) = (xk : ZMod QGen) := by
      rw [hcast_sub _ _ (hmod_lt _), hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hyi_lt]
      linear_combination (INV2Gen : ZMod QGen) * hx.symm + (xk : ZMod QGen) * h2i -
        ((yj : ZMod QGen) - (yi : ZMod QGen)) * (INV2Gen : ZMod QGen) * h2s +
        ((yj : ZMod QGen) - (yi : ZMod QGen)) * (HS3Gen : ZMod QGen) * h2i
    have hcy : (((((yi + yj) * INV2Gen) % QGen + (((xj + QGen - xi) % QGen * HS3Gen) % QGen)) % QGen : Nat) : ZMod QGen) = (yk : ZMod QGen) := by
      rw [hcast_mod, Nat.cast_add, hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hxi_lt]
      linear_combination (INV2Gen : ZMod QGen) * hy.symm + (yk : ZMod QGen) * h2i +
        ((xj : ZMod QGen) - (xi : ZMod QGen)) * (INV2Gen : ZMod QGen) * h2s -
        ((xj : ZMod QGen) - (xi : ZMod QGen)) * (HS3Gen : ZMod QGen) * h2i
    have h1 := hnat_eq _ _ (hmod_lt _) hxk_lt hcx
    have h2 := hnat_eq _ _ (hmod_lt _) hyk_lt hcy
    have hmem_set := hall.1 k.val (by rwa [h1, h2])
    have hkey := NSet.mem_imp gen_eqSet_sub hmem_set
    exact hnot (mem_generic54_of_key hkey)
  · intro heq
    have ⟨hx, hy⟩ := hmod_rel (-1) (by simpa [thirdMinusR, sub_eq_add_neg] using heq)
    have hcx : (((((xi + xj) * INV2Gen) % QGen + (((yj + QGen - yi) % QGen * HS3Gen) % QGen)) % QGen : Nat) : ZMod QGen) = (xk : ZMod QGen) := by
      rw [hcast_mod, Nat.cast_add, hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hyi_lt]
      linear_combination (INV2Gen : ZMod QGen) * hx.symm + (xk : ZMod QGen) * h2i +
        ((yj : ZMod QGen) - (yi : ZMod QGen)) * (INV2Gen : ZMod QGen) * h2s -
        ((yj : ZMod QGen) - (yi : ZMod QGen)) * (HS3Gen : ZMod QGen) * h2i
    have hcy : (((((yi + yj) * INV2Gen) % QGen + QGen - (((xj + QGen - xi) % QGen * HS3Gen) % QGen)) % QGen : Nat) : ZMod QGen) = (yk : ZMod QGen) := by
      rw [hcast_sub _ _ (hmod_lt _), hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hxi_lt]
      linear_combination (INV2Gen : ZMod QGen) * hy.symm + (yk : ZMod QGen) * h2i -
        ((xj : ZMod QGen) - (xi : ZMod QGen)) * (INV2Gen : ZMod QGen) * h2s +
        ((xj : ZMod QGen) - (xi : ZMod QGen)) * (HS3Gen : ZMod QGen) * h2i
    have h1 := hnat_eq _ _ (hmod_lt _) hxk_lt hcx
    have h2 := hnat_eq _ _ (hmod_lt _) hyk_lt hcy
    have hmem_set := hall.2 k.val (by rwa [h1, h2])
    have hkey := NSet.mem_imp gen_eqSet_sub hmem_set
    exact hnot (mem_generic54_of_key hkey)

/-- Polynomial cleared-denominator differences for distinctness and non-equilateral exclusion. -/
noncomputable def diffXPoly
    (PP : Fin 108 → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)
    (i j : Fin 108) : MvPolynomial (Fin 2) ℝ :=
  (PP i).1 * (PP j).2.2 - (PP j).1 * (PP i).2.2

noncomputable def diffYPoly
    (PP : Fin 108 → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)
    (i j : Fin 108) : MvPolynomial (Fin 2) ℝ :=
  (PP i).2.1 * (PP j).2.2 - (PP j).2.1 * (PP i).2.2

noncomputable def thirdXPoly
    (PP : Fin 108 → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)
    (sgn : ℝ) (i j k : Fin 108) : MvPolynomial (Fin 2) ℝ :=
  2 * (PP k).1 * (PP i).2.2 * (PP j).2.2 -
    ((PP i).1 * (PP j).2.2 + (PP j).1 * (PP i).2.2 -
      MvPolynomial.C (sgn * Real.sqrt 3) * ((PP j).2.1 * (PP i).2.2 - (PP i).2.1 * (PP j).2.2)) *
    (PP k).2.2

noncomputable def thirdYPoly
    (PP : Fin 108 → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)
    (sgn : ℝ) (i j k : Fin 108) : MvPolynomial (Fin 2) ℝ :=
  2 * (PP k).2.1 * (PP i).2.2 * (PP j).2.2 -
    ((PP i).2.1 * (PP j).2.2 + (PP j).2.1 * (PP i).2.2 +
      MvPolynomial.C (sgn * Real.sqrt 3) * ((PP j).1 * (PP i).2.2 - (PP i).1 * (PP j).2.2)) *
    (PP k).2.2


lemma generic54_equil (z : Point) (hz : z ∈ shapes) (P : Fin 108 → Point)
    (hP : ∀ i, rawMeet z i = some (P i)) (hinj : Function.Injective P)
    (A : Finset (Fin 108)) (hA : A ∈ generic54) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A.image P, ∀ y ∈ A.image P, x ≠ y → sqDist x y = r := by
  unfold generic54 at hA
  rw [List.mem_toFinset, List.mem_map] at hA
  rcases hA with ⟨⟨a, b, c⟩, htmem, rfl⟩
  unfold generic54TriplesList at htmem
  rw [List.mem_append] at htmem
  rcases htmem with htv | hmo
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at htv
    rcases htv with ⟨e, m1, m2, d, htr⟩
    injection htr with ha hbc; injection hbc with hb hc; subst ha hb hc
    have heq := two_vertex_triple_equil z e m1 m2 d P hP hinj
    have hImg : ({idxOf e ⟨m1.val, by omega⟩ ⟨2 * d.val + m2.val, by omega⟩,
                  idxOf e ⟨2 + m1.val, by omega⟩ ⟨2 * ((d.val + 1) % 3) + m2.val, by omega⟩,
                  idxOf e ⟨4 + m1.val, by omega⟩ ⟨2 * ((d.val + 2) % 3) + m2.val, by omega⟩} : Finset (Fin 108)).image P =
        {P (idxOf e ⟨m1.val, by omega⟩ ⟨2 * d.val + m2.val, by omega⟩),
         P (idxOf e ⟨2 + m1.val, by omega⟩ ⟨2 * ((d.val + 1) % 3) + m2.val, by omega⟩),
         P (idxOf e ⟨4 + m1.val, by omega⟩ ⟨2 * ((d.val + 2) % 3) + m2.val, by omega⟩)} := by
      simp [Finset.image_insert]
    rw [hImg]
    exact (isEquil_card3_iff
      (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)
      (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)
      (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)).mpr heq
  · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hmo
    rcases hmo with ⟨o0, o1, o2, hopt⟩
    split_ifs at hopt with hcond
    · injection hopt with htr
      injection htr with ha hbc; injection hbc with hb hc; subst ha hb hc
      have heq := morley_triple_equil z hz o0 o1 o2 hcond P hP hinj
      have hImg : ({idxOf 0 ⟨2 * o0.val, by omega⟩ ⟨2 * o1.val, by omega⟩,
                    idxOf 1 ⟨2 * ((3 - o0.val) % 3) + 1, by omega⟩ ⟨2 * o2.val, by omega⟩,
                    idxOf 2 ⟨2 * ((3 - o1.val) % 3) + 1, by omega⟩ ⟨2 * ((3 - o2.val) % 3) + 1, by omega⟩} : Finset (Fin 108)).image P =
          {P (idxOf 0 ⟨2 * o0.val, by omega⟩ ⟨2 * o1.val, by omega⟩),
           P (idxOf 2 ⟨2 * ((3 - o1.val) % 3) + 1, by omega⟩ ⟨2 * ((3 - o2.val) % 3) + 1, by omega⟩),
           P (idxOf 1 ⟨2 * ((3 - o0.val) % 3) + 1, by omega⟩ ⟨2 * o2.val, by omega⟩)} := by
        ext x; simp [Finset.image_insert]; tauto
      rw [hImg]
      exact (isEquil_card3_iff
        (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)
        (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)
        (fun h => by have := congrArg Fin.val (hinj h); simp [idxOf] at this; omega)).mpr heq

lemma dense_open_iInter_fin (n : ℕ) (U : Fin n → Set (ℝ × ℝ))
    (hopen : ∀ i, IsOpen (U i)) (hdense : ∀ i, Dense (U i)) :
    IsOpen (⋂ i, U i) ∧ Dense (⋂ i, U i) := by
  have h := dense_open_biInter (Finset.univ : Finset (Fin n)) U (fun i _ => hopen i) (fun i _ => hdense i)
  simpa using h

lemma generic_clause_aux
    (PP : Fin 108 → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)
    (G54 : Finset (Finset (Fin 108)))
    (hwit_ne_den : ∀ i : Fin 108, MvPolynomial.eval ![witT.1, witT.2] (PP i).2.2 ≠ 0)
    (hwit_eq : ∀ i : Fin 108, witPt i =
      (MvPolynomial.eval ![witT.1, witT.2] (PP i).1 / MvPolynomial.eval ![witT.1, witT.2] (PP i).2.2,
       MvPolynomial.eval ![witT.1, witT.2] (PP i).2.1 / MvPolynomial.eval ![witT.1, witT.2] (PP i).2.2))
    (hwit_not_eq : ∀ {i j k : Fin 108}, i < j → ({i, j, k} : Finset (Fin 108)) ∉ G54 →
      witPt k ≠ thirdPlusR (witPt i) (witPt j) ∧ witPt k ≠ thirdMinusR (witPt i) (witPt j))
    (heval : ∀ {t : ℝ × ℝ}, t ∈ U_t → ∀ i : Fin 108, MvPolynomial.eval ![t.1, t.2] (PP i).2.2 ≠ 0 →
      rawMeet (phi t) i = some
        (MvPolynomial.eval ![t.1, t.2] (PP i).1 / MvPolynomial.eval ![t.1, t.2] (PP i).2.2,
         MvPolynomial.eval ![t.1, t.2] (PP i).2.1 / MvPolynomial.eval ![t.1, t.2] (PP i).2.2))
    (hG54_card : G54.card = 54)
    (hG54_card3 : ∀ A ∈ G54, A.card = 3)
    (hG54_equil : ∀ (z : Point), z ∈ shapes → ∀ (P : Fin 108 → Point),
      (∀ i, rawMeet z i = some (P i)) → Function.Injective P → ∀ A ∈ G54,
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A.image P, ∀ y ∈ A.image P, x ≠ y → sqDist x y = r) :
    ∃ good : Set Point, IsOpen good ∧ good ⊆ shapes ∧ shapes ⊆ closure good ∧
      ∀ z ∈ good, numEquilateral z = 54 := by
  classical
  let S_den : Set (ℝ × ℝ) := ⋂ i : Fin 108, {t | MvPolynomial.eval ![t.1, t.2] (PP i).2.2 ≠ 0}
  let S_inj : Set (ℝ × ℝ) :=
    ⋂ i : Fin 108, ⋂ j : Fin 108,
      if i < j then
        {t | MvPolynomial.eval ![t.1, t.2] (diffXPoly PP i j) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (diffYPoly PP i j) ≠ 0}
      else Set.univ
  let S_eqp : Set (ℝ × ℝ) :=
    ⋂ i : Fin 108, ⋂ j : Fin 108, ⋂ k : Fin 108,
      if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP 1 i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP 1 i j k) ≠ 0}
      else Set.univ
  let S_eqm : Set (ℝ × ℝ) :=
    ⋂ i : Fin 108, ⋂ j : Fin 108, ⋂ k : Fin 108,
      if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP (-1) i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP (-1) i j k) ≠ 0}
      else Set.univ
  let W : Set (ℝ × ℝ) := S_den ∩ S_inj ∩ S_eqp ∩ S_eqm
  have hS_den : IsOpen S_den ∧ Dense S_den :=
    dense_open_iInter_fin 108 _ (fun i => isOpen_mvPoly_ne_zero _)
      (fun i => mvPoly_dense_ne_zero _ witT (hwit_ne_den i))
  have hS_inj : IsOpen S_inj ∧ Dense S_inj := by
    refine dense_open_iInter_fin 108 _ (fun i => (dense_open_iInter_fin 108 _ ?_ ?_).1)
      (fun i => (dense_open_iInter_fin 108 _ ?_ ?_).2)
    · intro j; split_ifs
      · exact (isOpen_mvPoly_ne_zero _).union (isOpen_mvPoly_ne_zero _)
      · exact isOpen_univ
    · intro j; split_ifs with hlt
      · have hne : witPt i ≠ witPt j := fun h => ne_of_lt hlt (witPt_injective h)
        rw [hwit_eq, hwit_eq] at hne
        have hd1 := hwit_ne_den i; have hd2 := hwit_ne_den j
        have hor : MvPolynomial.eval ![witT.1, witT.2] (diffXPoly PP i j) ≠ 0 ∨
                   MvPolynomial.eval ![witT.1, witT.2] (diffYPoly PP i j) ≠ 0 := by
          by_contra hc; push Not at hc
          apply hne; apply Prod.ext <;> rw [div_eq_div_iff hd1 hd2]
          · have := hc.1; simp only [diffXPoly, map_sub, map_mul] at this; linarith
          · have := hc.2; simp only [diffYPoly, map_sub, map_mul] at this; linarith
        rcases hor with hx | hy
        · exact (mvPoly_dense_ne_zero _ witT hx).mono Set.subset_union_left
        · exact (mvPoly_dense_ne_zero _ witT hy).mono Set.subset_union_right
      · exact dense_univ
    · intro j; split_ifs
      · exact (isOpen_mvPoly_ne_zero _).union (isOpen_mvPoly_ne_zero _)
      · exact isOpen_univ
    · intro j; split_ifs with hlt
      · have hne : witPt i ≠ witPt j := fun h => ne_of_lt hlt (witPt_injective h)
        rw [hwit_eq, hwit_eq] at hne
        have hd1 := hwit_ne_den i; have hd2 := hwit_ne_den j
        have hor : MvPolynomial.eval ![witT.1, witT.2] (diffXPoly PP i j) ≠ 0 ∨
                   MvPolynomial.eval ![witT.1, witT.2] (diffYPoly PP i j) ≠ 0 := by
          by_contra hc; push Not at hc
          apply hne; apply Prod.ext <;> rw [div_eq_div_iff hd1 hd2]
          · have := hc.1; simp only [diffXPoly, map_sub, map_mul] at this; linarith
          · have := hc.2; simp only [diffYPoly, map_sub, map_mul] at this; linarith
        rcases hor with hx | hy
        · exact (mvPoly_dense_ne_zero _ witT hx).mono Set.subset_union_left
        · exact (mvPoly_dense_ne_zero _ witT hy).mono Set.subset_union_right
      · exact dense_univ
  have hS_eqp_ijk : ∀ i j k : Fin 108,
      IsOpen (if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP 1 i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP 1 i j k) ≠ 0} else Set.univ) ∧
      Dense (if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP 1 i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP 1 i j k) ≠ 0} else Set.univ) := by
    intro i j k; split_ifs with hq
    · refine ⟨(isOpen_mvPoly_ne_zero _).union (isOpen_mvPoly_ne_zero _), ?_⟩
      have hne := (hwit_not_eq hq.1 hq.2.2).1
      rw [hwit_eq, hwit_eq, hwit_eq] at hne
      have hd1 := hwit_ne_den i; have hd2 := hwit_ne_den j; have hd3 := hwit_ne_den k
      have hor : MvPolynomial.eval ![witT.1, witT.2] (thirdXPoly PP 1 i j k) ≠ 0 ∨
                 MvPolynomial.eval ![witT.1, witT.2] (thirdYPoly PP 1 i j k) ≠ 0 := by
        by_contra hc; push Not at hc
        apply hne; apply Prod.ext <;> dsimp only [thirdPlusR]
        · have h1 := hc.1
          simp only [thirdXPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, one_mul] at h1
          field_simp [hd1, hd2, hd3]; linarith
        · have h2 := hc.2
          simp only [thirdYPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, one_mul] at h2
          field_simp [hd1, hd2, hd3]; linarith
      rcases hor with hx | hy
      · exact (mvPoly_dense_ne_zero _ witT hx).mono Set.subset_union_left
      · exact (mvPoly_dense_ne_zero _ witT hy).mono Set.subset_union_right
    · exact ⟨isOpen_univ, dense_univ⟩
  have hS_eqm_ijk : ∀ i j k : Fin 108,
      IsOpen (if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP (-1) i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP (-1) i j k) ≠ 0} else Set.univ) ∧
      Dense (if i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin 108)) ∉ G54 then
        {t : ℝ × ℝ | MvPolynomial.eval ![t.1, t.2] (thirdXPoly PP (-1) i j k) ≠ 0 ∨
             MvPolynomial.eval ![t.1, t.2] (thirdYPoly PP (-1) i j k) ≠ 0} else Set.univ) := by
    intro i j k; split_ifs with hq
    · refine ⟨(isOpen_mvPoly_ne_zero _).union (isOpen_mvPoly_ne_zero _), ?_⟩
      have hne := (hwit_not_eq hq.1 hq.2.2).2
      rw [hwit_eq, hwit_eq, hwit_eq] at hne
      have hd1 := hwit_ne_den i; have hd2 := hwit_ne_den j; have hd3 := hwit_ne_den k
      have hor : MvPolynomial.eval ![witT.1, witT.2] (thirdXPoly PP (-1) i j k) ≠ 0 ∨
                 MvPolynomial.eval ![witT.1, witT.2] (thirdYPoly PP (-1) i j k) ≠ 0 := by
        by_contra hc; push Not at hc
        apply hne; apply Prod.ext <;> dsimp only [thirdMinusR]
        · have h1 := hc.1
          simp only [thirdXPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, neg_mul, one_mul] at h1
          field_simp [hd1, hd2, hd3]; linarith
        · have h2 := hc.2
          simp only [thirdYPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, neg_mul, one_mul] at h2
          field_simp [hd1, hd2, hd3]; linarith
      rcases hor with hx | hy
      · exact (mvPoly_dense_ne_zero _ witT hx).mono Set.subset_union_left
      · exact (mvPoly_dense_ne_zero _ witT hy).mono Set.subset_union_right
    · exact ⟨isOpen_univ, dense_univ⟩
  have hS_eqp : IsOpen S_eqp ∧ Dense S_eqp :=
    dense_open_iInter_fin 108 _
      (fun i => (dense_open_iInter_fin 108 _
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqp_ijk i j k).1) (fun k => (hS_eqp_ijk i j k).2)).1)
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqp_ijk i j k).1) (fun k => (hS_eqp_ijk i j k).2)).2)).1)
      (fun i => (dense_open_iInter_fin 108 _
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqp_ijk i j k).1) (fun k => (hS_eqp_ijk i j k).2)).1)
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqp_ijk i j k).1) (fun k => (hS_eqp_ijk i j k).2)).2)).2)
  have hS_eqm : IsOpen S_eqm ∧ Dense S_eqm :=
    dense_open_iInter_fin 108 _
      (fun i => (dense_open_iInter_fin 108 _
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqm_ijk i j k).1) (fun k => (hS_eqm_ijk i j k).2)).1)
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqm_ijk i j k).1) (fun k => (hS_eqm_ijk i j k).2)).2)).1)
      (fun i => (dense_open_iInter_fin 108 _
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqm_ijk i j k).1) (fun k => (hS_eqm_ijk i j k).2)).1)
        (fun j => (dense_open_iInter_fin 108 _ (fun k => (hS_eqm_ijk i j k).1) (fun k => (hS_eqm_ijk i j k).2)).2)).2)
  have hW_open : IsOpen W := ((hS_den.1.inter hS_inj.1).inter hS_eqp.1).inter hS_eqm.1
  have hW_dense : Dense W :=
    ((hS_den.2.inter_of_isOpen_left hS_inj.2 hS_den.1).inter_of_isOpen_left hS_eqp.2 (hS_den.1.inter hS_inj.1)).inter_of_isOpen_left
      hS_eqm.2 ((hS_den.1.inter hS_inj.1).inter hS_eqp.1)
  refine ⟨shapes ∩ psi ⁻¹' W, ?_, Set.inter_subset_left, ?_, ?_⟩
  · exact continuousOn_psi.isOpen_inter_preimage isOpen_shapes hW_open
  · intro z hz
    rw [mem_closure_iff]
    intro O hO hzO
    have hphi_cont : Continuous phi :=
      (continuous_const.mul (Real.continuous_arctan.comp continuous_fst)).prodMk
        (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))
    have hO_pre : IsOpen (U_t ∩ phi ⁻¹' O) := isOpen_U_t.inter (hphi_cont.isOpen_preimage O hO)
    have hpsi_mem : psi z ∈ U_t ∩ phi ⁻¹' O := ⟨psi_mem_U_t hz, by simpa [phi_psi hz] using hzO⟩
    obtain ⟨t, ⟨htU, htO⟩, htW⟩ := hW_dense.inter_open_nonempty _ hO_pre ⟨psi z, hpsi_mem⟩
    refine ⟨phi t, htO, phi_mem_shapes htU, ?_⟩
    have hpsiphi : psi (phi t) = t := by
      apply Prod.ext <;> dsimp [psi, phi]
      · have : 6 * Real.arctan t.1 / 6 = Real.arctan t.1 := by ring
        rw [this, Real.tan_arctan]
      · have : 6 * Real.arctan t.2 / 6 = Real.arctan t.2 := by ring
        rw [this, Real.tan_arctan]
    simpa [hpsiphi] using htW
  · intro z ⟨hz_shapes, hz_W⟩
    set t := psi z
    have htU : t ∈ U_t := psi_mem_U_t hz_shapes
    have hphi_t : phi t = z := phi_psi hz_shapes
    obtain ⟨⟨⟨ht_den, ht_inj⟩, ht_eqp⟩, ht_eqm⟩ := hz_W
    let P : Fin 108 → Point := fun i =>
      (MvPolynomial.eval ![t.1, t.2] (PP i).1 / MvPolynomial.eval ![t.1, t.2] (PP i).2.2,
       MvPolynomial.eval ![t.1, t.2] (PP i).2.1 / MvPolynomial.eval ![t.1, t.2] (PP i).2.2)
    have hden : ∀ i : Fin 108, MvPolynomial.eval ![t.1, t.2] (PP i).2.2 ≠ 0 := by
      intro i; exact Set.mem_iInter.mp ht_den i
    have hP : ∀ i : Fin 108, rawMeet z i = some (P i) := by
      intro i; rw [← hphi_t]; exact heval htU i (hden i)
    have hinj : Function.Injective P := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hor := Set.mem_iInter.mp (Set.mem_iInter.mp ht_inj i) j
        rw [if_pos hlt] at hor
        have hfst := congrArg Prod.fst hij; have hsnd := congrArg Prod.snd hij
        dsimp [P] at hfst hsnd
        rw [div_eq_div_iff (hden i) (hden j)] at hfst hsnd
        rcases hor with hx | hy
        · apply hx; simp only [diffXPoly, map_sub, map_mul]; linarith
        · apply hy; simp only [diffYPoly, map_sub, map_mul]; linarith
      · have hor := Set.mem_iInter.mp (Set.mem_iInter.mp ht_inj j) i
        rw [if_pos hlt] at hor
        have hfst := congrArg Prod.fst hij.symm; have hsnd := congrArg Prod.snd hij.symm
        dsimp [P] at hfst hsnd
        rw [div_eq_div_iff (hden j) (hden i)] at hfst hsnd
        rcases hor with hx | hy
        · apply hx; simp only [diffXPoly, map_sub, map_mul]; linarith
        · apply hy; simp only [diffYPoly, map_sub, map_mul]; linarith
    have hcross : crossings z = (Finset.univ : Finset (Fin 108)).image P := by
      rw [crossings_eq_image]
      ext x
      simp only [Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩; rw [hP i] at hi; exact ⟨i, Option.some.inj hi⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, hP i⟩
    unfold numEquilateral
    rw [hcross]
    have hImgInj : Function.Injective (Finset.image P) := by
      intro A B h
      ext x
      have hx := congrArg (P x ∈ ·) h
      simpa [Finset.mem_image, hinj.eq_iff] using hx
    suffices hbij : ((((Finset.univ : Finset (Fin 108)).image P).powersetCard 3).filter fun s =>
        ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → sqDist x y = r) =
        G54.image (Finset.image P) by
      rw [hbij, Finset.card_image_of_injective _ hImgInj, hG54_card]
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hEq⟩
      obtain ⟨A, _, rfl⟩ : ∃ A : Finset (Fin 108), A ⊆ Finset.univ ∧ A.image P = s :=
        Finset.subset_image_iff.mp hsub
      have hAcard : A.card = 3 := by rwa [Finset.card_image_of_injective A hinj] at hcard
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hAcard
      have hord : ∃ a b c : Fin 108, a < b ∧ b < c ∧ ({i, j, k} : Finset (Fin 108)) = {a, b, c} := by
        have hperm : ∀ x y z : Fin 108, ({x, y, z} : Finset (Fin 108)) = {x, z, y} := by
          intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        have hswap : ∀ x y z : Fin 108, ({x, y, z} : Finset (Fin 108)) = {y, x, z} := by
          intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        rcases lt_or_gt_of_ne hij with h1 | h1 <;>
        rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
        rcases lt_or_gt_of_ne hik with h3 | h3
        · exact ⟨i, j, k, h1, h2, rfl⟩
        · omega
        · exact ⟨i, k, j, h3, h2, hperm i j k⟩
        · exact ⟨k, i, j, h3, h1, by rw [hperm i j k, hswap i k j]⟩
        · exact ⟨j, i, k, h1, h3, hswap i j k⟩
        · exact ⟨j, k, i, h2, h3, by rw [hswap i j k, hperm j i k]⟩
        · omega
        · exact ⟨k, j, i, h2, h1, by rw [hswap i j k, hperm j i k, hswap j k i]⟩
      obtain ⟨a, b, c, hab, hbc, hAeq⟩ := hord
      rw [hAeq] at hEq ⊢
      refine ⟨{a, b, c}, ?_, rfl⟩
      by_contra hnot
      have hImg : ({a, b, c} : Finset (Fin 108)).image P = {P a, P b, P c} := by
        simp [Finset.image_insert]
      rw [hImg] at hEq
      have hE : IsEquil (P a) (P b) (P c) :=
        (isEquil_card3_iff (fun h => ne_of_lt hab (hinj h))
          (fun h => ne_of_lt hbc (hinj h)) (fun h => ne_of_lt (lt_trans hab hbc) (hinj h))).mp hEq
      obtain ⟨_, hpl | hmn⟩ := (isEquil_iff_third (P a) (P b) (P c)).mp hE
      · have hor := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ht_eqp a) b) c
        rw [if_pos ⟨hab, hbc, hnot⟩] at hor
        have hfst := congrArg Prod.fst hpl; have hsnd := congrArg Prod.snd hpl
        dsimp [P, thirdPlusR] at hfst hsnd
        rcases hor with hx | hy
        · apply hx
          simp only [thirdXPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, one_mul]
          have := congrArg (· * (2 * MvPolynomial.eval ![t.1, t.2] (PP a).2.2 *
            MvPolynomial.eval ![t.1, t.2] (PP b).2.2 * MvPolynomial.eval ![t.1, t.2] (PP c).2.2)) hfst
          field_simp [hden a, hden b, hden c] at this; linarith
        · apply hy
          simp only [thirdYPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, one_mul]
          have := congrArg (· * (2 * MvPolynomial.eval ![t.1, t.2] (PP a).2.2 *
            MvPolynomial.eval ![t.1, t.2] (PP b).2.2 * MvPolynomial.eval ![t.1, t.2] (PP c).2.2)) hsnd
          field_simp [hden a, hden b, hden c] at this; linarith
      · have hor := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ht_eqm a) b) c
        rw [if_pos ⟨hab, hbc, hnot⟩] at hor
        have hfst := congrArg Prod.fst hmn; have hsnd := congrArg Prod.snd hmn
        dsimp [P, thirdMinusR] at hfst hsnd
        rcases hor with hx | hy
        · apply hx
          simp only [thirdXPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, neg_mul, one_mul]
          have := congrArg (· * (2 * MvPolynomial.eval ![t.1, t.2] (PP a).2.2 *
            MvPolynomial.eval ![t.1, t.2] (PP b).2.2 * MvPolynomial.eval ![t.1, t.2] (PP c).2.2)) hfst
          field_simp [hden a, hden b, hden c] at this; linarith
        · apply hy
          simp only [thirdYPoly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, neg_mul, one_mul]
          have := congrArg (· * (2 * MvPolynomial.eval ![t.1, t.2] (PP a).2.2 *
            MvPolynomial.eval ![t.1, t.2] (PP b).2.2 * MvPolynomial.eval ![t.1, t.2] (PP c).2.2)) hsnd
          field_simp [hden a, hden b, hden c] at this; linarith
    · rintro ⟨A, hA, rfl⟩
      have hA3 : A.card = 3 := hG54_card3 A hA
      exact ⟨⟨Finset.image_subset_image (Finset.subset_univ A),
              by rw [Finset.card_image_of_injective A hinj, hA3]⟩,
             hG54_equil z hz_shapes P hP hinj A hA⟩

theorem generic_clause :
    ∃ good : Set Point, IsOpen good ∧ good ⊆ shapes ∧ shapes ⊆ closure good ∧
      ∀ z ∈ good, numEquilateral z = 54 :=
  generic_clause_aux PPoly generic54 witP_ne_den witPt_eq_PPoly
    (fun hij hnot => witPt_not_equil_of_not_mem hij hnot)
    (fun htU i hden => eval_PPoly_rawMeet htU i hden)
    generic54_card generic54_card3 generic54_equil


/-! ## Section 4: Degree-6 ring `Z6 ≃ ℤ[2 cos(π/18)]` and exact special triangle counts (92 and 188) -/

structure Z6 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  deriving DecidableEq

def Z6.zero : Z6 := ⟨0, 0, 0, 0, 0, 0⟩
def Z6.one : Z6 := ⟨1, 0, 0, 0, 0, 0⟩
def Z6.ofInt (n : ℤ) : Z6 := ⟨n, 0, 0, 0, 0, 0⟩
def Z6.gen : Z6 := ⟨0, 1, 0, 0, 0, 0⟩
def Z6.sqrt3 : Z6 := ⟨0, -3, 0, 1, 0, 0⟩

def Z6.add (x y : Z6) : Z6 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

def Z6.neg (x : Z6) : Z6 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩

def Z6.sub (x y : Z6) : Z6 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩

def Z6.mul (x y : Z6) : Z6 :=
  ⟨x.c0 * y.c0 + 3 * x.c1 * y.c5 + 3 * x.c2 * y.c4 + 3 * x.c3 * y.c3 + 18 * x.c3 * y.c5 +
     3 * x.c4 * y.c2 + 18 * x.c4 * y.c4 + 3 * x.c5 * y.c1 + 18 * x.c5 * y.c3 + 81 * x.c5 * y.c5,
   x.c0 * y.c1 + x.c1 * y.c0 + 3 * x.c2 * y.c5 + 3 * x.c3 * y.c4 + 3 * x.c4 * y.c3 +
     18 * x.c4 * y.c5 + 3 * x.c5 * y.c2 + 18 * x.c5 * y.c4,
   x.c0 * y.c2 + x.c1 * y.c1 - 9 * x.c1 * y.c5 + x.c2 * y.c0 - 9 * x.c2 * y.c4 - 9 * x.c3 * y.c3 -
     51 * x.c3 * y.c5 - 9 * x.c4 * y.c2 - 51 * x.c4 * y.c4 - 9 * x.c5 * y.c1 - 51 * x.c5 * y.c3 -
     225 * x.c5 * y.c5,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 - 9 * x.c2 * y.c5 + x.c3 * y.c0 - 9 * x.c3 * y.c4 -
     9 * x.c4 * y.c3 - 51 * x.c4 * y.c5 - 9 * x.c5 * y.c2 - 51 * x.c5 * y.c4,
   x.c0 * y.c4 + x.c1 * y.c3 + 6 * x.c1 * y.c5 + x.c2 * y.c2 + 6 * x.c2 * y.c4 + x.c3 * y.c1 +
     6 * x.c3 * y.c3 + 27 * x.c3 * y.c5 + x.c4 * y.c0 + 6 * x.c4 * y.c2 + 27 * x.c4 * y.c4 +
     6 * x.c5 * y.c1 + 27 * x.c5 * y.c3 + 111 * x.c5 * y.c5,
   x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + 6 * x.c2 * y.c5 + x.c3 * y.c2 + 6 * x.c3 * y.c4 +
     x.c4 * y.c1 + 6 * x.c4 * y.c3 + 27 * x.c4 * y.c5 + x.c5 * y.c0 + 6 * x.c5 * y.c2 +
     27 * x.c5 * y.c4⟩

def Z6.eval {R : Type*} [CommRing R] (a : R) (x : Z6) : R :=
  (x.c0 : R) + (x.c1 : R) * a + (x.c2 : R) * a ^ 2 +
  (x.c3 : R) * a ^ 3 + (x.c4 : R) * a ^ 4 + (x.c5 : R) * a ^ 5

lemma Z6.eval_zero {R : Type*} [CommRing R] (a : R) : Z6.eval a Z6.zero = 0 := by
  simp [Z6.eval, Z6.zero]

lemma Z6.eval_ofInt {R : Type*} [CommRing R] (a : R) (n : ℤ) : Z6.eval a (Z6.ofInt n) = (n : R) := by
  simp [Z6.eval, Z6.ofInt]

lemma Z6.eval_gen {R : Type*} [CommRing R] (a : R) : Z6.eval a Z6.gen = a := by
  simp [Z6.eval, Z6.gen]

lemma Z6.eval_add {R : Type*} [CommRing R] (a : R) (x y : Z6) :
    Z6.eval a (Z6.add x y) = Z6.eval a x + Z6.eval a y := by
  simp only [Z6.eval, Z6.add, Int.cast_add]; ring

lemma Z6.eval_sub {R : Type*} [CommRing R] (a : R) (x y : Z6) :
    Z6.eval a (Z6.sub x y) = Z6.eval a x - Z6.eval a y := by
  simp only [Z6.eval, Z6.sub, Int.cast_sub]; ring

lemma Z6.eval_neg {R : Type*} [CommRing R] (a : R) (x : Z6) :
    Z6.eval a (Z6.neg x) = -Z6.eval a x := by
  simp only [Z6.eval, Z6.neg, Int.cast_neg]; ring

lemma Z6.eval_mul {R : Type*} [CommRing R] {a : R} (ha : a ^ 6 - 6 * a ^ 4 + 9 * a ^ 2 - 3 = 0)
    (x y : Z6) : Z6.eval a (Z6.mul x y) = Z6.eval a x * Z6.eval a y := by
  simp only [Z6.eval, Z6.mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  let c6 : R := (x.c1 : R) * y.c5 + x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2 + x.c5 * y.c1
  let c7 : R := (x.c2 : R) * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2
  let c8 : R := (x.c3 : R) * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  let c9 : R := (x.c4 : R) * y.c5 + x.c5 * y.c4
  let c10 : R := (x.c5 : R) * y.c5
  linear_combination -(c6 + c7 * a + c8 * (a ^ 2 + 6) + c9 * (a ^ 3 + 6 * a) + c10 * (a ^ 4 + 6 * a ^ 2 + 27)) * ha

noncomputable def alphaR : ℝ := 2 * Real.cos (Real.pi / 18)

lemma alphaR_cube : alphaR ^ 3 - 3 * alphaR = Real.sqrt 3 := by
  have h3 := Real.cos_three_mul (Real.pi / 18)
  have hpi : 3 * (Real.pi / 18) = Real.pi / 6 := by ring
  rw [hpi, Real.cos_pi_div_six] at h3
  unfold alphaR
  linarith

lemma alphaR_poly : alphaR ^ 6 - 6 * alphaR ^ 4 + 9 * alphaR ^ 2 - 3 = 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (alphaR ^ 3 - 3 * alphaR + Real.sqrt 3) * alphaR_cube + hs

noncomputable def Z6.toReal (x : Z6) : ℝ := Z6.eval alphaR x

lemma Z6.toReal_sqrt3 : Z6.toReal Z6.sqrt3 = Real.sqrt 3 := by
  unfold Z6.toReal Z6.eval Z6.sqrt3
  push_cast
  linear_combination alphaR_cube

lemma Z6.toReal_injective : ∀ x : Z6, Z6.toReal x = 0 → x = Z6.zero := by
  intro x hx
  -- Eisenstein irreducibility of fZ = X^6 - 6X^4 + 9X^2 - 3 at p = 3
  let fZ : Polynomial ℤ :=
    Polynomial.X ^ 6 - Polynomial.C 6 * Polynomial.X ^ 4 + Polynomial.C 9 * Polynomial.X ^ 2 - Polynomial.C 3
  have hfZ_deg : fZ.natDegree = 6 := by
    dsimp only [fZ]; compute_degree!
  have hfZ_monic : fZ.Monic := by
    dsimp only [fZ]; monicity!
  have hfZ_coeff : ∀ n : ℕ, fZ.coeff n =
      if n = 6 then 1 else if n = 4 then -6 else if n = 2 then 9 else if n = 0 then -3 else 0 := by
    intro n
    simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases h6 : n = 6
    · subst h6; simp
    · by_cases h4 : n = 4
      · subst h4; simp
      · by_cases h2 : n = 2
        · subst h2; simp
        · by_cases h0 : n = 0
          · subst h0; simp
          · simp [h6, h4, h2, h0]
  have hP_prime : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr Int.prime_three
  have hfZ_irred : Irreducible fZ := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(3 : ℤ)})
    · exact hP_prime
    · rw [hfZ_monic.leadingCoeff]; exact Ideal.IsPrime.one_notMem hP_prime
    · intro n hn
      rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg] at hn
      have hlt : n < 6 := WithBot.coe_lt_coe.mp hn
      rw [hfZ_coeff n, Ideal.mem_span_singleton]
      interval_cases n <;> norm_num
    · rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg]
      exact WithBot.coe_pos.mpr (by norm_num)
    · rw [hfZ_coeff 0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · exact hfZ_monic.isPrimitive
  let fQ : Polynomial ℚ := fZ.map (Int.castRingHom ℚ)
  have hfQ_irred : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp hfZ_irred
  have hfQ_deg : fQ.natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hfZ_deg]
  let pQ : Polynomial ℚ :=
    Polynomial.C (x.c0 : ℚ) + Polynomial.C (x.c1 : ℚ) * Polynomial.X +
    Polynomial.C (x.c2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (x.c3 : ℚ) * Polynomial.X ^ 3 +
    Polynomial.C (x.c4 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (x.c5 : ℚ) * Polynomial.X ^ 5
  have hpQ_aeval : Polynomial.aeval alphaR pQ = 0 := by
    simp only [pQ, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    exact hx
  have hfQ_aeval : Polynomial.aeval alphaR fQ = 0 := by
    simp only [fQ, fZ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_sub, map_add, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Int.coe_castRingHom]
    norm_num
    exact alphaR_poly
  have hpQ_zero : pQ = 0 := by
    by_contra hpne
    have hdeg_lt : pQ.natDegree < 6 := by
      dsimp only [pQ]
      have hle : (Polynomial.C (x.c0 : ℚ) + Polynomial.C (x.c1 : ℚ) * Polynomial.X +
          Polynomial.C (x.c2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (x.c3 : ℚ) * Polynomial.X ^ 3 +
          Polynomial.C (x.c4 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (x.c5 : ℚ) * Polynomial.X ^ 5).natDegree ≤ 5 := by
        compute_degree!
      omega
    have hndvd : ¬ fQ ∣ pQ := by
      intro hd
      have hle := Polynomial.natDegree_le_of_dvd hd hpne
      omega
    have hcop : IsCoprime fQ pQ := (hfQ_irred.coprime_iff_not_dvd).mpr hndvd
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.aeval alphaR) huv
    simp only [map_add, map_mul, map_one, hfQ_aeval, hpQ_aeval, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hcoeff : ∀ k : ℕ, pQ.coeff k = 0 := fun k => by rw [hpQ_zero, Polynomial.coeff_zero]
  have hc0 : x.c0 = 0 := by
    have h := hcoeff 0
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  have hc1 : x.c1 = 0 := by
    have h := hcoeff 1
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  have hc2 : x.c2 = 0 := by
    have h := hcoeff 2
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  have hc3 : x.c3 = 0 := by
    have h := hcoeff 3
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  have hc4 : x.c4 = 0 := by
    have h := hcoeff 4
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  have hc5 : x.c5 = 0 := by
    have h := hcoeff 5
    simp only [pQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact_mod_cast h
  cases x; simp_all [Z6.zero]

abbrev Q6 : ℕ := 1000081
abbrev C0_6 : ZMod Q6 := 562935
abbrev INV2_6 : ℕ := 500041
abbrev HS3_6 : ℕ := 17756
abbrev S3_6 : ZMod Q6 := 35512

lemma C0_6_poly : C0_6 ^ 6 - 6 * C0_6 ^ 4 + 9 * C0_6 ^ 2 - 3 = 0 := by decide
lemma sp_consts :
    ((2 * INV2_6 : ℕ) : ZMod Q6) = 1 ∧
    ((2 * HS3_6 : ℕ) : ZMod Q6) = S3_6 ∧
    C0_6 ^ 3 - 3 * C0_6 = S3_6 := by decide

def Z6.toZMod (x : Z6) : ZMod Q6 := Z6.eval C0_6 x

lemma Z6.toZMod_sqrt3 : Z6.toZMod Z6.sqrt3 = S3_6 := by
  unfold Z6.toZMod Z6.eval Z6.sqrt3
  push_cast
  linear_combination sp_consts.2.2

lemma Z6.toReal_ne_zero_of_toZMod {x : Z6} (h : Z6.toZMod x ≠ 0) : Z6.toReal x ≠ 0 := by
  intro hr
  have hx0 := Z6.toReal_injective x hr
  exact h (by rw [hx0]; exact Z6.eval_zero C0_6)

/-! ### Exact `2 cos(k * π / 18)` and `2 sin(k * π / 18)` in `Z6` -/

def cos2Z6 (n : ℕ) : Z6 :=
  match n % 36 with
  | 0 => ⟨2, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨-2, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, -3, 0, 1, 0, 0⟩
  | 4 => ⟨2, 0, -4, 0, 1, 0⟩
  | 5 => ⟨0, 5, 0, -5, 0, 1⟩
  | 6 => ⟨1, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, -4, 0, 5, 0, -1⟩
  | 8 => ⟨-4, 0, 5, 0, -1, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0⟩
  | 10 => ⟨4, 0, -5, 0, 1, 0⟩
  | 11 => ⟨0, 4, 0, -5, 0, 1⟩
  | 12 => ⟨-1, 0, 0, 0, 0, 0⟩
  | 13 => ⟨0, -5, 0, 5, 0, -1⟩
  | 14 => ⟨-2, 0, 4, 0, -1, 0⟩
  | 15 => ⟨0, 3, 0, -1, 0, 0⟩
  | 16 => ⟨2, 0, -1, 0, 0, 0⟩
  | 17 => ⟨0, -1, 0, 0, 0, 0⟩
  | 18 => ⟨-2, 0, 0, 0, 0, 0⟩
  | 19 => ⟨0, -1, 0, 0, 0, 0⟩
  | 20 => ⟨2, 0, -1, 0, 0, 0⟩
  | 21 => ⟨0, 3, 0, -1, 0, 0⟩
  | 22 => ⟨-2, 0, 4, 0, -1, 0⟩
  | 23 => ⟨0, -5, 0, 5, 0, -1⟩
  | 24 => ⟨-1, 0, 0, 0, 0, 0⟩
  | 25 => ⟨0, 4, 0, -5, 0, 1⟩
  | 26 => ⟨4, 0, -5, 0, 1, 0⟩
  | 27 => ⟨0, 0, 0, 0, 0, 0⟩
  | 28 => ⟨-4, 0, 5, 0, -1, 0⟩
  | 29 => ⟨0, -4, 0, 5, 0, -1⟩
  | 30 => ⟨1, 0, 0, 0, 0, 0⟩
  | 31 => ⟨0, 5, 0, -5, 0, 1⟩
  | 32 => ⟨2, 0, -4, 0, 1, 0⟩
  | 33 => ⟨0, -3, 0, 1, 0, 0⟩
  | 34 => ⟨-2, 0, 1, 0, 0, 0⟩
  | _ => ⟨0, 1, 0, 0, 0, 0⟩

lemma cos2Z6_step :
    (List.range 34).all (fun k =>
      cos2Z6 (k + 2) == Z6.sub (Z6.mul Z6.gen (cos2Z6 (k + 1))) (cos2Z6 k)) = true := by
  decide

lemma toReal_cos2Z6_lt (n : ℕ) (hn : n < 36) :
    Z6.toReal (cos2Z6 n) = 2 * Real.cos ((n : ℝ) * (Real.pi / 18)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [cos2Z6, Z6.toReal, Z6.eval]
    | 1 => simp [cos2Z6, Z6.toReal, Z6.eval, alphaR]
    | k + 2 =>
      have hk : k < 34 := by omega
      have hrec := cos2Z6_step
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hrec
      rw [hrec k hk]
      unfold Z6.toReal
      rw [Z6.eval_sub, Z6.eval_mul alphaR_poly, Z6.eval_gen]
      have h0 : Z6.eval alphaR (cos2Z6 k) = 2 * Real.cos ((k : ℝ) * (Real.pi / 18)) :=
        ih k (by omega) (by omega)
      have h1 : Z6.eval alphaR (cos2Z6 (k + 1)) = 2 * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi / 18)) :=
        ih (k + 1) (by omega) (by omega)
      rw [h0, h1]
      unfold alphaR
      have hsum : Real.cos (((k + 2 : ℕ) : ℝ) * (Real.pi / 18)) + Real.cos ((k : ℝ) * (Real.pi / 18)) =
          2 * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi / 18)) * Real.cos (Real.pi / 18) := by
        have ha : ((k + 2 : ℕ) : ℝ) * (Real.pi / 18) = ((k + 1 : ℕ) : ℝ) * (Real.pi / 18) + Real.pi / 18 := by
          push_cast; ring
        have hb : (k : ℝ) * (Real.pi / 18) = ((k + 1 : ℕ) : ℝ) * (Real.pi / 18) - Real.pi / 18 := by
          push_cast; ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
      linarith

lemma toReal_cos2Z6 (n : ℕ) : Z6.toReal (cos2Z6 n) = 2 * Real.cos ((n : ℝ) * (Real.pi / 18)) := by
  have hmod : cos2Z6 n = cos2Z6 (n % 36) := by simp [cos2Z6]
  rw [hmod, toReal_cos2Z6_lt (n % 36) (Nat.mod_lt _ (by omega))]
  have hdiv : (n : ℝ) * (Real.pi / 18) =
      ((n % 36 : ℕ) : ℝ) * (Real.pi / 18) + (((n / 36 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have h1 : (n % 36) + 36 * (n / 36) = n := Nat.mod_add_div n 36
    have h2 : ((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
    rw [Int.cast_natCast]; linear_combination -(Real.pi / 18) * h2
  rw [hdiv, Real.cos_add_int_mul_two_pi]

def sin2Z6 (k : ℕ) : Z6 := cos2Z6 ((45 - k % 36) % 36)

lemma toReal_sin2Z6 (k : ℕ) : Z6.toReal (sin2Z6 k) = 2 * Real.sin ((k : ℝ) * (Real.pi / 18)) := by
  unfold sin2Z6
  rw [toReal_cos2Z6]
  have hmod : ∃ m : ℤ, (((45 - k % 36) % 36 : ℕ) : ℝ) * (Real.pi / 18) =
      Real.pi / 2 - (k : ℝ) * (Real.pi / 18) + (m : ℝ) * (2 * Real.pi) := by
    set r : ℕ := (45 - k % 36) % 36
    have hr : r = (45 - k % 36) % 36 := rfl
    have hdiv : (r : ℤ) + (k : ℤ) - 9 = 36 * (((r : ℤ) + (k : ℤ) - 9) / 36) := by omega
    refine ⟨((r : ℤ) + (k : ℤ) - 9) / 36, ?_⟩
    have hR : (r : ℝ) + (k : ℝ) - 9 = 36 * ((((r : ℤ) + (k : ℤ) - 9) / 36 : ℤ) : ℝ) := by exact_mod_cast hdiv
    linear_combination (Real.pi / 18) * hR
  rcases hmod with ⟨m, hm⟩
  rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two_sub]

def detZ6 (u v : Z6 × Z6) : Z6 :=
  Z6.sub (Z6.mul u.1 v.2) (Z6.mul u.2 v.1)

lemma toReal_detZ6 (u v : Z6 × Z6) :
    Z6.toReal (detZ6 u v) = det (Z6.toReal u.1, Z6.toReal u.2) (Z6.toReal v.1, Z6.toReal v.2) := by
  unfold detZ6 det Z6.toReal
  rw [Z6.eval_sub, Z6.eval_mul alphaR_poly, Z6.eval_mul alphaR_poly]

def dirAngle18 (k1 k2 : ℕ) (v : Fin 3) (k : Fin 6) : ℕ :=
  let m := k.val % 2 + 1
  let off := (k.val / 2) * 6
  let base :=
    match v.val with
    | 0 => m * (k1 / 3)
    | 1 => 18 - m * (k2 / 3)
    | _ => 18 + k1 + m * ((18 - k1 - k2) / 3)
  (base + off) % 36

def dir2Z6 (k1 k2 : ℕ) (v : Fin 3) (k : Fin 6) : Z6 × Z6 :=
  let a := dirAngle18 k1 k2 v k
  (cos2Z6 a, sin2Z6 a)

lemma toReal_dir2Z6 {z : Point} {k1 k2 : ℕ}
    (hz1 : z.1 = (k1 : ℝ) * (Real.pi / 18)) (hz2 : z.2 = (k2 : ℝ) * (Real.pi / 18))
    (hk1 : k1 % 3 = 0) (hk2 : k2 % 3 = 0) (hsum : k1 + k2 ≤ 18) (v : Fin 3) (k : Fin 6) :
    let d := dir2Z6 k1 k2 v k
    Z6.toReal d.1 = 2 * (direction z v k).1 ∧ Z6.toReal d.2 = 2 * (direction z v k).2 := by
  dsimp only [dir2Z6]
  rw [toReal_cos2Z6, toReal_sin2Z6]
  have hang : ∃ t : ℤ, ((dirAngle18 k1 k2 v k : ℕ) : ℝ) * (Real.pi / 18) =
      (baseTheta z v (k.val % 2 + 1) + (k.val / 2 : ℕ) * Real.pi / 3) + (t : ℝ) * (2 * Real.pi) := by
    have hmod_nat : ∀ a : ℕ, ∃ q : ℕ, (a % 36 : ℕ) + 36 * q = a := fun a => ⟨a / 36, by omega⟩
    unfold dirAngle18
    set m := k.val % 2 + 1
    have hm : m ≤ 2 := by omega
    fin_cases v
    · obtain ⟨q, hq⟩ := hmod_nat (m * (k1 / 3) + k.val / 2 * 6)
      refine ⟨-(q : ℤ), ?_⟩
      have hqR : (((m * (k1 / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) + 36 * (q : ℝ) =
          (m : ℝ) * ((k1 / 3 : ℕ) : ℝ) + (k.val / 2 : ℕ) * 6 := by exact_mod_cast hq
      have hk1R : ((k1 / 3 : ℕ) : ℝ) * 3 = (k1 : ℝ) := by exact_mod_cast (show (k1 / 3) * 3 = k1 by omega)
      change (((m * (k1 / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) * (Real.pi / 18) =
        ((m : ℝ) * z.1 / 3 + (k.val / 2 : ℕ) * Real.pi / 3) + ((-(q : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
      rw [hz1, Int.cast_neg, Int.cast_natCast]
      linear_combination (Real.pi / 18) * hqR + (m : ℝ) * (Real.pi / 54) * hk1R
    · obtain ⟨q, hq⟩ := hmod_nat (18 - m * (k2 / 3) + k.val / 2 * 6)
      refine ⟨-(q : ℤ), ?_⟩
      have hle : m * (k2 / 3) ≤ 18 := by
        have hk2_le : k2 / 3 ≤ 6 := by omega
        nlinarith
      have hqR : (((18 - m * (k2 / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) + 36 * (q : ℝ) =
          18 - (m : ℝ) * ((k2 / 3 : ℕ) : ℝ) + (k.val / 2 : ℕ) * 6 := by
        have h1 : (18 - m * (k2 / 3) + k.val / 2 * 6) % 36 + 36 * q + m * (k2 / 3) = 18 + k.val / 2 * 6 := by omega
        have h2 : (((18 - m * (k2 / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) + 36 * (q : ℝ) + (m : ℝ) * ((k2 / 3 : ℕ) : ℝ) =
            18 + (k.val / 2 : ℕ) * 6 := by exact_mod_cast h1
        linarith
      have hk2R : ((k2 / 3 : ℕ) : ℝ) * 3 = (k2 : ℝ) := by exact_mod_cast (show (k2 / 3) * 3 = k2 by omega)
      change (((18 - m * (k2 / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) * (Real.pi / 18) =
        ((Real.pi - (m : ℝ) * z.2 / 3) + (k.val / 2 : ℕ) * Real.pi / 3) + ((-(q : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
      rw [hz2, Int.cast_neg, Int.cast_natCast]
      linear_combination (Real.pi / 18) * hqR - (m : ℝ) * (Real.pi / 54) * hk2R
    · obtain ⟨q, hq⟩ := hmod_nat (18 + k1 + m * ((18 - k1 - k2) / 3) + k.val / 2 * 6)
      refine ⟨-(q : ℤ), ?_⟩
      have hqR : (((18 + k1 + m * ((18 - k1 - k2) / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) + 36 * (q : ℝ) =
          18 + (k1 : ℝ) + (m : ℝ) * (((18 - k1 - k2) / 3 : ℕ) : ℝ) + (k.val / 2 : ℕ) * 6 := by exact_mod_cast hq
      have hk3R : (((18 - k1 - k2) / 3 : ℕ) : ℝ) * 3 = 18 - (k1 : ℝ) - (k2 : ℝ) := by
        have h1 : ((18 - k1 - k2) / 3) * 3 + k1 + k2 = 18 := by omega
        have h2 : (((18 - k1 - k2) / 3 : ℕ) : ℝ) * 3 + (k1 : ℝ) + (k2 : ℝ) = 18 := by exact_mod_cast h1
        linarith
      change (((18 + k1 + m * ((18 - k1 - k2) / 3) + k.val / 2 * 6) % 36 : ℕ) : ℝ) * (Real.pi / 18) =
        ((Real.pi + z.1 + (m : ℝ) * (Real.pi - z.1 - z.2) / 3) + (k.val / 2 : ℕ) * Real.pi / 3) +
        ((-(q : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
      rw [hz1, hz2, Int.cast_neg, Int.cast_natCast]
      linear_combination (Real.pi / 18) * hqR + (m : ℝ) * (Real.pi / 54) * hk3R
  rcases hang with ⟨t, ht⟩
  rw [direction_eq, ht, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

def vert12Z6 (V2_12 : Z6 × Z6) (v : Fin 3) : Z6 × Z6 :=
  match v.val with
  | 0 => (Z6.zero, Z6.zero)
  | 1 => (Z6.ofInt 12, Z6.zero)
  | _ => V2_12

def checkSpecialMap108 (k1 k2 : ℕ) (V2_12 : Z6 × Z6)
    (pts12 : List (Z6 × Z6)) (map108 : List (Option Nat)) : Bool :=
  (map108.length == 108) &&
  (List.finRange 108).all fun i =>
    let p := pairOf i
    let v1 := vert12Z6 V2_12 p.1.1
    let v2 := vert12Z6 V2_12 p.2.1
    let d1 := dir2Z6 k1 k2 p.1.1 p.1.2
    let d2 := dir2Z6 k1 k2 p.2.1 p.2.2
    let dt := detZ6 d1 d2
    match map108.getD i.val none with
    | none => dt == Z6.zero
    | some idx =>
      (idx < pts12.length) &&
      (Z6.toZMod dt != 0) &&
      let pt := pts12.getD idx (Z6.zero, Z6.zero)
      (detZ6 (Z6.sub pt.1 v1.1, Z6.sub pt.2 v1.2) d1 == Z6.zero) &&
      (detZ6 (Z6.sub pt.1 v2.1, Z6.sub pt.2 v2.2) d2 == Z6.zero)

def checkSpecialSurj (N : ℕ) (map108 : List (Option Nat)) : Bool :=
  (List.range N).all fun idx => map108.contains (some idx)

def checkSpecialPtsMod (pts12 : List (Z6 × Z6)) (ptsMod : List (Nat × Nat)) : Bool :=
  (pts12.length == ptsMod.length) &&
  (List.range pts12.length).all fun idx =>
    let pt := pts12.getD idx (Z6.zero, Z6.zero)
    let pm := ptsMod.getD idx (0, 0)
    (pm.1 == (Z6.toZMod pt.1).val) && (pm.2 == (Z6.toZMod pt.2).val)

def checkSpecialTripleZ6 (pts12 : List (Z6 × Z6)) (t : Nat × Nat × Nat) : Bool :=
  let (a, b, c) := t
  (a < b) && (b < c) && (c < pts12.length) &&
  let pa := pts12.getD a (Z6.zero, Z6.zero)
  let pb := pts12.getD b (Z6.zero, Z6.zero)
  let pc := pts12.getD c (Z6.zero, Z6.zero)
  let two := Z6.ofInt 2
  let lhsX := Z6.mul two pc.1
  let lhsY := Z6.mul two pc.2
  let sumX := Z6.add pa.1 pb.1
  let sumY := Z6.add pa.2 pb.2
  let dx := Z6.sub pb.1 pa.1
  let dy := Z6.sub pb.2 pa.2
  let sdx := Z6.mul Z6.sqrt3 dx
  let sdy := Z6.mul Z6.sqrt3 dy
  let okPlus := (lhsX == Z6.sub sumX sdy) && (lhsY == Z6.add sumY sdx)
  let okMinus := (lhsX == Z6.add sumX sdy) && (lhsY == Z6.sub sumY sdx)
  okPlus || okMinus

def checkSpecialTriples (pts12 : List (Z6 × Z6)) (triples : List (Nat × Nat × Nat)) : Bool :=
  triples.all (checkSpecialTripleZ6 pts12)

def specialTripleKeys (triples : List (Nat × Nat × Nat)) : List Nat :=
  triples.map fun ⟨a, b, c⟩ => sort3 a b c

def listStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && listStrictlySorted (b :: rest)

lemma listStrictlySorted_gt {a : Nat} {l : List Nat}
    (h : listStrictlySorted (a :: l) = true) : ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; simp at hx
  | cons b rest ih =>
    simp only [listStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hmem)

lemma nodup_of_listStrictlySorted {l : List Nat} (h : listStrictlySorted l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have hgt := listStrictlySorted_gt h
      simp only [listStrictlySorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hgt a hm), ih h.2⟩

lemma sort3_ord_lt {a b c : ℕ} (ha : a < 128) (hb : b < 128) (hc : c < 128) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p < 128 ∧ q < 128 ∧ r < 128 ∧
      ({a, b, c} : Finset ℕ) = {p, q, r} ∧
      sort3 a b c = p * 16384 + q * 128 + r := by
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ c
    · exact ⟨a, b, c, h1, h2, ha, hb, hc, rfl, by simp [sort3, h1, h2]⟩
    · by_cases h3 : a ≤ c
      · exact ⟨a, c, b, h3, by omega, ha, hc, hb, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
      · exact ⟨c, a, b, by omega, h1, hc, ha, hb, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
  · by_cases h2 : a ≤ c
    · have hba : b ≤ a := by omega
      exact ⟨b, a, c, hba, h2, hb, ha, hc, by ext w; simp; tauto, by simp [sort3, h1, h2, hba]⟩
    · by_cases h3 : b ≤ c
      · exact ⟨b, c, a, h3, by omega, hb, hc, ha, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩
      · exact ⟨c, b, a, by omega, by omega, hc, hb, ha, by ext w; simp; tauto, by simp [sort3, h1, h2, h3]⟩

lemma sort3_nat_eq_iff {a b c a' b' c' : ℕ}
    (ha : a < 128) (hb : b < 128) (hc : c < 128)
    (ha' : a' < 128) (hb' : b' < 128) (hc' : c' < 128)
    (h : sort3 a b c = sort3 a' b' c') :
    ({a, b, c} : Finset ℕ) = {a', b', c'} := by
  obtain ⟨p, q, r, _, _, _, _, _, h1, hk1⟩ := sort3_ord_lt ha hb hc
  obtain ⟨p', q', r', _, _, _, _, _, h2, hk2⟩ := sort3_ord_lt ha' hb' hc'
  rw [hk1, hk2] at h
  have hp : p = p' := by omega
  have hq : q = q' := by omega
  have hr : r = r' := by omega
  rw [h1, h2, hp, hq, hr]

theorem special_triangle_count (z : Point) (k1 k2 N M : ℕ) (V2_12 : Z6 × Z6)
    (pts12 : List (Z6 × Z6)) (ptsMod : List (Nat × Nat))
    (map108 : List (Option Nat)) (triples : List (Nat × Nat × Nat))
    (bst : BST) (eqSet : NSet)
    (hz1 : z.1 = (k1 : ℝ) * (Real.pi / 18)) (hz2 : z.2 = (k2 : ℝ) * (Real.pi / 18))
    (hk1 : k1 % 3 = 0) (hk2 : k2 % 3 = 0) (hsum : k1 + k2 ≤ 18)
    (hV2x : Z6.toReal V2_12.1 = 12 * (vertex z 2).1)
    (hV2y : Z6.toReal V2_12.2 = 12 * (vertex z 2).2)
    (hN_len : pts12.length = N) (hN_lt : N < 128)
    (hM_len : triples.length = M) (hM_nodup : (specialTripleKeys triples).Nodup)
    (hmap : checkSpecialMap108 k1 k2 V2_12 pts12 map108 = true)
    (hsurj : checkSpecialSurj N map108 = true)
    (hpmod : checkSpecialPtsMod pts12 ptsMod = true)
    (hhit : checkHit bst ptsMod 0 = true)
    (htrip : checkSpecialTriples pts12 triples = true)
    (hall : checkAllMod Q6 INV2_6 HS3_6 bst eqSet ptsMod 0 = true)
    (heqsub : eqSet.toListAux [] = specialTripleKeys triples) :
    numEquilateral z = M := by
  classical
  let P : Fin N → Point := fun idx =>
    let pt := pts12[idx.val]'(by omega)
    (Z6.toReal pt.1 / 12, Z6.toReal pt.2 / 12)
  have hV12 : ∀ v : Fin 3,
      Z6.toReal (vert12Z6 V2_12 v).1 = 12 * (vertex z v).1 ∧
      Z6.toReal (vert12Z6 V2_12 v).2 = 12 * (vertex z v).2 := by
    intro v; fin_cases v
    · simp [vert12Z6, vertex, Z6.toReal, Z6.eval_zero]
    · change Z6.toReal (Z6.ofInt 12) = 12 * 1 ∧ Z6.toReal Z6.zero = 12 * 0
      simp [Z6.toReal, Z6.eval_ofInt, Z6.eval_zero]
    · simp [vert12Z6, hV2x, hV2y]
  have hpmod_len : ptsMod.length = N := by
    unfold checkSpecialPtsMod at hpmod
    simp only [Bool.and_eq_true, beq_iff_eq] at hpmod
    omega
  have hpmod_eq : ∀ idx : Fin N,
      (ptsMod[idx.val]'(by omega)).1 = (Z6.toZMod (pts12[idx.val]'(by omega)).1).val ∧
      (ptsMod[idx.val]'(by omega)).2 = (Z6.toZMod (pts12[idx.val]'(by omega)).2).val := by
    intro idx
    unfold checkSpecialPtsMod at hpmod
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hpmod
    have h := hpmod.2 idx.val (by omega)
    have h1 : pts12.getD idx.val (Z6.zero, Z6.zero) = pts12[idx.val]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have h2 : ptsMod.getD idx.val (0, 0) = ptsMod[idx.val]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, h2] at h
    exact h
  have hinj : Function.Injective P := by
    intro i j hij
    have hfst := congrArg Prod.fst hij; have hsnd := congrArg Prod.snd hij
    dsimp [P] at hfst hsnd
    dsimp only [Z6.toReal] at hfst hsnd
    have hrx : Z6.toReal (Z6.sub (pts12[i.val]'(by omega)).1 (pts12[j.val]'(by omega)).1) = 0 := by
      unfold Z6.toReal; rw [Z6.eval_sub]; linarith
    have hry : Z6.toReal (Z6.sub (pts12[i.val]'(by omega)).2 (pts12[j.val]'(by omega)).2) = 0 := by
      unfold Z6.toReal; rw [Z6.eval_sub]; linarith
    have hzx := Z6.toReal_injective _ hrx
    have hzy := Z6.toReal_injective _ hry
    have hmx : Z6.toZMod (pts12[i.val]'(by omega)).1 = Z6.toZMod (pts12[j.val]'(by omega)).1 := by
      have h0 := congrArg Z6.toZMod hzx
      unfold Z6.toZMod at h0 ⊢
      rw [Z6.eval_sub, Z6.eval_zero] at h0
      exact sub_eq_zero.mp h0
    have hmy : Z6.toZMod (pts12[i.val]'(by omega)).2 = Z6.toZMod (pts12[j.val]'(by omega)).2 := by
      have h0 := congrArg Z6.toZMod hzy
      unfold Z6.toZMod at h0 ⊢
      rw [Z6.eval_sub, Z6.eval_zero] at h0
      exact sub_eq_zero.mp h0
    have hhi := checkHit_spec bst ptsMod 0 hhit i.val (by omega)
    have hhj := checkHit_spec bst ptsMod 0 hhit j.val (by omega)
    have ⟨hix, hiy⟩ := hpmod_eq i
    have ⟨hjx, hjy⟩ := hpmod_eq j
    rw [hix, hiy, hmx, hmy, ← hjx, ← hjy, hhj] at hhi
    simp only [Nat.zero_add, Option.some.injEq] at hhi
    exact Fin.ext hhi.symm
  -- Step 1: crossings z = Finset.univ.image P
  have hraw : ∀ i : Fin 108,
      match map108.getD i.val none with
      | none => rawMeet z i = none
      | some idx => ∃ hlt : idx < N, rawMeet z i = some (P ⟨idx, hlt⟩) := by
    intro i
    unfold checkSpecialMap108 at hmap
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hmap
    have hi := hmap.2 i
    set p := pairOf i
    have ⟨hd1x, hd1y⟩ := toReal_dir2Z6 hz1 hz2 hk1 hk2 hsum p.1.1 p.1.2
    have ⟨hd2x, hd2y⟩ := toReal_dir2Z6 hz1 hz2 hk1 hk2 hsum p.2.1 p.2.2
    have ⟨hv1x, hv1y⟩ := hV12 p.1.1
    have ⟨hv2x, hv2y⟩ := hV12 p.2.1
    have hdet_rel : Z6.toReal (detZ6 (dir2Z6 k1 k2 p.1.1 p.1.2) (dir2Z6 k1 k2 p.2.1 p.2.2)) =
        4 * det (direction z p.1.1 p.1.2) (direction z p.2.1 p.2.2) := by
      rw [toReal_detZ6, hd1x, hd1y, hd2x, hd2y]; unfold det; ring
    cases hm : map108.getD i.val none with
    | none =>
      rw [hm] at hi
      simp only [beq_iff_eq] at hi
      have h0 : Z6.toReal (detZ6 (dir2Z6 k1 k2 p.1.1 p.1.2) (dir2Z6 k1 k2 p.2.1 p.2.2)) = 0 := by
        change Z6.toReal (detZ6 (dir2Z6 k1 k2 (pairOf i).1.1 (pairOf i).1.2) (dir2Z6 k1 k2 (pairOf i).2.1 (pairOf i).2.2)) = 0
        rw [hi]; exact Z6.eval_zero alphaR
      have hdet0 : det (direction z p.1.1 p.1.2) (direction z p.2.1 p.2.2) = 0 := by linarith
      unfold rawMeet meet; rw [if_pos hdet0]
    | some idx =>
      rw [hm] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hi
      have hlt : idx < N := by have := hi.1.1; omega
      refine ⟨hlt, ?_⟩
      have hdt_ne_r : Z6.toReal (detZ6 (dir2Z6 k1 k2 p.1.1 p.1.2) (dir2Z6 k1 k2 p.2.1 p.2.2)) ≠ 0 :=
        Z6.toReal_ne_zero_of_toZMod hi.1.2
      have hdet_ne : det (direction z p.1.1 p.1.2) (direction z p.2.1 p.2.2) ≠ 0 := by
        intro hc; apply hdt_ne_r; rw [hdet_rel, hc]; ring
      have hget : pts12.getD idx (Z6.zero, Z6.zero) = pts12[idx]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget] at hi
      have hline1 : det (P ⟨idx, hlt⟩ - vertex z p.1.1) (direction z p.1.1 p.1.2) = 0 := by
        have h0 := congrArg Z6.toReal hi.2.1
        rw [toReal_detZ6] at h0
        change det (Z6.eval alphaR (Z6.sub (pts12[idx]'(by omega)).1 (vert12Z6 V2_12 p.1.1).1),
                    Z6.eval alphaR (Z6.sub (pts12[idx]'(by omega)).2 (vert12Z6 V2_12 p.1.1).2))
                   (Z6.toReal (dir2Z6 k1 k2 p.1.1 p.1.2).1, Z6.toReal (dir2Z6 k1 k2 p.1.1 p.1.2).2) = Z6.eval alphaR Z6.zero at h0
        rw [Z6.eval_sub, Z6.eval_sub, Z6.eval_zero] at h0
        change det (Z6.toReal (pts12[idx]'(by omega)).1 - Z6.toReal (vert12Z6 V2_12 p.1.1).1,
                    Z6.toReal (pts12[idx]'(by omega)).2 - Z6.toReal (vert12Z6 V2_12 p.1.1).2)
                   (Z6.toReal (dir2Z6 k1 k2 p.1.1 p.1.2).1, Z6.toReal (dir2Z6 k1 k2 p.1.1 p.1.2).2) = 0 at h0
        rw [hv1x, hv1y, hd1x, hd1y] at h0
        unfold det at h0 ⊢; dsimp only [P, Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
      have hline2 : det (P ⟨idx, hlt⟩ - vertex z p.2.1) (direction z p.2.1 p.2.2) = 0 := by
        have h0 := congrArg Z6.toReal hi.2.2
        rw [toReal_detZ6] at h0
        change det (Z6.eval alphaR (Z6.sub (pts12[idx]'(by omega)).1 (vert12Z6 V2_12 p.2.1).1),
                    Z6.eval alphaR (Z6.sub (pts12[idx]'(by omega)).2 (vert12Z6 V2_12 p.2.1).2))
                   (Z6.toReal (dir2Z6 k1 k2 p.2.1 p.2.2).1, Z6.toReal (dir2Z6 k1 k2 p.2.1 p.2.2).2) = Z6.eval alphaR Z6.zero at h0
        rw [Z6.eval_sub, Z6.eval_sub, Z6.eval_zero] at h0
        change det (Z6.toReal (pts12[idx]'(by omega)).1 - Z6.toReal (vert12Z6 V2_12 p.2.1).1,
                    Z6.toReal (pts12[idx]'(by omega)).2 - Z6.toReal (vert12Z6 V2_12 p.2.1).2)
                   (Z6.toReal (dir2Z6 k1 k2 p.2.1 p.2.2).1, Z6.toReal (dir2Z6 k1 k2 p.2.1 p.2.2).2) = 0 at h0
        rw [hv2x, hv2y, hd2x, hd2y] at h0
        unfold det at h0 ⊢; dsimp only [P, Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
      unfold rawMeet
      exact meet_unique hdet_ne hline1 hline2
  have hcross : crossings z = (Finset.univ : Finset (Fin N)).image P := by
    rw [crossings_eq_image]
    ext x
    simp only [Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have hr := hraw i
      cases hm : map108.getD i.val none with
      | none => rw [hm] at hr; rw [hr] at hi; simp at hi
      | some idx =>
        rw [hm] at hr; rcases hr with ⟨hlt, hrm⟩
        rw [hrm] at hi; exact ⟨⟨idx, hlt⟩, Option.some.inj hi⟩
    · rintro ⟨idx, rfl⟩
      unfold checkSpecialSurj at hsurj
      simp only [List.all_eq_true, List.mem_range, List.contains_iff_exists_mem_beq] at hsurj
      obtain ⟨opt, hopt_mem, hopt_beq⟩ := hsurj idx.val idx.isLt
      have hopt_eq : opt = some idx.val := (by simpa using hopt_beq : some idx.val = opt).symm
      subst hopt_eq
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hopt_mem
      have hmlen : map108.length = 108 := by
        unfold checkSpecialMap108 at hmap
        simp only [Bool.and_eq_true, beq_iff_eq] at hmap; exact hmap.1
      have hr := hraw ⟨j, by omega⟩
      have hget : map108.getD j none = some idx.val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, hj_eq]; rfl
      rw [hget] at hr
      rcases hr with ⟨hlt, hrm⟩
      exact ⟨⟨j, by omega⟩, hrm⟩
  -- Step 2: Bijection between equilateral 3-subsets of `Finset.univ.image P` and `triples`
  let goodSets : Finset (Finset (Fin N)) :=
    (triples.filterMap fun ⟨a, b, c⟩ =>
      if h : a < N ∧ b < N ∧ c < N then
        some ({⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2⟩} : Finset (Fin N))
      else none).toFinset
  have htrip_bounds : ∀ t ∈ triples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < N := by
    intro ⟨a, b, c⟩ htmem
    unfold checkSpecialTriples at htrip
    have ht := List.all_eq_true.mp htrip (a, b, c) htmem
    unfold checkSpecialTripleZ6 at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, hN_len ▸ ht.1.2⟩
  have htrip_equil : ∀ (a b c : ℕ) (htmem : (a, b, c) ∈ triples)
      (ha : a < N) (hb : b < N) (hc : c < N), IsEquil (P ⟨a, ha⟩) (P ⟨b, hb⟩) (P ⟨c, hc⟩) := by
    intro a b c htmem ha hb hc
    have hbd := htrip_bounds (a, b, c) htmem
    unfold checkSpecialTriples at htrip
    have ht := List.all_eq_true.mp htrip (a, b, c) htmem
    unfold checkSpecialTripleZ6 at ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    rw [isEquil_iff_third]
    refine ⟨fun h => by have := congrArg Fin.val (hinj h); dsimp only at this; omega, ?_⟩
    have hga : pts12.getD a (Z6.zero, Z6.zero) = pts12[a]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hgb : pts12.getD b (Z6.zero, Z6.zero) = pts12[b]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hgc : pts12.getD c (Z6.zero, Z6.zero) = pts12[c]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hga, hgb, hgc] at ht
    rcases ht.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      have hrx := congrArg Z6.toReal hx; have hry := congrArg Z6.toReal hy
      simp only [Z6.toReal, Z6.eval_mul alphaR_poly, Z6.eval_ofInt, Z6.eval_sub, Z6.eval_add] at hrx hry
      have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
      rw [hs3] at hrx hry
      apply Prod.ext <;> dsimp only [P, thirdPlusR, Z6.toReal] <;> push_cast at hrx hry <;> linarith
    · right
      have hrx := congrArg Z6.toReal hx; have hry := congrArg Z6.toReal hy
      simp only [Z6.toReal, Z6.eval_mul alphaR_poly, Z6.eval_ofInt, Z6.eval_sub, Z6.eval_add] at hrx hry
      have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
      rw [hs3] at hrx hry
      apply Prod.ext <;> dsimp only [P, thirdMinusR, Z6.toReal] <;> push_cast at hrx hry <;> linarith
  -- Compute goodSets.card = M
  have hgood_card : goodSets.card = M := by
    let f : Nat × Nat × Nat → Option (Finset (Fin N)) := fun ⟨a, b, c⟩ =>
      if h : a < N ∧ b < N ∧ c < N then some ({⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2⟩} : Finset (Fin N)) else none
    have hflen : (triples.filterMap f).length = triples.length := by
      have : ∀ l : List (Nat × Nat × Nat), (∀ t ∈ l, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N) → (l.filterMap f).length = l.length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons t rest ih =>
          have ht := hl t (by simp)
          have hf_eq : f t = some ({⟨t.1, ht.1⟩, ⟨t.2.1, ht.2.1⟩, ⟨t.2.2, ht.2.2⟩} : Finset (Fin N)) := by
            rcases t with ⟨a, b, c⟩; simp [f, ht.1, ht.2.1, ht.2.2]
          simp [hf_eq, ih (fun x hx => hl x (by simp [hx]))]
      exact this triples (fun t ht => by have := htrip_bounds t ht; exact ⟨by omega, by omega, this.2.2⟩)
    have hnodup : (triples.filterMap f).Nodup := by
      -- Map Finset (Fin N) to Finset ℕ injectively via Fin.val
      have hsub : ∀ l : List (Nat × Nat × Nat),
          (∀ t ∈ l, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < N) →
          (specialTripleKeys l).Nodup → (l.filterMap f).Nodup := by
        intro l hl hnd
        induction l with
        | nil => simp
        | cons t rest ih =>
          have ht := hl t (by simp)
          have hlt3 : t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N := ⟨by omega, by omega, ht.2.2⟩
          have hf_eq : f t = some ({⟨t.1, hlt3.1⟩, ⟨t.2.1, hlt3.2.1⟩, ⟨t.2.2, hlt3.2.2⟩} : Finset (Fin N)) := by
            rcases t with ⟨a, b, c⟩; simp [f, hlt3.1, hlt3.2.1, hlt3.2.2]
          simp only [List.filterMap_cons, hf_eq, List.nodup_cons]
          simp only [specialTripleKeys, List.map_cons, List.nodup_cons] at hnd
          refine ⟨?_, ih (fun x hx => hl x (by simp [hx])) hnd.2⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨t', ht'_mem, ht'_eq⟩
          have ht' := hl t' (by simp [ht'_mem])
          have hlt3' : t'.1 < N ∧ t'.2.1 < N ∧ t'.2.2 < N := ⟨by omega, by omega, ht'.2.2⟩
          have hf'_eq : f t' = some ({⟨t'.1, hlt3'.1⟩, ⟨t'.2.1, hlt3'.2.1⟩, ⟨t'.2.2, hlt3'.2.2⟩} : Finset (Fin N)) := by
            rcases t' with ⟨a', b', c'⟩; simp [f, hlt3'.1, hlt3'.2.1, hlt3'.2.2]
          rw [hf'_eq] at ht'_eq
          have hset := Option.some.inj ht'_eq
          have hnat_set : ({t'.1, t'.2.1, t'.2.2} : Finset ℕ) = {t.1, t.2.1, t.2.2} := by
            have := congrArg (Finset.image Fin.val) hset
            simpa [Finset.image_insert] using this
          have hord_eq : t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ t'.2.2 = t.2.2 := by
            have hm : ∀ x, x ∈ ({t'.1, t'.2.1, t'.2.2} : Finset ℕ) ↔ x ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ) :=
              fun x => by rw [hnat_set]
            have h1 := (hm t'.1).mp (by simp); have h1' := (hm t.1).mpr (by simp)
            have h3 := (hm t'.2.2).mp (by simp); have h3' := (hm t.2.2).mpr (by simp)
            have h2 := (hm t'.2.1).mp (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h1' h3 h3' h2
            have he1 : t'.1 = t.1 := by
              have : t.1 ≤ t'.1 := by rcases h1 with h | h | h <;> omega
              have : t'.1 ≤ t.1 := by rcases h1' with h | h | h <;> omega
              omega
            have he3 : t'.2.2 = t.2.2 := by
              have : t'.2.2 ≤ t.2.2 := by rcases h3 with h | h | h <;> omega
              have : t.2.2 ≤ t'.2.2 := by rcases h3' with h | h | h <;> omega
              omega
            have he2 : t'.2.1 = t.2.1 := by rcases h2 with h | h | h <;> omega
            exact ⟨he1, he2, he3⟩
          apply hnd.1
          rw [List.mem_map]
          exact ⟨t', ht'_mem, by rw [hord_eq.1, hord_eq.2.1, hord_eq.2.2]⟩
      exact hsub triples htrip_bounds hM_nodup
    unfold goodSets
    change (triples.filterMap f).toFinset.card = M
    rw [List.toFinset_card_of_nodup hnodup, hflen, hM_len]
  -- Step 3: Exact equality of equilateral 3-subsets with goodSets.image (Finset.image P)
  unfold numEquilateral
  rw [hcross]
  have hImgInj : Function.Injective (Finset.image P) := by
    intro A B h; ext x
    have hx := congrArg (P x ∈ ·) h
    simpa [Finset.mem_image, hinj.eq_iff] using hx
  suffices hbij : ((((Finset.univ : Finset (Fin N)).image P).powersetCard 3).filter fun s =>
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → sqDist x y = r) =
      goodSets.image (Finset.image P) by
    rw [hbij, Finset.card_image_of_injective _ hImgInj, hgood_card]
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hEq⟩
    obtain ⟨A, _, rfl⟩ : ∃ A : Finset (Fin N), A ⊆ Finset.univ ∧ A.image P = s :=
      Finset.subset_image_iff.mp hsub
    have hAcard : A.card = 3 := by rwa [Finset.card_image_of_injective A hinj] at hcard
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hAcard
    have hord : ∃ a b c : Fin N, a < b ∧ b < c ∧ ({i, j, k} : Finset (Fin N)) = {a, b, c} := by
      have hperm : ∀ x y z : Fin N, ({x, y, z} : Finset (Fin N)) = {x, z, y} := by
        intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      have hswap : ∀ x y z : Fin N, ({x, y, z} : Finset (Fin N)) = {y, x, z} := by
        intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
      · exact ⟨i, j, k, h1, h2, rfl⟩
      · omega
      · exact ⟨i, k, j, h3, h2, hperm i j k⟩
      · exact ⟨k, i, j, h3, h1, by rw [hperm i j k, hswap i k j]⟩
      · exact ⟨j, i, k, h1, h3, hswap i j k⟩
      · exact ⟨j, k, i, h2, h3, by rw [hswap i j k, hperm j i k]⟩
      · omega
      · exact ⟨k, j, i, h2, h1, by rw [hswap i j k, hperm j i k, hswap j k i]⟩
    obtain ⟨a, b, c, hab, hbc, hAeq⟩ := hord
    rw [hAeq] at hEq ⊢
    refine ⟨{a, b, c}, ?_, rfl⟩
    have hImg : ({a, b, c} : Finset (Fin N)).image P = {P a, P b, P c} := by
      simp [Finset.image_insert]
    rw [hImg] at hEq
    have hE : IsEquil (P a) (P b) (P c) :=
      (isEquil_card3_iff (fun h => ne_of_lt hab (hinj h))
        (fun h => ne_of_lt hbc (hinj h)) (fun h => ne_of_lt (lt_trans hab hbc) (hinj h))).mp hEq
    obtain ⟨_, hthird⟩ := (isEquil_iff_third (P a) (P b) (P c)).mp hE
    -- Reduce to ZMod Q6 via Z6.toReal_injective and use checkAllMod_spec!
    have h2i : (2 : ZMod Q6) * (INV2_6 : ZMod Q6) = 1 := by simpa using sp_consts.1
    have h2s : (2 : ZMod Q6) * (HS3_6 : ZMod Q6) = S3_6 := by simpa using sp_consts.2.1
    have hmod_lt : ∀ n : ℕ, n % Q6 < Q6 := fun n => Nat.mod_lt n (by decide)
    have hcast_mod : ∀ n : ℕ, ((n % Q6 : ℕ) : ZMod Q6) = (n : ZMod Q6) := fun n => ZMod.natCast_mod n Q6
    have hcast_sub : ∀ u v : ℕ, v < Q6 → (((u + Q6 - v) % Q6 : ℕ) : ZMod Q6) = (u : ZMod Q6) - (v : ZMod Q6) := by
      intro u v hv; rw [hcast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have hnat_eq : ∀ u v : ℕ, u < Q6 → v < Q6 → ((u : ZMod Q6) = (v : ZMod Q6)) → u = v := by
      intro u v hu hv h; have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at this
    set xa := (ptsMod[a.val]'(by omega)).1; set ya := (ptsMod[a.val]'(by omega)).2
    set xb := (ptsMod[b.val]'(by omega)).1; set yb := (ptsMod[b.val]'(by omega)).2
    set xc := (ptsMod[c.val]'(by omega)).1; set yc := (ptsMod[c.val]'(by omega)).2
    have ⟨hax_e, hay_e⟩ := hpmod_eq a
    have ⟨hbx_e, hby_e⟩ := hpmod_eq b
    have ⟨hcx_e, hcy_e⟩ := hpmod_eq c
    have hxa_lt : xa < Q6 := by dsimp [xa]; rw [hax_e]; exact ZMod.val_lt _
    have hya_lt : ya < Q6 := by dsimp [ya]; rw [hay_e]; exact ZMod.val_lt _
    have hxc_lt : xc < Q6 := by dsimp [xc]; rw [hcx_e]; exact ZMod.val_lt _
    have hyc_lt : yc < Q6 := by dsimp [yc]; rw [hcy_e]; exact ZMod.val_lt _
    have hxa_c : (xa : ZMod Q6) = Z6.toZMod (pts12[a.val]'(by omega)).1 := by dsimp [xa]; rw [hax_e, ZMod.natCast_zmod_val]
    have hya_c : (ya : ZMod Q6) = Z6.toZMod (pts12[a.val]'(by omega)).2 := by dsimp [ya]; rw [hay_e, ZMod.natCast_zmod_val]
    have hxb_c : (xb : ZMod Q6) = Z6.toZMod (pts12[b.val]'(by omega)).1 := by dsimp [xb]; rw [hbx_e, ZMod.natCast_zmod_val]
    have hyb_c : (yb : ZMod Q6) = Z6.toZMod (pts12[b.val]'(by omega)).2 := by dsimp [yb]; rw [hby_e, ZMod.natCast_zmod_val]
    have hxc_c : (xc : ZMod Q6) = Z6.toZMod (pts12[c.val]'(by omega)).1 := by dsimp [xc]; rw [hcx_e, ZMod.natCast_zmod_val]
    have hyc_c : (yc : ZMod Q6) = Z6.toZMod (pts12[c.val]'(by omega)).2 := by dsimp [yc]; rw [hcy_e, ZMod.natCast_zmod_val]
    have hall_ab := checkAllMod_spec Q6 INV2_6 HS3_6 bst eqSet ptsMod 0 hall a.val b.val (by omega) (by omega) hab
    have hhit_c := checkHit_spec bst ptsMod 0 hhit c.val (by omega)
    simp only [Nat.zero_add] at hall_ab hhit_c
    have hmem_set : eqSet.mem (sort3 a.val b.val c.val) = true := by
      rcases hthird with hpl | hmn
      · have hfst := congrArg Prod.fst hpl; have hsnd := congrArg Prod.snd hpl
        dsimp [P, thirdPlusR, Z6.toReal] at hfst hsnd
        have hrx : Z6.toReal (Z6.sub (Z6.mul (Z6.ofInt 2) (pts12[c.val]'(by omega)).1)
            (Z6.sub (Z6.add (pts12[a.val]'(by omega)).1 (pts12[b.val]'(by omega)).1)
              (Z6.mul Z6.sqrt3 (Z6.sub (pts12[b.val]'(by omega)).2 (pts12[a.val]'(by omega)).2)))) = 0 := by
          simp only [Z6.toReal, Z6.eval_sub, Z6.eval_add, Z6.eval_mul alphaR_poly, Z6.eval_ofInt]
          have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
          rw [hs3]; push_cast; linarith
        have hry : Z6.toReal (Z6.sub (Z6.mul (Z6.ofInt 2) (pts12[c.val]'(by omega)).2)
            (Z6.add (Z6.add (pts12[a.val]'(by omega)).2 (pts12[b.val]'(by omega)).2)
              (Z6.mul Z6.sqrt3 (Z6.sub (pts12[b.val]'(by omega)).1 (pts12[a.val]'(by omega)).1)))) = 0 := by
          simp only [Z6.toReal, Z6.eval_sub, Z6.eval_add, Z6.eval_mul alphaR_poly, Z6.eval_ofInt]
          have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
          rw [hs3]; push_cast; linarith
        have hmx := congrArg Z6.toZMod (Z6.toReal_injective _ hrx)
        have hmy := congrArg Z6.toZMod (Z6.toReal_injective _ hry)
        simp only [Z6.toZMod, Z6.eval_sub, Z6.eval_add, Z6.eval_mul C0_6_poly, Z6.eval_ofInt, Z6.eval_zero] at hmx hmy
        have hs3m : Z6.eval C0_6 Z6.sqrt3 = S3_6 := Z6.toZMod_sqrt3
        rw [hs3m] at hmx hmy
        change (2 : ZMod Q6) * Z6.toZMod (pts12[c.val]'(by omega)).1 -
          ((Z6.toZMod (pts12[a.val]'(by omega)).1 + Z6.toZMod (pts12[b.val]'(by omega)).1) -
            S3_6 * (Z6.toZMod (pts12[b.val]'(by omega)).2 - Z6.toZMod (pts12[a.val]'(by omega)).2)) = 0 at hmx
        change (2 : ZMod Q6) * Z6.toZMod (pts12[c.val]'(by omega)).2 -
          ((Z6.toZMod (pts12[a.val]'(by omega)).2 + Z6.toZMod (pts12[b.val]'(by omega)).2) +
            S3_6 * (Z6.toZMod (pts12[b.val]'(by omega)).1 - Z6.toZMod (pts12[a.val]'(by omega)).1)) = 0 at hmy
        simp only [← hxa_c, ← hya_c, ← hxb_c, ← hyb_c, ← hxc_c, ← hyc_c] at hmx hmy
        have hcx : (((((xa + xb) * INV2_6) % Q6 + Q6 - (((yb + Q6 - ya) % Q6 * HS3_6) % Q6)) % Q6 : ℕ) : ZMod Q6) = (xc : ZMod Q6) := by
          rw [hcast_sub _ _ (hmod_lt _), hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hya_lt]
          linear_combination -(INV2_6 : ZMod Q6) * hmx + (xc : ZMod Q6) * h2i -
            ((yb : ZMod Q6) - (ya : ZMod Q6)) * (INV2_6 : ZMod Q6) * h2s +
            ((yb : ZMod Q6) - (ya : ZMod Q6)) * (HS3_6 : ZMod Q6) * h2i
        have hcy : (((((ya + yb) * INV2_6) % Q6 + (((xb + Q6 - xa) % Q6 * HS3_6) % Q6)) % Q6 : ℕ) : ZMod Q6) = (yc : ZMod Q6) := by
          rw [hcast_mod, Nat.cast_add, hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hxa_lt]
          linear_combination -(INV2_6 : ZMod Q6) * hmy + (yc : ZMod Q6) * h2i +
            ((xb : ZMod Q6) - (xa : ZMod Q6)) * (INV2_6 : ZMod Q6) * h2s -
            ((xb : ZMod Q6) - (xa : ZMod Q6)) * (HS3_6 : ZMod Q6) * h2i
        have h1 := hnat_eq _ _ (hmod_lt _) hxc_lt hcx
        have h2 := hnat_eq _ _ (hmod_lt _) hyc_lt hcy
        exact hall_ab.1 c.val (by rwa [h1, h2])
      · have hfst := congrArg Prod.fst hmn; have hsnd := congrArg Prod.snd hmn
        dsimp [P, thirdMinusR, Z6.toReal] at hfst hsnd
        have hrx : Z6.toReal (Z6.sub (Z6.mul (Z6.ofInt 2) (pts12[c.val]'(by omega)).1)
            (Z6.add (Z6.add (pts12[a.val]'(by omega)).1 (pts12[b.val]'(by omega)).1)
              (Z6.mul Z6.sqrt3 (Z6.sub (pts12[b.val]'(by omega)).2 (pts12[a.val]'(by omega)).2)))) = 0 := by
          simp only [Z6.toReal, Z6.eval_sub, Z6.eval_add, Z6.eval_mul alphaR_poly, Z6.eval_ofInt]
          have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
          rw [hs3]; push_cast; linarith
        have hry : Z6.toReal (Z6.sub (Z6.mul (Z6.ofInt 2) (pts12[c.val]'(by omega)).2)
            (Z6.sub (Z6.add (pts12[a.val]'(by omega)).2 (pts12[b.val]'(by omega)).2)
              (Z6.mul Z6.sqrt3 (Z6.sub (pts12[b.val]'(by omega)).1 (pts12[a.val]'(by omega)).1)))) = 0 := by
          simp only [Z6.toReal, Z6.eval_sub, Z6.eval_add, Z6.eval_mul alphaR_poly, Z6.eval_ofInt]
          have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
          rw [hs3]; push_cast; linarith
        have hmx := congrArg Z6.toZMod (Z6.toReal_injective _ hrx)
        have hmy := congrArg Z6.toZMod (Z6.toReal_injective _ hry)
        simp only [Z6.toZMod, Z6.eval_sub, Z6.eval_add, Z6.eval_mul C0_6_poly, Z6.eval_ofInt, Z6.eval_zero] at hmx hmy
        have hs3m : Z6.eval C0_6 Z6.sqrt3 = S3_6 := Z6.toZMod_sqrt3
        rw [hs3m] at hmx hmy
        change (2 : ZMod Q6) * Z6.toZMod (pts12[c.val]'(by omega)).1 -
          ((Z6.toZMod (pts12[a.val]'(by omega)).1 + Z6.toZMod (pts12[b.val]'(by omega)).1) +
            S3_6 * (Z6.toZMod (pts12[b.val]'(by omega)).2 - Z6.toZMod (pts12[a.val]'(by omega)).2)) = 0 at hmx
        change (2 : ZMod Q6) * Z6.toZMod (pts12[c.val]'(by omega)).2 -
          ((Z6.toZMod (pts12[a.val]'(by omega)).2 + Z6.toZMod (pts12[b.val]'(by omega)).2) -
            S3_6 * (Z6.toZMod (pts12[b.val]'(by omega)).1 - Z6.toZMod (pts12[a.val]'(by omega)).1)) = 0 at hmy
        simp only [← hxa_c, ← hya_c, ← hxb_c, ← hyb_c, ← hxc_c, ← hyc_c] at hmx hmy
        have hcx : (((((xa + xb) * INV2_6) % Q6 + (((yb + Q6 - ya) % Q6 * HS3_6) % Q6)) % Q6 : ℕ) : ZMod Q6) = (xc : ZMod Q6) := by
          rw [hcast_mod, Nat.cast_add, hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hya_lt]
          linear_combination -(INV2_6 : ZMod Q6) * hmx + (xc : ZMod Q6) * h2i +
            ((yb : ZMod Q6) - (ya : ZMod Q6)) * (INV2_6 : ZMod Q6) * h2s -
            ((yb : ZMod Q6) - (ya : ZMod Q6)) * (HS3_6 : ZMod Q6) * h2i
        have hcy : (((((ya + yb) * INV2_6) % Q6 + Q6 - (((xb + Q6 - xa) % Q6 * HS3_6) % Q6)) % Q6 : ℕ) : ZMod Q6) = (yc : ZMod Q6) := by
          rw [hcast_sub _ _ (hmod_lt _), hcast_mod, hcast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hcast_sub _ _ hxa_lt]
          linear_combination -(INV2_6 : ZMod Q6) * hmy + (yc : ZMod Q6) * h2i -
            ((xb : ZMod Q6) - (xa : ZMod Q6)) * (INV2_6 : ZMod Q6) * h2s +
            ((xb : ZMod Q6) - (xa : ZMod Q6)) * (HS3_6 : ZMod Q6) * h2i
        have h1 := hnat_eq _ _ (hmod_lt _) hxc_lt hcx
        have h2 := hnat_eq _ _ (hmod_lt _) hyc_lt hcy
        exact hall_ab.2 c.val (by rwa [h1, h2])
    have hk_mem : sort3 a.val b.val c.val ∈ specialTripleKeys triples := by
      rw [← heqsub]; exact NSet.mem_toListAux hmem_set
    unfold specialTripleKeys at hk_mem
    rw [List.mem_map] at hk_mem
    rcases hk_mem with ⟨⟨a', b', c'⟩, ht'_mem, ht'_k⟩
    have ht' := htrip_bounds (a', b', c') ht'_mem
    dsimp only at ht'
    have ha'_lt : a' < N := by omega
    have hb'_lt : b' < N := by omega
    have hc'_lt : c' < N := ht'.2.2
    have hnat_eq_set := sort3_nat_eq_iff (by omega : a' < 128) (by omega : b' < 128) (by omega : c' < 128)
      (by omega : a.val < 128) (by omega : b.val < 128) (by omega : c.val < 128) ht'_k
    have hfin_eq : ({⟨a', ha'_lt⟩, ⟨b', hb'_lt⟩, ⟨c', hc'_lt⟩} : Finset (Fin N)) = {a, b, c} := by
      ext x
      have hx := congrArg (x.val ∈ ·) hnat_eq_set
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simpa [Fin.ext_iff] using hx
    rw [← hfin_eq]
    unfold goodSets
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨(a', b', c'), ht'_mem, by simp [ha'_lt, hb'_lt, hc'_lt]⟩
  · rintro ⟨A, hA, rfl⟩
    unfold goodSets at hA
    rw [List.mem_toFinset, List.mem_filterMap] at hA
    rcases hA with ⟨⟨a, b, c⟩, ht_mem, ht_eq⟩
    have ht := htrip_bounds (a, b, c) ht_mem
    dsimp only at ht ht_eq
    have hlt3 : a < N ∧ b < N ∧ c < N := ⟨by omega, by omega, ht.2.2⟩
    rw [dif_pos hlt3] at ht_eq
    have hAeq : ({⟨a, hlt3.1⟩, ⟨b, hlt3.2.1⟩, ⟨c, hlt3.2.2⟩} : Finset (Fin N)) = A := Option.some.inj ht_eq
    subst hAeq
    have hab : (⟨a, hlt3.1⟩ : Fin N) ≠ ⟨b, hlt3.2.1⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hbc : (⟨b, hlt3.2.1⟩ : Fin N) ≠ ⟨c, hlt3.2.2⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hac : (⟨a, hlt3.1⟩ : Fin N) ≠ ⟨c, hlt3.2.2⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hcard3 : ({⟨a, hlt3.1⟩, ⟨b, hlt3.2.1⟩, ⟨c, hlt3.2.2⟩} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    refine ⟨⟨Finset.image_subset_image (Finset.subset_univ _),
             by rw [Finset.card_image_of_injective _ hinj, hcard3]⟩, ?_⟩
    have hImg : ({⟨a, hlt3.1⟩, ⟨b, hlt3.2.1⟩, ⟨c, hlt3.2.2⟩} : Finset (Fin N)).image P =
        {P ⟨a, hlt3.1⟩, P ⟨b, hlt3.2.1⟩, P ⟨c, hlt3.2.2⟩} := by
      simp [Finset.image_insert]
    rw [hImg]
    exact (isEquil_card3_iff (fun h => hab (hinj h)) (fun h => hbc (hinj h)) (fun h => hac (hinj h))).mpr
      (htrip_equil a b c ht_mem hlt3.1 hlt3.2.1 hlt3.2.2)

def sp1Pts12 : List (Z6 × Z6) := [
  (⟨-18, 0, 30, 0, -6, 0⟩, ⟨0, 24, 0, -6, 0, 0⟩),
  (⟨36, 0, -30, 0, 6, 0⟩, ⟨0, -150, 0, 132, 0, -24⟩),
  (⟨18, 0, -24, 0, 6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨0, 0, 6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨0, 0, 3, 0, 0, 0⟩, ⟨0, -12, 0, 15, 0, -3⟩),
  (⟨18, 0, -48, 0, 12, 0⟩, ⟨0, 30, 0, -54, 0, 12⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, 30, 0, -54, 0, 12⟩),
  (⟨18, 0, -18, 0, 4, 0⟩, ⟨0, 18, 0, -12, 0, 2⟩),
  (⟨24, 0, -24, 0, 6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨-12, 0, 6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨6, 0, -6, 0, 2, 0⟩, ⟨0, 12, 0, -18, 0, 4⟩),
  (⟨0, 0, 12, 0, -3, 0⟩, ⟨0, 15, 0, -15, 0, 3⟩),
  (⟨0, 0, 24, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨18, 0, -6, 0, 0, 0⟩, ⟨0, 42, 0, -36, 0, 6⟩),
  (⟨-54, 0, 60, 0, -12, 0⟩, ⟨0, -78, 0, 66, 0, -12⟩),
  (⟨-18, 0, 30, 0, -6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨0, 0, 6, 0, 0, 0⟩, ⟨0, 12, 0, -18, 0, 6⟩),
  (⟨24, 0, -6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨18, 0, -12, 0, 2, 0⟩, ⟨0, -12, 0, 12, 0, -2⟩),
  (⟨24, 0, -30, 0, 6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨6, 0, 6, 0, -2, 0⟩, ⟨0, -12, 0, 18, 0, -4⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, -6, 0, 6, 0, 0⟩),
  (⟨18, 0, -6, 0, 0, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨18, 0, -12, 0, 0, 0⟩, ⟨0, -6, 0, 6, 0, 0⟩),
  (⟨18, 0, -15, 0, 3, 0⟩, ⟨0, -3, 0, 0, 0, 0⟩),
  (⟨0, 0, 24, 0, -6, 0⟩, ⟨0, 30, 0, -78, 0, 18⟩),
  (⟨18, 0, -24, 0, 6, 0⟩, ⟨0, -12, 0, 24, 0, -6⟩),
  (⟨36, 0, -30, 0, 6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-12, 0, 24, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, -78, 0, 66, 0, -12⟩),
  (⟨-6, 0, 18, 0, -4, 0⟩, ⟨0, -18, 0, 12, 0, -2⟩),
  (⟨-12, 0, 30, 0, -6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-6, 0, 12, 0, -2, 0⟩, ⟨0, 12, 0, -12, 0, 2⟩),
  (⟨-18, 0, 18, 0, -3, 0⟩, ⟨0, 63, 0, -51, 0, 9⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -63, 0, 63, 0, -12⟩),
  (⟨-18, 0, 54, 0, -12, 0⟩, ⟨0, -54, 0, 84, 0, -18⟩),
  (⟨18, 0, -36, 0, 9, 0⟩, ⟨0, -9, 0, -9, 0, 3⟩),
  (⟨9, 0, -18, 0, 6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩),
  (⟨9, 0, -12, 0, 3, 0⟩, ⟨0, 0, 0, 12, 0, -3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 45, 0, -81, 0, 18⟩),
  (⟨36, 0, -30, 0, 6, 0⟩, ⟨0, 54, 0, -60, 0, 12⟩),
  (⟨-63, 0, 54, 0, -9, 0⟩, ⟨0, -72, 0, 54, 0, -9⟩),
  (⟨-9, 0, 6, 0, 0, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨0, 0, 9, 0, -3, 0⟩, ⟨0, 9, 0, -6, 0, 0⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 27, 0, -27, 0, 6⟩),
  (⟨54, 0, -36, 0, 6, 0⟩, ⟨0, 108, 0, -96, 0, 18⟩),
  (⟨-36, 0, 45, 0, -9, 0⟩, ⟨0, -45, 0, 36, 0, -6⟩),
  (⟨-27, 0, 54, 0, -12, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨9, 0, -3, 0, 0, 0⟩, ⟨0, -9, 0, 12, 0, -3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -9, 0, 9, 0, 0⟩),
  (⟨0, 0, 24, 0, -6, 0⟩, ⟨0, -18, 0, 30, 0, -6⟩),
  (⟨45, 0, -81, 0, 18, 0⟩, ⟨0, 9, 0, -36, 0, 9⟩),
  (⟨27, 0, -30, 0, 6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨18, 0, -27, 0, 6, 0⟩, ⟨0, -18, 0, 39, 0, -9⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 9, 0, -27, 0, 6⟩),
  (⟨18, 0, -18, 0, 6, 0⟩, ⟨0, 0, 0, -6, 0, 0⟩),
  (⟨18, 0, -9, 0, 0, 0⟩, ⟨0, 0, 0, -9, 0, 3⟩),
  (⟨45, 0, -36, 0, 6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨-9, 0, 15, 0, -3, 0⟩, ⟨0, 36, 0, -33, 0, 6⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -117, 0, 99, 0, -18⟩),
  (⟨0, 0, 6, 0, 0, 0⟩, ⟨0, -36, 0, 30, 0, -6⟩),
  (⟨-9, 0, 27, 0, -9, 0⟩, ⟨0, -18, 0, 9, 0, 0⟩),
  (⟨-9, 0, 24, 0, -6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨-6, 0, 15, 0, -3, 0⟩, ⟨0, 27, 0, -30, 0, 6⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 15, 0, -27, 0, 6⟩),
  (⟨12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩),
  (⟨18, 0, -9, 0, 3, 0⟩, ⟨0, -3, 0, 0, 0, 0⟩),
  (⟨21, 0, -6, 0, 0, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨54, 0, -36, 0, 6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨21, 0, -15, 0, 3, 0⟩, ⟨0, -36, 0, 33, 0, -6⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 39, 0, -33, 0, 6⟩),
  (⟨9, 0, 9, 0, -3, 0⟩, ⟨0, -6, 0, 3, 0, 0⟩),
  (⟨3, 0, 24, 0, -6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨36, 0, -54, 0, 12, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨12, 0, -3, 0, 0, 0⟩, ⟨0, -18, 0, 15, 0, -3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -39, 0, 33, 0, -6⟩),
  (⟨0, 0, 27, 0, -6, 0⟩, ⟨0, -12, 0, 15, 0, -3⟩),
  (⟨21, 0, -24, 0, 6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨18, 0, -18, 0, 6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨3, 0, 12, 0, -3, 0⟩, ⟨0, 0, 0, -12, 0, 3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -15, 0, 27, 0, -6⟩),
  (⟨-9, 0, 18, 0, -3, 0⟩, ⟨0, -24, 0, 18, 0, -3⟩),
  (⟨3, 0, 6, 0, 0, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨0, 0, 18, 0, -6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨12, 0, -12, 0, 3, 0⟩, ⟨0, -9, 0, 15, 0, -3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, -3, 0, 3, 0, 0⟩),
  (⟨36, 0, -18, 0, 3, 0⟩, ⟨0, 15, 0, -15, 0, 3⟩),
  (⟨-15, 0, 30, 0, -6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨-18, 0, 54, 0, -12, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨3, 0, 3, 0, 0, 0⟩, ⟨0, 9, 0, -12, 0, 3⟩),
  (⟨9, 0, 0, 0, 0, 0⟩, ⟨0, 3, 0, -3, 0, 0⟩),
  (⟨27, 0, -27, 0, 6, 0⟩, ⟨0, 3, 0, -12, 0, 3⟩),
  (⟨39, 0, -30, 0, 6, 0⟩, ⟨0, -9, 0, 3, 0, 0⟩),
  (⟨-36, 0, 36, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩)
]

def sp1PtsMod : List (Nat × Nat) := [
  (801457, 164295), (198642, 403311), (85073, 113022), (886530, 277317), (443265, 638699), (170128, 658519), (6, 658519), (427932, 88115), (85079, 100050), (886518, 277317), (657228, 11935), (457513, 50025), (915026, 100050), (113569, 509692), (602815, 12972), (801457, 590439), (886530, 658214), (113575, 277317), (770791, 289252), (198630, 622714), (342865, 988146), (6, 967806), (113569, 935836), (227120, 967806), (99321, 311357), (915026, 216907), (85073, 686959), (198642, 622714), (915014, 100050), (6, 12972), (572161, 911966), (801463, 622714), (229302, 710829), (343944, 937084), (9, 283803), (716402, 618879), (627641, 885811), (971594, 106536), (0, 0), (542577, 220806), (9, 487738), (198642, 822814), (31742, 169533), (886521, 106536), (14248, 720999), (9, 583953), (312211, 87078), (702136, 801746), (716393, 106536), (556825, 154796), (9, 451628), (915026, 654684), (925577, 403673), (198633, 106536), (641889, 702944), (9, 451933), (971603, 654989), (670385, 951821), (312202, 106536), (900769, 304871), (9, 19458), (886530, 522664), (42735, 385618), (915017, 106536), (900772, 411407), (9, 829300), (12, 0), (985851, 311357), (113572, 106536), (312211, 113022), (99324, 695210), (9, 993595), (14257, 795260), (915029, 106536), (283697, 277317), (556828, 261332), (9, 6486), (358210, 638699), (85076, 106536), (971603, 590439), (457516, 779275), (9, 170781), (343953, 56511), (886533, 106536), (28496, 622714), (542580, 327342), (9, 483903), (656155, 50025), (801460, 106536), (716402, 935836), (443268, 845285), (9, 516178), (641898, 467918), (198645, 106536), (687888, 100050)
]

def sp1Map108 : List (Option Nat) := [
  some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, none, some 9, some 10, some 11, some 12, some 13, some 14, some 15, some 16, some 17, some 18, some 19, some 20, some 21, none, some 22, some 23, some 24, some 25, some 26, some 27, some 28, none, some 29, some 30, some 31, some 32, some 33, some 34, some 35, some 36, some 37, some 38, some 39, some 40, some 41, some 42, some 43, some 38, some 44, some 45, some 46, some 47, some 48, some 38, some 49, some 50, some 51, some 52, some 53, some 38, some 54, some 55, some 56, some 57, some 58, some 38, some 59, some 60, some 61, some 62, some 63, some 38, some 64, some 65, some 66, some 67, some 68, some 69, some 70, some 71, some 66, some 72, some 73, some 74, some 75, some 76, some 66, some 77, some 78, some 79, some 80, some 81, some 66, some 82, some 83, some 84, some 85, some 86, some 66, some 87, some 88, some 89, some 90, some 91, some 66, some 92, some 93, some 94
]

def sp1Triples : List (Nat × Nat × Nat) := [
  (0, 9, 66), (0, 12, 38), (0, 13, 26), (0, 39, 71), (0, 41, 74), (1, 14, 27), (2, 9, 66), (2, 15, 22), (2, 27, 38), (2, 41, 94), (2, 43, 92), (3, 12, 27), (3, 15, 38), (3, 16, 23), (3, 26, 38), (4, 11, 24), (4, 39, 81), (4, 43, 82), (5, 12, 25), (6, 19, 31), (6, 66, 89), (7, 10, 66), (7, 17, 30), (7, 18, 38), (7, 20, 32), (8, 17, 31), (8, 18, 32), (8, 21, 28), (8, 64, 86), (9, 17, 29), (9, 19, 28), (10, 18, 30), (10, 20, 31), (10, 32, 38), (11, 59, 71), (11, 63, 72), (12, 22, 38), (13, 27, 38), (13, 28, 66), (13, 59, 91), (13, 61, 94), (15, 28, 66), (15, 61, 84), (15, 63, 82), (17, 76, 85), (18, 20, 66), (19, 22, 66), (19, 26, 66), (20, 30, 38), (21, 66, 79), (22, 51, 74), (22, 53, 72), (24, 49, 91), (24, 53, 92), (26, 49, 81), (26, 51, 84), (29, 66, 69), (30, 32, 66), (31, 65, 75), (33, 46, 58), (34, 38, 47), (35, 48, 54), (35, 74, 89), (36, 38, 55), (36, 74, 76), (37, 44, 56), (38, 40, 52), (38, 42, 60), (38, 45, 57), (38, 50, 62), (39, 51, 63), (40, 89, 92), (41, 53, 59), (43, 49, 61), (46, 69, 94), (47, 86, 94), (50, 72, 79), (56, 79, 84), (57, 65, 84), (60, 69, 82), (64, 66, 88), (65, 77, 89), (66, 68, 75), (66, 70, 93), (66, 73, 80), (66, 78, 85), (66, 83, 90), (67, 79, 86), (69, 76, 87), (71, 82, 94), (72, 84, 91), (74, 81, 92)
]

def sp1BST : BST := (.node 343953 56511 82 (.node 85073 686959 26 (.node 9 487738 40 (.node 9 19458 60 (.node 6 658519 6 (.node 6 12972 29 (.node 0 0 38 BST.leaf BST.leaf) BST.leaf) (.node 9 6486 76 (.node 6 967806 21 BST.leaf BST.leaf) BST.leaf)) (.node 9 451628 50 (.node 9 283803 34 (.node 9 170781 81 BST.leaf BST.leaf) BST.leaf) (.node 9 483903 86 (.node 9 451933 55 BST.leaf BST.leaf) BST.leaf))) (.node 14248 720999 44 (.node 9 829300 65 (.node 9 583953 45 (.node 9 516178 91 BST.leaf BST.leaf) BST.leaf) (.node 12 0 66 (.node 9 993595 71 BST.leaf BST.leaf) BST.leaf)) (.node 31742 169533 42 (.node 28496 622714 84 (.node 14257 795260 72 BST.leaf BST.leaf) BST.leaf) (.node 85073 113022 2 (.node 42735 385618 62 BST.leaf BST.leaf) BST.leaf)))) (.node 198642 403311 1 (.node 113569 935836 22 (.node 99321 311357 24 (.node 85079 100050 8 (.node 85076 106536 78 BST.leaf BST.leaf) BST.leaf) (.node 113569 509692 13 (.node 99324 695210 70 BST.leaf BST.leaf) BST.leaf)) (.node 170128 658519 5 (.node 113575 277317 17 (.node 113572 106536 68 BST.leaf BST.leaf) BST.leaf) (.node 198633 106536 53 (.node 198630 622714 19 BST.leaf BST.leaf) BST.leaf))) (.node 283697 277317 74 (.node 198645 106536 93 (.node 198642 822814 41 (.node 198642 622714 27 BST.leaf BST.leaf) BST.leaf) (.node 229302 710829 32 (.node 227120 967806 23 BST.leaf BST.leaf) BST.leaf)) (.node 312211 113022 69 (.node 312211 87078 46 (.node 312202 106536 58 BST.leaf BST.leaf) BST.leaf) (.node 343944 937084 33 (.node 342865 988146 20 BST.leaf BST.leaf) BST.leaf))))) (.node 770791 289252 18 (.node 602815 12972 14 (.node 457516 779275 80 (.node 443265 638699 4 (.node 427932 88115 7 (.node 358210 638699 77 BST.leaf BST.leaf) BST.leaf) (.node 457513 50025 11 (.node 443268 845285 90 BST.leaf BST.leaf) BST.leaf)) (.node 556825 154796 49 (.node 542580 327342 85 (.node 542577 220806 39 BST.leaf BST.leaf) BST.leaf) (.node 572161 911966 30 (.node 556828 261332 75 BST.leaf BST.leaf) BST.leaf))) (.node 670385 951821 57 (.node 641898 467918 92 (.node 641889 702944 54 (.node 627641 885811 36 BST.leaf BST.leaf) BST.leaf) (.node 657228 11935 10 (.node 656155 50025 87 BST.leaf BST.leaf) BST.leaf)) (.node 716393 106536 48 (.node 702136 801746 47 (.node 687888 100050 94 BST.leaf BST.leaf) BST.leaf) (.node 716402 935836 89 (.node 716402 618879 35 BST.leaf BST.leaf) BST.leaf)))) (.node 900772 411407 64 (.node 886521 106536 43 (.node 801460 106536 88 (.node 801457 590439 15 (.node 801457 164295 0 BST.leaf BST.leaf) BST.leaf) (.node 886518 277317 9 (.node 801463 622714 31 BST.leaf BST.leaf) BST.leaf)) (.node 886530 658214 16 (.node 886530 522664 61 (.node 886530 277317 3 BST.leaf BST.leaf) BST.leaf) (.node 900769 304871 59 (.node 886533 106536 83 BST.leaf BST.leaf) BST.leaf))) (.node 915029 106536 73 (.node 915026 100050 12 (.node 915017 106536 63 (.node 915014 100050 28 BST.leaf BST.leaf) BST.leaf) (.node 915026 654684 51 (.node 915026 216907 25 BST.leaf BST.leaf) BST.leaf)) (.node 971603 590439 79 (.node 971594 106536 37 (.node 925577 403673 52 BST.leaf BST.leaf) BST.leaf) (.node 985851 311357 67 (.node 971603 654989 56 BST.leaf BST.leaf) BST.leaf))))))

def sp1EqSet : NSet := (.node 314178 (.node 117030 (.node 50715 (.node 18203 (.node 1690 (.node 1574 (.node 1218 NSet.leaf NSet.leaf) NSet.leaf) (.node 5322 (.node 5063 NSet.leaf NSet.leaf) NSet.leaf)) (.node 36262 (.node 34710 (.node 33986 NSet.leaf NSet.leaf) NSet.leaf) (.node 38364 (.node 38110 NSet.leaf NSet.leaf) NSet.leaf))) (.node 71122 (.node 52518 (.node 51223 (.node 51110 NSet.leaf NSet.leaf) NSet.leaf) (.node 70609 (.node 66968 NSet.leaf NSet.leaf) NSet.leaf)) (.node 106841 (.node 100767 (.node 83481 NSet.leaf NSet.leaf) NSet.leaf) (.node 116894 (.node 116034 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 188360 (.node 149661 (.node 133408 (.node 133279 (.node 117280 NSet.leaf NSet.leaf) NSet.leaf) (.node 139350 (.node 133788 NSet.leaf NSet.leaf) NSet.leaf)) (.node 166431 (.node 166174 (.node 149916 NSet.leaf NSet.leaf) NSet.leaf) (.node 187847 (.node 167974 NSet.leaf NSet.leaf) NSet.leaf))) (.node 249410 (.node 216642 (.node 216486 (.node 199462 NSet.leaf NSet.leaf) NSet.leaf) (.node 220894 (.node 220635 NSet.leaf NSet.leaf) NSet.leaf)) (.node 288341 (.node 253906 (.node 253652 NSet.leaf NSet.leaf) NSet.leaf) (.node 297538 NSet.leaf NSet.leaf))))) (.node 629054 (.node 516299 (.node 399579 (.node 352591 (.node 331558 (.node 314690 NSet.leaf NSet.leaf) NSet.leaf) (.node 367304 (.node 367050 NSet.leaf NSet.leaf) NSet.leaf)) (.node 432596 (.node 432337 (.node 400092 NSet.leaf NSet.leaf) NSet.leaf) (.node 495682 (.node 483653 NSet.leaf NSet.leaf) NSet.leaf))) (.node 599372 (.node 579638 (.node 561967 (.node 546618 NSet.leaf NSet.leaf) NSet.leaf) (.node 594743 (.node 583001 NSet.leaf NSet.leaf) NSet.leaf)) (.node 628028 (.node 627764 (.node 611896 NSet.leaf NSet.leaf) NSet.leaf) (.node 628409 NSet.leaf NSet.leaf)))) (.node 1074905 (.node 781150 (.node 678587 (.node 666844 (.node 645567 NSet.leaf NSet.leaf) NSet.leaf) (.node 762590 (.node 710845 NSet.leaf NSet.leaf) NSet.leaf)) (.node 942292 (.node 927700 (.node 828495 NSet.leaf NSet.leaf) NSet.leaf) (.node 1057112 (.node 991954 NSet.leaf NSet.leaf) NSet.leaf))) (.node 1107926 (.node 1090768 (.node 1090397 (.node 1090123 NSet.leaf NSet.leaf) NSet.leaf) (.node 1092058 (.node 1091413 NSet.leaf NSet.leaf) NSet.leaf)) (.node 1190491 (.node 1173854 (.node 1140311 NSet.leaf NSet.leaf) NSet.leaf) (.node 1222876 NSet.leaf NSet.leaf))))))

def sp2Pts12 : List (Z6 × Z6) := [
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, 30, 0, -54, 0, 12⟩),
  (⟨18, 0, -18, 0, 4, 0⟩, ⟨0, 18, 0, -12, 0, 2⟩),
  (⟨24, 0, -24, 0, 6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨-12, 0, 6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨6, 0, -6, 0, 2, 0⟩, ⟨0, 12, 0, -18, 0, 4⟩),
  (⟨-6, 0, 18, 0, -4, 0⟩, ⟨0, 18, 0, -12, 0, 2⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, 78, 0, -66, 0, 12⟩),
  (⟨-12, 0, 24, 0, -6, 0⟩, ⟨0, -30, 0, 30, 0, -6⟩),
  (⟨-6, 0, 12, 0, -2, 0⟩, ⟨0, -12, 0, 12, 0, -2⟩),
  (⟨-12, 0, 30, 0, -6, 0⟩, ⟨0, 6, 0, 0, 0, 0⟩),
  (⟨24, 0, -6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨18, 0, -12, 0, 2, 0⟩, ⟨0, -12, 0, 12, 0, -2⟩),
  (⟨24, 0, -30, 0, 6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨6, 0, 6, 0, -2, 0⟩, ⟨0, -12, 0, 18, 0, -4⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, -6, 0, 6, 0, 0⟩),
  (⟨6, 0, 6, 0, -2, 0⟩, ⟨0, 12, 0, -18, 0, 4⟩),
  (⟨24, 0, -30, 0, 6, 0⟩, ⟨0, 6, 0, 0, 0, 0⟩),
  (⟨18, 0, -12, 0, 2, 0⟩, ⟨0, 12, 0, -12, 0, 2⟩),
  (⟨24, 0, -6, 0, 0, 0⟩, ⟨0, 24, 0, -30, 0, 6⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, 6, 0, -6, 0, 0⟩),
  (⟨-12, 0, 24, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, -78, 0, 66, 0, -12⟩),
  (⟨-6, 0, 18, 0, -4, 0⟩, ⟨0, -18, 0, 12, 0, -2⟩),
  (⟨-12, 0, 30, 0, -6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-6, 0, 12, 0, -2, 0⟩, ⟨0, 12, 0, -12, 0, 2⟩),
  (⟨24, 0, -24, 0, 6, 0⟩, ⟨0, -30, 0, 30, 0, -6⟩),
  (⟨18, 0, -18, 0, 4, 0⟩, ⟨0, -18, 0, 12, 0, -2⟩),
  (⟨6, 0, 0, 0, 0, 0⟩, ⟨0, -30, 0, 54, 0, -12⟩),
  (⟨6, 0, -6, 0, 2, 0⟩, ⟨0, -12, 0, 18, 0, -4⟩),
  (⟨-12, 0, 6, 0, 0, 0⟩, ⟨0, 24, 0, -30, 0, 6⟩),
  (⟨-12, 0, 12, 0, -2, 0⟩, ⟨0, -6, 0, -6, 0, 2⟩),
  (⟨-42, 0, 36, 0, -6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨-6, 0, 6, 0, 0, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨12, 0, -6, 0, 0, 0⟩, ⟨0, 24, 0, -30, 0, 6⟩),
  (⟨-24, 0, 54, 0, -12, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨0, 0, -6, 0, 2, 0⟩, ⟨0, -30, 0, 24, 0, -4⟩),
  (⟨12, 0, -24, 0, 6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨-6, 0, 6, 0, 0, 0⟩, ⟨0, -42, 0, 36, 0, -6⟩),
  (⟨30, 0, -30, 0, 6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨12, 0, -18, 0, 4, 0⟩, ⟨0, 0, 0, -6, 0, 2⟩),
  (⟨-24, 0, 30, 0, -6, 0⟩, ⟨0, 6, 0, 0, 0, 0⟩),
  (⟨30, 0, -54, 0, 12, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨-24, 0, 30, 0, -6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-6, 0, 24, 0, -6, 0⟩, ⟨0, 12, 0, -24, 0, 6⟩),
  (⟨-12, 0, 18, 0, -4, 0⟩, ⟨0, 0, 0, -6, 0, 2⟩),
  (⟨48, 0, -36, 0, 6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨12, 0, -24, 0, 6, 0⟩, ⟨0, -30, 0, 30, 0, -6⟩),
  (⟨-6, 0, 18, 0, -6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨0, 0, 6, 0, -2, 0⟩, ⟨0, -30, 0, 24, 0, -4⟩),
  (⟨-6, 0, 24, 0, -6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨30, 0, -30, 0, 6, 0⟩, ⟨0, -24, 0, 6, 0, 0⟩),
  (⟨12, 0, -18, 0, 6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨12, 0, -6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨12, 0, -12, 0, 2, 0⟩, ⟨0, -6, 0, -6, 0, 2⟩),
  (⟨54, 0, -36, 0, 6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨24, 0, -12, 0, 2, 0⟩, ⟨0, -6, 0, -6, 0, 2⟩),
  (⟨0, 0, 6, 0, 0, 0⟩, ⟨0, 24, 0, -30, 0, 6⟩),
  (⟨18, 0, -6, 0, 0, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨12, 0, 6, 0, -2, 0⟩, ⟨0, -30, 0, 24, 0, -4⟩),
  (⟨36, 0, -54, 0, 12, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨18, 0, -6, 0, 0, 0⟩, ⟨0, -42, 0, 36, 0, -6⟩),
  (⟨0, 0, 24, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨0, 0, 24, 0, -6, 0⟩, ⟨0, -30, 0, 30, 0, -6⟩),
  (⟨18, 0, -24, 0, 6, 0⟩, ⟨0, -48, 0, 36, 0, -6⟩),
  (⟨12, 0, -6, 0, 2, 0⟩, ⟨0, -30, 0, 24, 0, -4⟩),
  (⟨18, 0, -18, 0, 6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨-18, 0, 30, 0, -6, 0⟩, ⟨0, -24, 0, 6, 0, 0⟩),
  (⟨0, 0, 12, 0, -2, 0⟩, ⟨0, -6, 0, -6, 0, 2⟩),
  (⟨0, 0, 6, 0, 0, 0⟩, ⟨0, -24, 0, 30, 0, -6⟩),
  (⟨0, 0, 18, 0, -6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-18, 0, 30, 0, -6, 0⟩, ⟨0, -12, 0, 6, 0, 0⟩),
  (⟨-18, 0, 54, 0, -12, 0⟩, ⟨0, 6, 0, -24, 0, 6⟩),
  (⟨36, 0, -30, 0, 6, 0⟩, ⟨0, 6, 0, 0, 0, 0⟩),
  (⟨0, 0, 18, 0, -4, 0⟩, ⟨0, 0, 0, -6, 0, 2⟩),
  (⟨36, 0, -30, 0, 6, 0⟩, ⟨0, -6, 0, 0, 0, 0⟩),
  (⟨-36, 0, 36, 0, -6, 0⟩, ⟨0, 30, 0, -30, 0, 6⟩),
  (⟨24, 0, -18, 0, 4, 0⟩, ⟨0, 0, 0, -6, 0, 2⟩),
  (⟨18, 0, -24, 0, 6, 0⟩, ⟨0, 12, 0, -24, 0, 6⟩)
]

def sp2PtsMod : List (Nat × Nat) := [
  (6, 658519), (427932, 88115), (85079, 100050), (886518, 277317), (657228, 11935), (572161, 88115), (6, 987109), (915014, 900031), (229302, 289252), (801463, 377367), (113575, 277317), (770791, 289252), (198630, 622714), (342865, 988146), (6, 967806), (342865, 11935), (198630, 377367), (770791, 710829), (113575, 722764), (6, 32275), (915014, 100050), (6, 12972), (572161, 911966), (801463, 622714), (229302, 710829), (85079, 900031), (427932, 911966), (6, 341562), (657228, 988146), (886518, 722764), (229296, 923901), (687882, 113022), (886524, 935836), (113563, 722764), (716396, 277317), (657222, 201137), (85067, 100050), (886524, 490389), (198636, 590439), (427926, 301187), (801451, 377367), (283691, 935836), (801451, 622714), (915020, 313122), (572155, 301187), (312205, 100050), (85067, 900031), (28490, 590439), (342859, 201137), (915020, 113022), (198636, 835786), (971597, 622714), (113563, 277317), (770785, 923901), (312211, 113022), (770797, 923901), (886530, 722764), (113569, 935836), (342871, 201137), (283697, 277317), (113569, 490389), (915026, 100050), (915026, 900031), (85073, 113022), (657234, 201137), (971603, 590439), (801457, 835786), (229308, 923901), (886530, 277317), (28496, 622714), (801457, 590439), (716402, 935836), (198642, 377367), (572167, 301187), (198642, 622714), (687888, 100050), (427938, 301187), (85073, 313122)
]

def sp2Map108 : List (Option Nat) := [
  some 0, some 1, some 2, none, some 3, some 4, some 5, some 6, none, some 7, some 8, some 9, some 10, some 11, some 12, some 13, some 14, none, some 15, some 16, some 17, some 18, none, some 19, some 20, none, some 21, some 22, some 23, some 24, none, some 25, some 26, some 27, some 28, some 29, some 30, some 31, some 4, some 32, none, some 33, some 34, some 35, some 36, some 8, some 37, none, none, some 38, some 39, some 40, some 11, some 41, some 42, none, some 43, some 44, some 45, some 15, some 22, some 46, none, some 47, some 48, some 49, some 50, some 26, some 51, none, some 52, some 53, some 54, some 55, some 56, none, some 57, some 15, some 58, some 59, none, some 60, some 11, some 61, some 62, some 26, some 63, some 64, some 65, none, some 22, some 66, some 67, some 68, none, some 69, some 70, none, some 71, some 8, some 72, some 73, none, some 74, some 4, some 75, some 76, some 77
]

def sp2Triples : List (Nat × Nat × Nat) := [
  (0, 12, 23), (0, 34, 59), (0, 36, 61), (0, 43, 77), (0, 50, 66), (1, 4, 36), (1, 10, 22), (1, 11, 72), (1, 13, 24), (1, 22, 29), (1, 30, 58), (1, 39, 76), (2, 4, 76), (2, 10, 23), (2, 11, 24), (2, 14, 20), (2, 36, 77), (2, 37, 75), (2, 42, 60), (2, 45, 74), (2, 51, 74), (3, 5, 26), (3, 8, 35), (3, 10, 21), (3, 12, 20), (3, 34, 66), (3, 36, 59), (3, 36, 75), (3, 37, 68), (3, 50, 61), (4, 11, 22), (4, 13, 16), (4, 13, 23), (4, 24, 56), (4, 29, 30), (4, 32, 67), (4, 38, 48), (4, 39, 77), (4, 42, 48), (4, 58, 66), (4, 58, 72), (5, 8, 40), (5, 15, 61), (5, 17, 28), (5, 18, 26), (5, 35, 55), (5, 44, 73), (6, 18, 29), (6, 31, 54), (6, 40, 72), (7, 11, 24), (7, 16, 29), (7, 19, 25), (7, 22, 48), (7, 38, 56), (7, 47, 70), (7, 49, 62), (8, 9, 73), (8, 15, 26), (8, 17, 20), (8, 17, 25), (8, 28, 68), (8, 37, 64), (8, 43, 53), (8, 44, 70), (8, 46, 53), (8, 55, 61), (8, 55, 63), (9, 15, 28), (9, 16, 27), (9, 18, 25), (9, 32, 71), (9, 40, 70), (9, 46, 57), (10, 11, 58), (10, 34, 61), (10, 36, 66), (10, 45, 61), (10, 50, 59), (10, 52, 60), (11, 13, 52), (11, 16, 39), (11, 30, 36), (11, 30, 49), (11, 38, 76), (11, 48, 60), (11, 62, 67), (11, 67, 77), (12, 15, 28), (12, 26, 53), (12, 43, 68), (12, 50, 74), (12, 51, 77), (12, 52, 59), (12, 52, 69), (13, 22, 62), (13, 39, 67), (13, 48, 58), (14, 37, 60), (14, 43, 77), (14, 51, 69), (14, 52, 68), (15, 17, 33), (15, 18, 55), (15, 20, 44), (15, 35, 40), (15, 35, 50), (15, 43, 73), (15, 53, 57), (15, 64, 70), (15, 64, 74), (16, 32, 62), (16, 38, 72), (16, 41, 57), (17, 26, 74), (17, 44, 64), (17, 53, 55), (18, 33, 57), (18, 40, 63), (18, 49, 54), (19, 33, 56), (19, 47, 65), (20, 37, 74), (20, 42, 69), (20, 42, 75), (20, 43, 61), (20, 45, 60), (21, 37, 60), (21, 42, 74), (21, 45, 75), (21, 50, 66), (22, 23, 67), (22, 24, 42), (22, 30, 66), (22, 32, 39), (22, 39, 52), (22, 49, 58), (22, 56, 76), (22, 60, 76), (23, 34, 68), (23, 42, 66), (23, 43, 69), (23, 51, 68), (23, 52, 77), (24, 30, 67), (24, 48, 76), (25, 26, 64), (25, 33, 70), (25, 38, 65), (25, 46, 63), (26, 28, 46), (26, 33, 44), (26, 35, 63), (26, 37, 44), (26, 50, 55), (26, 57, 73), (26, 68, 73), (27, 41, 71), (27, 46, 62), (28, 35, 64), (28, 53, 73), (29, 31, 63), (29, 32, 56), (29, 49, 72), (30, 39, 48), (31, 40, 49), (32, 38, 49), (32, 41, 46), (33, 38, 47), (33, 40, 46), (34, 43, 52), (35, 44, 53), (36, 42, 52), (36, 45, 50), (37, 42, 51), (37, 43, 50), (54, 63, 72), (55, 64, 73), (56, 62, 72), (56, 65, 70), (57, 62, 71), (57, 63, 70), (58, 67, 76), (59, 68, 77), (60, 66, 77), (60, 69, 74), (61, 66, 75), (61, 68, 74)
]

def sp2BST : BST := (.node 427932 88115 1 (.node 113575 722764 18 (.node 85067 900031 46 (.node 6 967806 14 (.node 6 341562 27 (.node 6 32275 19 (.node 6 12972 21 BST.leaf BST.leaf) BST.leaf) (.node 6 658519 0 BST.leaf BST.leaf)) (.node 28496 622714 69 (.node 28490 590439 47 (.node 6 987109 6 BST.leaf BST.leaf) BST.leaf) (.node 85067 100050 36 BST.leaf BST.leaf))) (.node 113563 277317 52 (.node 85079 100050 2 (.node 85073 313122 77 (.node 85073 113022 63 BST.leaf BST.leaf) BST.leaf) (.node 85079 900031 25 BST.leaf BST.leaf)) (.node 113569 935836 57 (.node 113569 490389 60 (.node 113563 722764 33 BST.leaf BST.leaf) BST.leaf) (.node 113575 277317 10 BST.leaf BST.leaf)))) (.node 229308 923901 67 (.node 198642 377367 72 (.node 198636 590439 38 (.node 198630 622714 12 (.node 198630 377367 16 BST.leaf BST.leaf) BST.leaf) (.node 198636 835786 50 BST.leaf BST.leaf)) (.node 229302 289252 8 (.node 229296 923901 30 (.node 198642 622714 74 BST.leaf BST.leaf) BST.leaf) (.node 229302 710829 24 BST.leaf BST.leaf))) (.node 342859 201137 48 (.node 312205 100050 45 (.node 283697 277317 59 (.node 283691 935836 41 BST.leaf BST.leaf) BST.leaf) (.node 312211 113022 54 BST.leaf BST.leaf)) (.node 342871 201137 58 (.node 342865 988146 13 (.node 342865 11935 15 BST.leaf BST.leaf) BST.leaf) (.node 427926 301187 39 BST.leaf BST.leaf))))) (.node 801451 622714 42 (.node 657234 201137 64 (.node 572161 911966 22 (.node 572155 301187 44 (.node 427938 301187 76 (.node 427932 911966 26 BST.leaf BST.leaf) BST.leaf) (.node 572161 88115 5 BST.leaf BST.leaf)) (.node 657228 11935 4 (.node 657222 201137 35 (.node 572167 301187 73 BST.leaf BST.leaf) BST.leaf) (.node 657228 988146 28 BST.leaf BST.leaf))) (.node 770785 923901 53 (.node 716396 277317 34 (.node 687888 100050 75 (.node 687882 113022 31 BST.leaf BST.leaf) BST.leaf) (.node 716402 935836 71 BST.leaf BST.leaf)) (.node 770797 923901 55 (.node 770791 710829 17 (.node 770791 289252 11 BST.leaf BST.leaf) BST.leaf) (.node 801451 377367 40 BST.leaf BST.leaf)))) (.node 886530 722764 56 (.node 886518 277317 3 (.node 801463 377367 9 (.node 801457 835786 66 (.node 801457 590439 70 BST.leaf BST.leaf) BST.leaf) (.node 801463 622714 23 BST.leaf BST.leaf)) (.node 886524 935836 32 (.node 886524 490389 37 (.node 886518 722764 29 BST.leaf BST.leaf) BST.leaf) (.node 886530 277317 68 BST.leaf BST.leaf))) (.node 915026 100050 61 (.node 915020 113022 49 (.node 915014 900031 7 (.node 915014 100050 20 BST.leaf BST.leaf) BST.leaf) (.node 915020 313122 43 BST.leaf BST.leaf)) (.node 971597 622714 51 (.node 915026 900031 62 BST.leaf BST.leaf) (.node 971603 590439 65 BST.leaf BST.leaf))))))

def sp2EqSet : NSet := (.node 203333 (.node 100637 (.node 50453 (.node 21452 (.node 16932 (.node 4669 (.node 4411 (.node 1559 NSet.leaf NSet.leaf) NSet.leaf) (.node 6466 (.node 5581 NSet.leaf NSet.leaf) NSet.leaf)) (.node 18072 (.node 17864 (.node 17686 NSet.leaf NSet.leaf) NSet.leaf) (.node 20282 (.node 19229 NSet.leaf NSet.leaf) NSet.leaf))) (.node 37579 (.node 34200 (.node 34071 (.node 33356 NSet.leaf NSet.leaf) NSet.leaf) (.node 37453 (.node 34580 NSet.leaf NSet.leaf) NSet.leaf)) (.node 39370 (.node 38602 (.node 38204 NSet.leaf NSet.leaf) NSet.leaf) (.node 50211 (.node 49818 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 69699 (.node 55613 (.node 53819 (.node 53570 (.node 50708 NSet.leaf NSet.leaf) NSet.leaf) (.node 53956 (.node 53835 NSet.leaf NSet.leaf) NSet.leaf)) (.node 67223 (.node 67216 (.node 66966 NSet.leaf NSet.leaf) NSet.leaf) (.node 69278 (.node 68664 NSet.leaf NSet.leaf) NSet.leaf))) (.node 82984 (.node 70960 (.node 70605 (.node 70448 NSet.leaf NSet.leaf) NSet.leaf) (.node 73032 (.node 73026 NSet.leaf NSet.leaf) NSet.leaf)) (.node 84250 (.node 84124 (.node 83901 NSet.leaf NSet.leaf) NSet.leaf) (.node 87625 (.node 86455 NSet.leaf NSet.leaf) NSet.leaf))))) (.node 151623 (.node 133268 (.node 117552 (.node 116120 (.node 103496 (.node 102326 NSet.leaf NSet.leaf) NSet.leaf) (.node 117145 (.node 116765 NSet.leaf NSet.leaf) NSet.leaf)) (.node 121022 (.node 120774 (.node 119608 NSet.leaf NSet.leaf) NSet.leaf) (.node 133018 (.node 132297 NSet.leaf NSet.leaf) NSet.leaf))) (.node 137013 (.node 135872 (.node 134724 (.node 133273 NSet.leaf NSet.leaf) NSet.leaf) (.node 136774 (.node 136629 NSet.leaf NSet.leaf) NSet.leaf)) (.node 149404 (.node 138175 (.node 138173 NSet.leaf NSet.leaf) NSet.leaf) (.node 149785 (.node 149531 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 184113 (.node 169661 (.node 165306 (.node 153401 (.node 152646 NSet.leaf NSet.leaf) NSet.leaf) (.node 168514 (.node 168253 NSet.leaf NSet.leaf) NSet.leaf)) (.node 181940 (.node 170556 (.node 170299 NSet.leaf NSet.leaf) NSet.leaf) (.node 184100 (.node 182311 NSet.leaf NSet.leaf) NSet.leaf))) (.node 199989 (.node 188227 (.node 186428 (.node 185164 NSet.leaf NSet.leaf) NSet.leaf) (.node 198556 (.node 188877 NSet.leaf NSet.leaf) NSet.leaf)) (.node 203213 (.node 203082 (.node 202180 NSet.leaf NSet.leaf) NSet.leaf) (.node 203323 NSet.leaf NSet.leaf)))))) (.node 382405 (.node 300095 (.node 250290 (.node 235973 (.node 219194 (.node 218051 (.node 215870 NSet.leaf NSet.leaf) NSet.leaf) (.node 234957 (.node 234172 NSet.leaf NSet.leaf) NSet.leaf)) (.node 248119 (.node 247969 (.node 236100 NSet.leaf NSet.leaf) NSet.leaf) (.node 250280 (.node 248364 NSet.leaf NSet.leaf) NSet.leaf))) (.node 267080 (.node 254022 (.node 252601 (.node 251337 NSet.leaf NSet.leaf) NSet.leaf) (.node 266302 (.node 254026 NSet.leaf NSet.leaf) NSet.leaf)) (.node 284224 (.node 281930 (.node 267449 NSet.leaf NSet.leaf) NSet.leaf) (.node 299193 (.node 285367 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 350530 (.node 333131 (.node 317377 (.node 315576 (.node 301238 NSet.leaf NSet.leaf) NSet.leaf) (.node 333125 (.node 332490 NSet.leaf NSet.leaf) NSet.leaf)) (.node 348860 (.node 333500 (.node 333245 NSet.leaf NSet.leaf) NSet.leaf) (.node 349899 (.node 349514 NSet.leaf NSet.leaf) NSet.leaf))) (.node 366778 (.node 364354 (.node 363562 (.node 363459 NSet.leaf NSet.leaf) NSet.leaf) (.node 365492 (.node 364583 NSet.leaf NSet.leaf) NSet.leaf)) (.node 381252 (.node 368204 (.node 367692 NSet.leaf NSet.leaf) NSet.leaf) (.node 382274 NSet.leaf NSet.leaf))))) (.node 513073 (.node 430764 (.node 413894 (.node 397123 (.node 383565 (.node 383428 NSet.leaf NSet.leaf) NSet.leaf) (.node 412992 (.node 399436 NSet.leaf NSet.leaf) NSet.leaf)) (.node 429614 (.node 415551 (.node 414529 NSet.leaf NSet.leaf) NSet.leaf) (.node 430527 (.node 430252 NSet.leaf NSet.leaf) NSet.leaf))) (.node 463296 (.node 434761 (.node 433353 (.node 432439 NSet.leaf NSet.leaf) NSet.leaf) (.node 448318 (.node 447687 NSet.leaf NSet.leaf) NSet.leaf)) (.node 479288 (.node 479167 (.node 465609 NSet.leaf NSet.leaf) NSet.leaf) (.node 496560 (.node 481480 NSet.leaf NSet.leaf) NSet.leaf)))) (.node 909385 (.node 579125 (.node 545583 (.node 529582 (.node 529201 NSet.leaf NSet.leaf) NSet.leaf) (.node 562612 (.node 545838 NSet.leaf NSet.leaf) NSet.leaf)) (.node 611635 (.node 595634 (.node 595252 NSet.leaf NSet.leaf) NSet.leaf) (.node 892872 (.node 611762 NSet.leaf NSet.leaf) NSet.leaf))) (.node 975437 (.node 941895 (.node 925894 (.node 925512 NSet.leaf NSet.leaf) NSet.leaf) (.node 958924 (.node 942022 NSet.leaf NSet.leaf) NSet.leaf)) (.node 1007947 (.node 991946 (.node 991565 NSet.leaf NSet.leaf) NSet.leaf) (.node 1008202 NSet.leaf NSet.leaf)))))))


/-! ### Instantiations for `(π/6, π/3) → 92` and `(π/3, π/3) → 188` -/

def sp1V2 : Z6 × Z6 := (Z6.ofInt 9, Z6.mul (Z6.ofInt 3) Z6.sqrt3)
def sp2V2 : Z6 × Z6 := (Z6.ofInt 6, Z6.mul (Z6.ofInt 6) Z6.sqrt3)

lemma sp1_meta :
    sp1Pts12.length = 95 ∧
    sp1Triples.length = 92 ∧
    listStrictlySorted (specialTripleKeys sp1Triples) = true ∧
    checkSpecialSurj 95 sp1Map108 = true ∧
    checkHit sp1BST sp1PtsMod 0 = true ∧
    sp1EqSet.toListAux [] = specialTripleKeys sp1Triples := by decide

set_option maxRecDepth 4096 in
lemma sp1_map : checkSpecialMap108 3 6 sp1V2 sp1Pts12 sp1Map108 = true := by decide
lemma sp1_pmod : checkSpecialPtsMod sp1Pts12 sp1PtsMod = true := by decide
lemma sp1_triples : checkSpecialTriples sp1Pts12 sp1Triples = true := by decide
lemma sp1_checkAll : checkAllMod Q6 INV2_6 HS3_6 sp1BST sp1EqSet sp1PtsMod 0 = true := by decide

set_option maxRecDepth 4096 in
lemma sp2_meta :
    sp2Pts12.length = 78 ∧
    sp2Triples.length = 188 ∧
    listStrictlySorted (specialTripleKeys sp2Triples) = true ∧
    checkSpecialSurj 78 sp2Map108 = true ∧
    checkHit sp2BST sp2PtsMod 0 = true ∧
    sp2EqSet.toListAux [] = specialTripleKeys sp2Triples := by decide

set_option maxRecDepth 4096 in
lemma sp2_map : checkSpecialMap108 6 6 sp2V2 sp2Pts12 sp2Map108 = true := by decide
lemma sp2_pmod : checkSpecialPtsMod sp2Pts12 sp2PtsMod = true := by decide
lemma sp2_triples : checkSpecialTriples sp2Pts12 sp2Triples = true := by decide
lemma sp2_checkAll : checkAllMod Q6 INV2_6 HS3_6 sp2BST sp2EqSet sp2PtsMod 0 = true := by decide

theorem special1_clause : numEquilateral (Real.pi / 6, Real.pi / 3) = 92 := by
  have hm := sp1_meta
  refine special_triangle_count (Real.pi / 6, Real.pi / 3) 3 6 95 92 sp1V2
    sp1Pts12 sp1PtsMod sp1Map108 sp1Triples sp1BST sp1EqSet
    (by norm_num; ring) (by norm_num; ring) (by decide) (by decide) (by decide) ?_ ?_
    hm.1 (by decide) hm.2.1 (nodup_of_listStrictlySorted hm.2.2.1) sp1_map hm.2.2.2.1
    sp1_pmod hm.2.2.2.2.1 sp1_triples sp1_checkAll hm.2.2.2.2.2
  · have hpi2 : Real.pi / 6 + Real.pi / 3 = Real.pi / 2 := by ring
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [sp1V2, Z6.toReal, Z6.eval_ofInt, vertex, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hpi2, Real.sin_pi_div_two, Real.sin_pi_div_three, Real.cos_pi_div_six, div_one]
    push_cast; linear_combination -(3 : ℝ) * hs
  · have hpi2 : Real.pi / 6 + Real.pi / 3 = Real.pi / 2 := by ring
    simp only [sp1V2, Z6.toReal, Z6.eval_mul alphaR_poly, Z6.eval_ofInt, vertex, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, hpi2, Real.sin_pi_div_two, Real.sin_pi_div_three,
      Real.sin_pi_div_six, div_one]
    have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
    rw [hs3]; push_cast; ring

theorem special2_clause : numEquilateral (Real.pi / 3, Real.pi / 3) = 188 := by
  have hm := sp2_meta
  refine special_triangle_count (Real.pi / 3, Real.pi / 3) 6 6 78 188 sp2V2
    sp2Pts12 sp2PtsMod sp2Map108 sp2Triples sp2BST sp2EqSet
    (by norm_num; ring) (by norm_num; ring) (by decide) (by decide) (by decide) ?_ ?_
    hm.1 (by decide) hm.2.1 (nodup_of_listStrictlySorted hm.2.2.1) sp2_map hm.2.2.2.1
    sp2_pmod hm.2.2.2.2.1 sp2_triples sp2_checkAll hm.2.2.2.2.2
  · have h2pi3 : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have hsin_ne : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
    simp only [sp2V2, Z6.toReal, Z6.eval_ofInt, vertex, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      h2pi3, Real.sin_pi_sub, div_self hsin_ne, one_mul, Real.cos_pi_div_three]
    norm_num
  · have h2pi3 : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    simp only [sp2V2, Z6.toReal, Z6.eval_mul alphaR_poly, Z6.eval_ofInt, vertex, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, h2pi3, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hs3 : Z6.eval alphaR Z6.sqrt3 = Real.sqrt 3 := Z6.toReal_sqrt3
    have hs0 : Real.sqrt 3 ≠ 0 := by positivity
    rw [hs3]; push_cast; field_simp [hs0]; ring

end OMA.P_mo_428725

theorem OMA.solution : type_of% @OMA.S_mo_428725.main :=
  ⟨OMA.P_mo_428725.generic_clause, OMA.P_mo_428725.special1_clause, OMA.P_mo_428725.special2_clause⟩
