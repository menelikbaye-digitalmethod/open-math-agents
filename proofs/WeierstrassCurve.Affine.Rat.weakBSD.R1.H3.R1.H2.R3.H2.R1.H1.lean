import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1
import Mathlib

namespace OMA.Proof_ThreeTorsion

open WeierstrassCurve Matrix Polynomial
open scoped WeierstrassCurve.Affine

section Algebra

variable {K : Type*} [Field K] [CharZero K]

/-- The quartic whose roots are the x-coordinates of nonzero 3-torsion points. -/
def psi3Val (W : WeierstrassCurve.Affine K) (x : K) : K :=
  3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈

/-- The cubic whose roots are the x-coordinates of 2-torsion points. -/
def twoTorVal (W : WeierstrassCurve.Affine K) (x : K) : K :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

lemma den_duplication_eq (W : WeierstrassCurve.Affine K) {x y : K} (h : W.Equation x y) :
    twoTorVal W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
  have heq := (W.equation_iff x y).mp h
  simp only [twoTorVal, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * heq

lemma equation_of_sq_eq_twoTorVal (W : WeierstrassCurve.Affine K) {x y : K}
    (h : (2 * y + W.a₁ * x + W.a₃) ^ 2 = twoTorVal W x) : W.Equation x y := by
  rw [W.equation_iff]
  simp only [twoTorVal, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
  have h4 : 4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))

lemma twoTorVal_eq_zero_iff (W : WeierstrassCurve.Affine K) {x y : K} (h : W.Equation x y) :
    twoTorVal W x = 0 ↔ y = W.negY x y := by
  rw [den_duplication_eq W h, sq_eq_zero_iff, WeierstrassCurve.Affine.negY]
  constructor
  · intro h0
    have h2 : 2 * (y - (-y - W.a₁ * x - W.a₃)) = 0 := by linear_combination 2 * h0
    have hsub : y - (-y - W.a₁ * x - W.a₃) = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  · intro hy
    linear_combination hy

lemma addX_self_of_Y_ne [DecidableEq K] (W : WeierstrassCurve.Affine K) {x y : K}
    (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / twoTorVal W x := by
  have hden : twoTorVal W x ≠ 0 := (twoTorVal_eq_zero_iff W h).not.mpr hn
  have hlin : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hden
    rw [den_duplication_eq W h, h0, zero_pow two_ne_zero]
  have hlin2 : (2 * y + W.a₁ * x + W.a₃) ^ 2 ≠ 0 := pow_ne_zero 2 hlin
  have hden' : twoTorVal W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := den_duplication_eq W h
  have hslope : W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃) := by
    rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hn, WeierstrassCurve.Affine.negY]
    congr 1
    ring
  rw [WeierstrassCurve.Affine.addX, hslope, hden', eq_div_iff hlin2]
  have h1 : ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)) ^ 2 *
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ hlin2]
  have h2 : (W.a₁ * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃))) *
      (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃) := by
    calc _ = W.a₁ * (((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃)) * (2 * y + W.a₁ * x + W.a₃) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hlin]
  have heq := (W.equation_iff x y).mp h
  simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination h1 + h2 - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * heq

lemma c4_c6_delta (W : WeierstrassCurve.Affine K) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twoTorVal_c4_c6 (W : WeierstrassCurve.Affine K) (x : K) :
    (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ = 432 * twoTorVal W x := by
  simp only [twoTorVal, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

lemma psi3Val_c4_c6 (W : WeierstrassCurve.Affine K) (x : K) :
    (12 * x + W.b₂) ^ 4 - 6 * W.c₄ * (12 * x + W.b₂) ^ 2 - 8 * W.c₆ * (12 * x + W.b₂) -
      3 * W.c₄ ^ 2 = 6912 * psi3Val W x := by
  simp only [psi3Val, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twoTorVal_ne_zero_of_psi3Val_eq_zero (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {x : K} (hψ : psi3Val W x = 0) : twoTorVal W x ≠ 0 := by
  intro hg
  set X : K := 12 * x + W.b₂
  have hG : X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆ = 0 := by
    rw [twoTorVal_c4_c6, hg, mul_zero]
  have hH : X ^ 4 - 6 * W.c₄ * X ^ 2 - 8 * W.c₆ * X - 3 * W.c₄ ^ 2 = 0 := by
    rw [psi3Val_c4_c6, hψ, mul_zero]
  have hΔ : W.c₄ ^ 3 - W.c₆ ^ 2 ≠ 0 := by
    rw [c4_c6_delta]
    exact mul_ne_zero (by norm_num) (IsUnit.ne_zero W.isUnit_Δ)
  have hX0 : 12 * (W.c₄ ^ 3 - W.c₆ ^ 2) * X = 0 := by
    linear_combination
      (W.c₄ * X ^ 2 - 2 * W.c₆ * X - 3 * W.c₄ ^ 2) * hG +
      (2 * W.c₆ - W.c₄ * X) * hH
  have hX : X = 0 :=
    (mul_eq_zero.mp hX0).resolve_left (mul_ne_zero (by norm_num) hΔ)
  rw [hX] at hG hH
  have hc6 : W.c₆ = 0 := by
    have : -2 * W.c₆ = 0 := by linear_combination hG
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc4sq : W.c₄ ^ 2 = 0 := by
    have : -3 * W.c₄ ^ 2 = 0 := by linear_combination hH
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc4 : W.c₄ = 0 := sq_eq_zero_iff.mp hc4sq
  apply hΔ
  rw [hc4, hc6]
  norm_num

lemma three_smul_some_iff [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {x y : K} (h : W.Nonsingular x y) :
    (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 ↔ psi3Val W x = 0 := by
  set P : W.Point := WeierstrassCurve.Affine.Point.some x y h
  have h3 : (3 : ℕ) • P = 0 ↔ P + P = -P := by
    rw [show (3 : ℕ) • P = P + P + P by rw [succ_nsmul, two_nsmul], add_eq_zero_iff_eq_neg]
  rw [h3]
  constructor
  · intro hpp
    by_cases hy : y = W.negY x y
    · have h0 : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
      rw [h0] at hpp
      have hP0 : P = 0 := neg_eq_zero.mp hpp.symm
      exact absurd hP0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · have hxy : ¬(x = x ∧ y = W.negY x y) := fun h' => hy h'.2
      have hadd := WeierstrassCurve.Affine.Point.add_some (W := W) hxy (h₁ := h) (h₂ := h)
      have hneg := WeierstrassCurve.Affine.Point.neg_some (W' := W) h
      have hxeq : W.addX x x (W.slope x x y y) = x := by
        have h' : WeierstrassCurve.Affine.Point.some _ _ _ =
            WeierstrassCurve.Affine.Point.some _ _ _ := hadd.symm.trans (hpp.trans hneg)
        exact (WeierstrassCurve.Affine.Point.some.inj h').1
      rw [addX_self_of_Y_ne W h.left hy] at hxeq
      have hden : twoTorVal W x ≠ 0 := (twoTorVal_eq_zero_iff W h.left).not.mpr hy
      have hmul : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ = x * twoTorVal W x :=
        (div_eq_iff hden).mp hxeq
      unfold psi3Val
      unfold twoTorVal at hmul
      linear_combination -hmul
  · intro hψ
    have hden : twoTorVal W x ≠ 0 := twoTorVal_ne_zero_of_psi3Val_eq_zero W hψ
    have hy : y ≠ W.negY x y := (twoTorVal_eq_zero_iff W h.left).not.mp hden
    have hxy : ¬(x = x ∧ y = W.negY x y) := fun h' => hy h'.2
    have hadd := WeierstrassCurve.Affine.Point.add_some (W := W) hxy (h₁ := h) (h₂ := h)
    have hxeq : W.addX x x (W.slope x x y y) = x := by
      rw [addX_self_of_Y_ne W h.left hy, div_eq_iff hden]
      unfold psi3Val at hψ
      unfold twoTorVal
      linear_combination -hψ
    have hor := (WeierstrassCurve.Affine.Point.X_eq_iff (W := W)
      (h₁ := WeierstrassCurve.Affine.nonsingular_add h h hxy) (h₂ := h)).mp hxeq
    rw [← hadd] at hor
    rcases hor with heq | heq
    · have hP0 : P = 0 := by
        have := congrArg (fun Q => Q - P) heq
        simpa using this
      exact absurd hP0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · exact heq

/-- Monic version of the 3-division quartic. -/
noncomputable def psi3Poly (W : WeierstrassCurve.Affine K) : Polynomial K :=
  X ^ 4 + C (W.b₂ / 3) * X ^ 3 + C W.b₄ * X ^ 2 + C W.b₆ * X + C (W.b₈ / 3)

lemma eval_psi3Poly (W : WeierstrassCurve.Affine K) (x : K) :
    (psi3Poly W).eval x = psi3Val W x / 3 := by
  simp only [psi3Poly, psi3Val, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

lemma natDegree_psi3Poly (W : WeierstrassCurve.Affine K) : (psi3Poly W).natDegree = 4 := by
  unfold psi3Poly
  compute_degree!

lemma monic_psi3Poly (W : WeierstrassCurve.Affine K) : (psi3Poly W).Monic := by
  unfold psi3Poly
  monicity!

/-- Vandermonde product of 4 elements. -/
def vand4 (r : Fin 4 → K) : K :=
  (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 1 - r 2) * (r 1 - r 3) * (r 2 - r 3)

lemma quartic_disc_identity_depressed (a b c : K) :
    let d := -(a + b + c)
    let s2 := a * b + a * c + a * d + b * c + b * d + c * d
    let s3 := a * b * c + a * b * d + a * c * d + b * c * d
    let s4 := a * b * c * d
    ((a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)) ^ 2 =
      256 * s4 ^ 3 - 128 * s2 ^ 2 * s4 ^ 2 + 144 * s2 * s3 ^ 2 * s4 - 27 * s3 ^ 4 +
      16 * s2 ^ 4 * s4 - 4 * s2 ^ 3 * s3 ^ 2 := by
  dsimp only
  ring

lemma vand4_sq_eq_of_psi3Poly_eq_prod (W : WeierstrassCurve.Affine K) (r : Fin 4 → K)
    (hprod : psi3Poly W = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3))) :
    (vand4 r) ^ 2 = -3 * (W.Δ / 9) ^ 2 := by
  have hexp : (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) =
      X ^ 4 + C (-(r 0 + r 1 + r 2 + r 3)) * X ^ 3 +
      C (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3) * X ^ 2 +
      C (-(r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3)) * X +
      C (r 0 * r 1 * r 2 * r 3) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [hexp] at hprod
  have hc3 := congrArg (fun p : Polynomial K => p.coeff 3) hprod
  have hc2 := congrArg (fun p : Polynomial K => p.coeff 2) hprod
  have hc1 := congrArg (fun p : Polynomial K => p.coeff 1) hprod
  have hc0 := congrArg (fun p : Polynomial K => p.coeff 0) hprod
  have h1 : r 0 + r 1 + r 2 + r 3 = -(W.b₂ / 3) := by
    simp only [psi3Poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc3
    norm_num at hc3
    linear_combination hc3
  have h2 : r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 = W.b₄ := by
    simp only [psi3Poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc2
    norm_num at hc2
    exact hc2.symm
  have h3 : r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3 = -W.b₆ := by
    simp only [psi3Poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
    norm_num at hc1
    linear_combination hc1
  have h4 : r 0 * r 1 * r 2 * r 3 = W.b₈ / 3 := by
    simp only [psi3Poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc0
    norm_num at hc0
    exact hc0.symm
  set a : K := 12 * r 0 + W.b₂
  set b : K := 12 * r 1 + W.b₂
  set c : K := 12 * r 2 + W.b₂
  set d : K := 12 * r 3 + W.b₂
  have hd : d = -(a + b + c) := by
    dsimp only [a, b, c, d]
    linear_combination 12 * h1
  have hs2 : a * b + a * c + a * d + b * c + b * d + c * d = -6 * W.c₄ := by
    dsimp only [a, b, c, d]
    simp only [WeierstrassCurve.c₄]
    linear_combination 144 * h2 + 36 * W.b₂ * h1
  have hs3 : a * b * c + a * b * d + a * c * d + b * c * d = 8 * W.c₆ := by
    dsimp only [a, b, c, d]
    simp only [WeierstrassCurve.c₆]
    linear_combination 1728 * h3 + 288 * W.b₂ * h2 + 36 * W.b₂ ^ 2 * h1
  have hs4 : a * b * c * d = -3 * W.c₄ ^ 2 := by
    have hb8 : 4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    dsimp only [a, b, c, d]
    simp only [WeierstrassCurve.c₄]
    linear_combination 20736 * h4 + 1728 * W.b₂ * h3 + 144 * W.b₂ ^ 2 * h2 +
      12 * W.b₂ ^ 3 * h1 + 1728 * hb8
  have hdisc := quartic_disc_identity_depressed a b c
  dsimp only at hdisc
  rw [← hd, hs2, hs3, hs4] at hdisc
  have hscale : (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d) = 12 ^ 6 * vand4 r := by
    dsimp only [a, b, c, d, vand4]
    ring
  rw [hscale] at hdisc
  have hΔ := c4_c6_delta W
  have hfinal : (12 ^ 6 : K) ^ 2 * (vand4 r) ^ 2 = (12 ^ 6 : K) ^ 2 * (-3 * (W.Δ / 9) ^ 2) := by
    calc (12 ^ 6 : K) ^ 2 * (vand4 r) ^ 2
        = (12 ^ 6 * vand4 r) ^ 2 := by ring
      _ = 256 * (-3 * W.c₄ ^ 2) ^ 3 - 128 * (-6 * W.c₄) ^ 2 * (-3 * W.c₄ ^ 2) ^ 2 +
            144 * (-6 * W.c₄) * (8 * W.c₆) ^ 2 * (-3 * W.c₄ ^ 2) - 27 * (8 * W.c₆) ^ 4 +
            16 * (-6 * W.c₄) ^ 4 * (-3 * W.c₄ ^ 2) - 4 * (-6 * W.c₄) ^ 3 * (8 * W.c₆) ^ 2 := hdisc
      _ = -3 * (192 * (W.c₄ ^ 3 - W.c₆ ^ 2)) ^ 2 := by ring
      _ = -3 * (192 * (1728 * W.Δ)) ^ 2 := by rw [hΔ]
      _ = (12 ^ 6 : K) ^ 2 * (-3 * (W.Δ / 9) ^ 2) := by ring
  exact mul_left_cancel₀ (by norm_num) hfinal

/-- The six strictly ordered pairs in `Fin 4`. -/
def pairs4 : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2

/-- Inversion sign of a map `Fin 4 → Fin 4`. -/
def invSign (f : Fin 4 → Fin 4) : ℤ :=
  (if f 0 < f 1 then 1 else -1) *
  (if f 0 < f 2 then 1 else -1) *
  (if f 0 < f 3 then 1 else -1) *
  (if f 1 < f 2 then 1 else -1) *
  (if f 1 < f 3 then 1 else -1) *
  (if f 2 < f 3 then 1 else -1)

lemma pairs4_eq : pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide

lemma vand4_eq_prod (r : Fin 4 → K) :
    vand4 r = ∏ p ∈ pairs4, (r p.1 - r p.2) := by
  rw [pairs4_eq]
  simp [vand4]
  ring

lemma invSign_eq_prod (f : Fin 4 → Fin 4) :
    (invSign f : K) = ∏ p ∈ pairs4, (if f p.1 < f p.2 then (1 : K) else -1) := by
  rw [pairs4_eq]
  simp [invSign]

lemma vand4_comp_injective (r : Fin 4 → K) (f : Fin 4 → Fin 4) (hf : Function.Injective f) :
    vand4 (r ∘ f) = (invSign f : K) * vand4 r := by
  rw [vand4_eq_prod, vand4_eq_prod, invSign_eq_prod]
  let g : Fin 4 × Fin 4 → Fin 4 × Fin 4 :=
    fun p => if f p.1 < f p.2 then (f p.1, f p.2) else (f p.2, f p.1)
  have hg_mem : ∀ p ∈ pairs4, g p ∈ pairs4 := by
    intro p hp
    simp only [pairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [g]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) (hf.ne (ne_of_gt hp))
  have hg_inj : Set.InjOn g pairs4 := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, pairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (hf (Prod.mk.inj heq).1) (hf (Prod.mk.inj heq).2)
    · have h1' : p.1 = q.2 := hf (Prod.mk.inj heq).1
      have h2' : p.2 = q.1 := hf (Prod.mk.inj heq).2
      rw [h1', h2'] at hp
      exact absurd (lt_trans hq hp) (lt_irrefl _)
    · have h1' : p.2 = q.1 := hf (Prod.mk.inj heq).1
      have h2' : p.1 = q.2 := hf (Prod.mk.inj heq).2
      rw [h1', h2'] at hp
      exact absurd (lt_trans hq hp) (lt_irrefl _)
    · exact Prod.ext (hf (Prod.mk.inj heq).2) (hf (Prod.mk.inj heq).1)
  have hg_bij : Set.BijOn g pairs4 pairs4 :=
    Set.BijOn.mk hg_mem hg_inj (Finset.surjOn_of_injOn_of_card_le g hg_mem hg_inj le_rfl)
  have hprod : (∏ p ∈ pairs4, (r (g p).1 - r (g p).2)) = ∏ q ∈ pairs4, (r q.1 - r q.2) :=
    Finset.prod_bij (fun p _ => g p) hg_mem (fun p hp q hq h => hg_inj hp hq h)
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hg_bij.2.2 hq
        exact ⟨p, hp, rfl⟩)
      (fun _ _ => rfl)
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp only [g, Function.comp_apply]
  split_ifs <;> ring

end Algebra

section FiniteGroup

/-- Canonical nonzero representatives for the four lines in `(Fin 2 → ZMod 3)`. -/
def lineRep : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

/-- Map a vector in `Fin 2 → ZMod 3` to the index of the line it spans (defaulting to 0 at 0). -/
def lineIdx (u : Fin 2 → ZMod 3) : Fin 4 :=
  if u = lineRep 0 ∨ u = -lineRep 0 then 0
  else if u = lineRep 1 ∨ u = -lineRep 1 then 1
  else if u = lineRep 2 ∨ u = -lineRep 2 then 2
  else 3

lemma lineRep_ne_zero (i : Fin 4) : lineRep i ≠ 0 := by
  fin_cases i <;> decide

lemma lineRep_not_eq_or_neg {i j : Fin 4} (hij : i ≠ j) :
    lineRep i ≠ lineRep j ∧ lineRep i ≠ -lineRep j := by
  revert i j hij
  decide

lemma lineIdx_spec (u : Fin 2 → ZMod 3) (hu : u ≠ 0) :
    u = lineRep (lineIdx u) ∨ u = -lineRep (lineIdx u) := by
  revert u hu
  decide

/-- The action of a matrix on the four lines in `(Fin 2 → ZMod 3)`. -/
def matLineFun (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (i : Fin 4) : Fin 4 :=
  lineIdx (M *ᵥ lineRep i)

lemma matLineFun_injective (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det ≠ 0) :
    Function.Injective (matLineFun M) := by
  revert M hM
  decide

lemma matLineFun_spec (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det ≠ 0) (i : Fin 4) :
    M *ᵥ lineRep i = lineRep (matLineFun M i) ∨ M *ᵥ lineRep i = -lineRep (matLineFun M i) := by
  have hne : M *ᵥ lineRep i ≠ 0 := by
    revert M hM i
    decide
  exact lineIdx_spec (M *ᵥ lineRep i) hne

lemma det_eq_one_of_invSign_eq_one (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det ≠ 0)
    (hs : invSign (matLineFun M) = 1) : M.det = 1 := by
  revert M hM hs
  decide

end FiniteGroup

section Main

lemma exists_roots_psi3Poly {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine K) :
    ∃ r : Fin 4 → K, psi3Poly W =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) := by
  have hsp : (psi3Poly W).Splits := IsAlgClosed.splits (psi3Poly W)
  rw [Polynomial.splits_iff_exists_multiset] at hsp
  obtain ⟨s, hs⟩ := hsp
  have hmon : (psi3Poly W).leadingCoeff = 1 := monic_psi3Poly W
  rw [hmon, map_one, one_mul] at hs
  have hcard : s.card = 4 := by
    have hdeg := congrArg Polynomial.natDegree hs
    rw [natDegree_psi3Poly, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hdeg
    exact hdeg.symm
  obtain ⟨l, hl⟩ := Quotient.exists_rep s
  have hl_coe : (l : Multiset K) = s := hl
  have hlen : l.length = 4 := by
    rw [← Multiset.coe_card, hl_coe, hcard]
  match l, hlen, hl_coe with
  | [r0, r1, r2, r3], _, hl' =>
    refine ⟨fun i => match i with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3, ?_⟩
    rw [hs, ← hl']
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil, mul_one]
    ring

lemma card_three_torsion_eq_nine {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    Nat.card (nsmulAddMonoidHom 3 : W.Point →+ W.Point).ker = 9 := by
  classical
  obtain ⟨r, hr⟩ := exists_roots_psi3Poly W
  have hvsq := vand4_sq_eq_of_psi3Poly_eq_prod W r hr
  have hvne : vand4 r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hvsq
    have hΔ : W.Δ ≠ 0 := IsUnit.ne_zero W.isUnit_Δ
    have hne : -3 * (W.Δ / 9) ^ 2 ≠ 0 := by
      refine mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero hΔ (by norm_num)))
    exact hne hvsq.symm
  have hrinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hzero : vand4 r = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [vand4]
    exact hvne hzero
  have hr_psi : ∀ i : Fin 4, psi3Val W (r i) = 0 := by
    intro i
    have hev : (psi3Poly W).eval (r i) = 0 := by
      rw [hr]
      fin_cases i <;> simp
    rw [eval_psi3Poly] at hev
    exact (div_eq_zero_iff.mp hev).resolve_right (by norm_num)
  have hex_y : ∀ i : Fin 4, ∃ y : K, W.Nonsingular (r i) y ∧ y ≠ W.negY (r i) y := by
    intro i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (twoTorVal W (r i)) (by norm_num : 0 < 2)
    let y : K := (z - W.a₁ * r i - W.a₃) / 2
    have hsq : (2 * y + W.a₁ * r i + W.a₃) ^ 2 = twoTorVal W (r i) := by
      dsimp only [y]
      rw [← hz]
      ring
    have heq : W.Equation (r i) y := equation_of_sq_eq_twoTorVal W hsq
    have hns : W.Nonsingular (r i) y := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
    have hne : y ≠ W.negY (r i) y :=
      (twoTorVal_eq_zero_iff W heq).not.mp (twoTorVal_ne_zero_of_psi3Val_eq_zero W (hr_psi i))
    exact ⟨y, hns, hne⟩
  choose y hy_ns hy_ne using hex_y
  let T := (nsmulAddMonoidHom 3 : W.Point →+ W.Point).ker
  let mkPt (i : Fin 4) : W.Point := WeierstrassCurve.Affine.Point.some (r i) (y i) (hy_ns i)
  have hmk_mem (i : Fin 4) : mkPt i ∈ T := by
    change (3 : ℕ) • WeierstrassCurve.Affine.Point.some (r i) (y i) (hy_ns i) = 0
    exact (three_smul_some_iff W (hy_ns i)).mpr (hr_psi i)
  let f : Option (Fin 4 × Bool) → T
    | none => 0
    | some (i, false) => ⟨mkPt i, hmk_mem i⟩
    | some (i, true) => ⟨-mkPt i, T.neg_mem (hmk_mem i)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : (f a : W.Point) = (f b : W.Point) := congrArg Subtype.val hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some ib =>
          rcases ib with ⟨j, _ | _⟩
          · exact absurd hval.symm (WeierstrassCurve.Affine.Point.some_ne_zero (hy_ns j))
          · change (0 : W.Point) = -mkPt j at hval
            rw [WeierstrassCurve.Affine.Point.neg_some] at hval
            exact absurd hval.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
      | some ia =>
        rcases ia with ⟨i, ba⟩
        cases b with
        | none =>
          cases ba
          · exact absurd hval (WeierstrassCurve.Affine.Point.some_ne_zero (hy_ns i))
          · change -mkPt i = (0 : W.Point) at hval
            rw [WeierstrassCurve.Affine.Point.neg_some] at hval
            exact absurd hval (WeierstrassCurve.Affine.Point.some_ne_zero _)
        | some ib =>
          rcases ib with ⟨j, bb⟩
          cases ba <;> cases bb
          · have h1 := (WeierstrassCurve.Affine.Point.some.inj hval).1
            exact congrArg (fun k => Option.some (k, false)) (hrinj h1)
          · change mkPt i = -mkPt j at hval
            rw [WeierstrassCurve.Affine.Point.neg_some] at hval
            have hinj := WeierstrassCurve.Affine.Point.some.inj hval
            have hij : i = j := hrinj hinj.1
            subst hij
            exact absurd hinj.2 (hy_ne i)
          · change -mkPt i = mkPt j at hval
            rw [WeierstrassCurve.Affine.Point.neg_some] at hval
            have hinj := WeierstrassCurve.Affine.Point.some.inj hval
            have hij : i = j := hrinj hinj.1
            subst hij
            exact absurd hinj.2.symm (hy_ne i)
          · change -mkPt i = -mkPt j at hval
            have hval' : mkPt i = mkPt j := neg_inj.mp hval
            have h1 := (WeierstrassCurve.Affine.Point.some.inj hval').1
            exact congrArg (fun k => Option.some (k, true)) (hrinj h1)
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨none, rfl⟩
      | some x₀ y₀ h₀ =>
        have hψ0 : psi3Val W x₀ = 0 := (three_smul_some_iff W h₀).mp hP
        have hev : (psi3Poly W).eval x₀ = 0 := by rw [eval_psi3Poly, hψ0, zero_div]
        rw [hr] at hev
        simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
        have hex : ∃ i : Fin 4, x₀ = r i := by
          rcases mul_eq_zero.mp hev with h123 | h3
          · rcases mul_eq_zero.mp h123 with h12 | h2
            · rcases mul_eq_zero.mp h12 with h0' | h1'
              · exact ⟨0, sub_eq_zero.mp h0'⟩
              · exact ⟨1, sub_eq_zero.mp h1'⟩
            · exact ⟨2, sub_eq_zero.mp h2⟩
          · exact ⟨3, sub_eq_zero.mp h3⟩
        obtain ⟨i, hi⟩ := hex
        have hor := (WeierstrassCurve.Affine.Point.X_eq_iff (W := W)
          (h₁ := h₀) (h₂ := hy_ns i)).mp hi
        rcases hor with heq | heq
        · exact ⟨some (i, false), Subtype.ext heq.symm⟩
        · exact ⟨some (i, true), Subtype.ext heq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  simp [Nat.card_eq_fintype_card]

/-- Extract the x-coordinate of a nonzero point on `W`. -/
noncomputable def xCoord {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} (P : W.Point) : K :=
  match P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x _ _ => x

lemma xCoord_neg {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} (P : W.Point) :
    xCoord (-P) = xCoord P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

lemma xCoord_map {R S F K : Type*} [CommRing R] [CommRing S] [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] {W' : WeierstrassCurve.Affine R}
    [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (f : F →ₐ[S] K) (P : (W'⁄F).Point) :
    xCoord (WeierstrassCurve.Affine.Point.map f P) = f (xCoord P) := by
  cases P with
  | zero =>
    change xCoord (WeierstrassCurve.Affine.Point.map f (0 : (W'⁄F).Point)) = f 0
    rw [WeierstrassCurve.Affine.Point.map_zero, map_zero]
    rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

lemma xCoord_eq_iff {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    xCoord P = xCoord Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x₂ y₂ h₂ =>
      exact WeierstrassCurve.Affine.Point.X_eq_iff

lemma psi3Poly_eq_prod_of_four_distinct_roots {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve.Affine K) (r : Fin 4 → K)
    (hinj : Function.Injective r) (hroot : ∀ i : Fin 4, (psi3Poly W).eval (r i) = 0) :
    psi3Poly W = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) := by
  have hprod_eq : (∏ i : Fin 4, (X - C (r i))) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) := by
    rw [Fin.prod_univ_four]
  rw [← hprod_eq]
  have hnd : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      i ≠ j → IsCoprime (X - C (r i)) (X - C (r j)) := by
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne hij)))
  have hdvd : (∏ i : Fin 4, (X - C (r i))) ∣ psi3Poly W := by
    refine Finset.prod_dvd_of_coprime hnd ?_
    intro i _
    exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hmon1 : (psi3Poly W).Monic := monic_psi3Poly W
  have hmon2 : (∏ i : Fin 4, (X - C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hdeg1 : (psi3Poly W).natDegree = 4 := natDegree_psi3Poly W
  have hdeg2 : (∏ i : Fin 4, (X - C (r i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd (by omega)

lemma three_torsion_step :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1.H1 := by
  classical
  intro E hE
  set K := AlgebraicClosure ℚ
  set EK : WeierstrassCurve.Affine K := E⁄K
  haveI : EK.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  let T := (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker
  have hcard : Nat.card T = 9 := card_three_torsion_eq_nine EK
  haveI : Finite T := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype T := Fintype.ofFinite T
  letI : Module (ZMod 3) T := AddCommGroup.zmodModule fun x => Subtype.ext x.property
  have hfinrank : Module.finrank (ZMod 3) T = 2 := by
    have hcard_pow := Module.card_eq_pow_finrank (K := ZMod 3) (V := T)
    rw [ZMod.card] at hcard_pow
    rw [Nat.card_eq_fintype_card] at hcard
    rw [hcard] at hcard_pow
    have : 3 ^ 2 = 3 ^ Module.finrank (ZMod 3) T := by omega
    exact (Nat.pow_right_injective (by norm_num : 1 < 3) this).symm
  let b := Module.finBasisOfFinrankEq (ZMod 3) T hfinrank
  let eL : T ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) := b.equivFun
  let e : T ≃+ (Fin 2 → ZMod 3) := eL.toAddEquiv
  have hpres (σ : Field.absoluteGaloisGroup ℚ) (x : T) :
      E.galoisRepresentation.ρ σ x.val ∈ T :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1.galois_preserves_three
      E σ x.val x.property
  let actAdd (σ : Field.absoluteGaloisGroup ℚ) : T →+ T := {
    toFun := fun x => ⟨E.galoisRepresentation.ρ σ x.val, hpres σ x⟩
    map_zero' := by
      apply Subtype.ext
      exact map_zero _
    map_add' := fun x y => by
      apply Subtype.ext
      exact map_add _ x.val y.val
  }
  let actLin (σ : Field.absoluteGaloisGroup ℚ) : T →ₗ[ZMod 3] T := {
    toFun := actAdd σ
    map_add' := map_add (actAdd σ)
    map_smul' := fun c x => by
      have hsmul : ∀ (n : ℕ) (y : T), (n : ZMod 3) • y = n • y := fun n y => by
        induction n with
        | zero => simp
        | succ n ih => simp [add_smul, add_nsmul, ih]
      have hc : c = (c.val : ZMod 3) := (ZMod.natCast_zmod_val c).symm
      rw [hc, RingHom.id_apply, hsmul, hsmul]
      exact map_nsmul (actAdd σ) c.val x
  }
  let R (σ : Field.absoluteGaloisGroup ℚ) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    LinearMap.toMatrix' ((eL.toLinearMap.comp (actLin σ)).comp eL.symm.toLinearMap)
  have hcompat : ∀ (σ : Field.absoluteGaloisGroup ℚ) (x : T)
      (hx : E.galoisRepresentation.ρ σ x ∈ T),
      e ⟨E.galoisRepresentation.ρ σ x, hx⟩ = R σ *ᵥ e x := by
    intro σ x hx
    have h1 : (⟨E.galoisRepresentation.ρ σ x, hx⟩ : T) = actLin σ x := rfl
    rw [h1]
    change eL (actLin σ x) = LinearMap.toMatrix' ((eL.toLinearMap.comp (actLin σ)).comp eL.symm.toLinearMap) *ᵥ eL x
    rw [LinearMap.toMatrix'_mulVec]
    simp
  refine ⟨e, R, hcompat, ?_⟩
  intro σ hσfix
  have hinv_act : ∀ x : T, actLin σ (actLin σ⁻¹ x) = x := by
    intro x
    apply Subtype.ext
    change E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ σ⁻¹ x.val) = x.val
    have hmul : E.galoisRepresentation.ρ (σ * σ⁻¹) x.val =
        E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ σ⁻¹ x.val) := by
      rw [map_mul]
      rfl
    rw [← hmul, mul_inv_cancel, map_one]
    rfl
  have hRmul : R σ * R σ⁻¹ = 1 := by
    ext i j
    have hcomp : ((eL.toLinearMap.comp (actLin σ)).comp eL.symm.toLinearMap).comp
        ((eL.toLinearMap.comp (actLin σ⁻¹)).comp eL.symm.toLinearMap) = LinearMap.id := by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, hinv_act, LinearEquiv.apply_symm_apply]
    have hmat := congrArg LinearMap.toMatrix' hcomp
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at hmat
    exact congrFun (congrFun hmat i) j
  have hRdet : (R σ).det ≠ 0 := by
    intro h0
    have h1 : (R σ * R σ⁻¹).det = 1 := by rw [hRmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let r : Fin 4 → K := fun i => xCoord (W := EK) (e.symm (lineRep i)).val
  have hpt_ne (i : Fin 4) : (e.symm (lineRep i)).val ≠ (0 : EK.Point) := by
    intro h0
    have he0 : e.symm (lineRep i) = 0 := Subtype.ext h0
    have hl0 : lineRep i = 0 := by
      have := congrArg e he0
      simpa using this
    exact lineRep_ne_zero i hl0
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hor := (xCoord_eq_iff (hpt_ne i) (hpt_ne j)).mp hij
    have horT : e.symm (lineRep i) = e.symm (lineRep j) ∨
        e.symm (lineRep i) = -e.symm (lineRep j) := by
      rcases hor with h1 | h2
      · exact .inl (Subtype.ext h1)
      · exact .inr (Subtype.ext h2)
    have horV : lineRep i = lineRep j ∨ lineRep i = -lineRep j := by
      rcases horT with h1 | h2
      · exact .inl (by simpa using congrArg e h1)
      · exact .inr (by simpa [map_neg] using congrArg e h2)
    have hnot := lineRep_not_eq_or_neg hne
    exact horV.elim hnot.1 hnot.2
  have hr_root : ∀ i : Fin 4, (psi3Poly EK).eval (r i) = 0 := by
    intro i
    have hmem : (3 : ℕ) • (e.symm (lineRep i)).val = 0 := (e.symm (lineRep i)).property
    cases hP : (e.symm (lineRep i)).val with
    | zero => exact absurd hP (hpt_ne i)
    | some x₀ y₀ h₀ =>
      rw [hP] at hmem
      have hψ := (three_smul_some_iff EK h₀).mp hmem
      have hri : r i = x₀ := by dsimp only [r]; rw [hP]; rfl
      rw [hri, eval_psi3Poly, hψ, zero_div]
  have hprod := psi3Poly_eq_prod_of_four_distinct_roots EK r hr_inj hr_root
  have hvsq := vand4_sq_eq_of_psi3Poly_eq_prod EK r hprod
  have hΔK : EK.Δ = algebraMap ℚ K E.Δ := WeierstrassCurve.map_Δ E (algebraMap ℚ K)
  have hΔne : EK.Δ ≠ 0 := IsUnit.ne_zero EK.isUnit_Δ
  let w : K := (9 / EK.Δ) * vand4 r
  have hw2 : w ^ 2 = -3 := by
    dsimp only [w]
    rw [mul_pow, hvsq, div_pow, div_pow]
    have hΔ2 : EK.Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔne
    have h92 : (9 : K) ^ 2 ≠ 0 := by norm_num
    calc (9 : K) ^ 2 / EK.Δ ^ 2 * (-3 * (EK.Δ ^ 2 / 9 ^ 2))
        = -3 * ((9 : K) ^ 2 / 9 ^ 2) * (EK.Δ ^ 2 / EK.Δ ^ 2) := by ring
      _ = -3 := by rw [div_self h92, div_self hΔ2, mul_one, mul_one]
  have hwne : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hw2
    norm_num at hw2
  let π := matLineFun (R σ)
  have hπ_inj : Function.Injective π := matLineFun_injective (R σ) hRdet
  have hσr : ∀ i : Fin 4, σ.toAlgHom (r i) = r (π i) := by
    intro i
    have h1 := hcompat σ (e.symm (lineRep i)) (hpres σ (e.symm (lineRep i)))
    simp only [AddEquiv.apply_symm_apply] at h1
    have h2 : (⟨E.galoisRepresentation.ρ σ (e.symm (lineRep i)).val,
        hpres σ (e.symm (lineRep i))⟩ : T) = e.symm (R σ *ᵥ lineRep i) := by
      apply e.injective
      simpa using h1
    have h3 : WeierstrassCurve.Affine.Point.map σ.toAlgHom (e.symm (lineRep i)).val =
        (e.symm (R σ *ᵥ lineRep i)).val := congrArg Subtype.val h2
    have h4 : xCoord (W := EK) (WeierstrassCurve.Affine.Point.map σ.toAlgHom (e.symm (lineRep i)).val) =
        xCoord (W := EK) (e.symm (R σ *ᵥ lineRep i)).val := congrArg (xCoord (W := EK)) h3
    have h4' := xCoord_map (W' := E) σ.toAlgHom (e.symm (lineRep i)).val
    have h5 : σ.toAlgHom (r i) = xCoord (W := EK) (e.symm (R σ *ᵥ lineRep i)).val :=
      h4'.symm.trans h4
    rw [h5]
    rcases matLineFun_spec (R σ) hRdet i with hpos | hneg
    · rw [hpos]
    · rw [hneg, map_neg]
      exact xCoord_neg (W := EK) (e.symm (lineRep (π i))).val
  have hσw : σ.toAlgHom w = (invSign π : K) * w := by
    have hcoeff : σ.toAlgHom (9 / EK.Δ) = 9 / EK.Δ := by
      rw [hΔK, map_div₀, map_ofNat]
      congr 1
      exact AlgEquiv.commutes σ E.Δ
    have hvand : σ.toAlgHom (vand4 r) = vand4 (r ∘ π) := by
      simp only [vand4, map_mul, map_sub, Function.comp_apply, hσr]
    dsimp only [w]
    rw [map_mul, hcoeff, hvand, vand4_comp_injective r π hπ_inj]
    ring
  have hfixw : σ.toAlgHom w = w := hσfix w hw2
  have hsignK : (invSign π : K) = 1 := by
    have hmul : (invSign π : K) * w = 1 * w := by
      rw [one_mul, ← hσw, hfixw]
    exact mul_right_cancel₀ hwne hmul
  have hsignZ : invSign π = 1 := by
    exact_mod_cast hsignK
  exact det_eq_one_of_invSign_eq_one (R σ) hRdet hsignZ

end Main

end OMA.Proof_ThreeTorsion

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1.H1 :=
  OMA.Proof_ThreeTorsion.three_torsion_step
