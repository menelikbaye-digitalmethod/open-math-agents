import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1
import Mathlib

/-!
Square multiples of twist parameters give isomorphic rational point groups.
For a short Weierstrass curve, scaling coordinates by (u^2,u^3) scales the
coefficients by (u^4,u^6). The construction below checks nonsingularity,
the tangent and secant formulas, and bijectivity of the resulting group map.
Credit: @rgoldman73-dev. Thanks to @MakisChristou for the coordinate-check note.
-/

open WeierstrassCurve WeierstrassCurve.Affine

private def p1 (A B : ℚ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

private lemma p2 {A B u x y : ℚ} (hu : u ≠ 0) :
    (p1 (u ^ 4 * A) (u ^ 6 * B)).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (p1 A B).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, p1, zero_mul, mul_zero,
    add_zero, zero_sub]
  have heq : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 4 * A * (u ^ 2 * x) + u ^ 6 * B ↔
      y ^ 2 = x ^ 3 + A * x + B := by
    calc
      _ ↔ u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + A * x + B) := by ring_nf
      _ ↔ _ := mul_right_inj' (pow_ne_zero 6 hu)
  rw [heq]
  have hx : -(3 * (u ^ 2 * x) ^ 2 + u ^ 4 * A) = u ^ 4 * (-(3 * x ^ 2 + A)) := by ring
  have hy : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
  rw [hx, hy]
  simp [pow_ne_zero _ hu]

private lemma p3 {A B u : ℚ} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : ℚ) :
    (p1 (u ^ 4 * A) (u ^ 6 * B)).slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (p1 A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, p1, zero_mul, mul_zero, add_zero, sub_zero]
  have hy : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [← mul_neg, mul_right_inj' (pow_ne_zero 3 hu)]
  simp only [mul_right_inj' (pow_ne_zero 2 hu), hy]
  split_ifs
  · simp
  · calc
      _ = (u ^ 3 * (u * (3 * x₁ ^ 2 + A))) / (u ^ 3 * (y₁ - -y₁)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · calc
      _ = (u ^ 2 * (u * (y₁ - y₂))) / (u ^ 2 * (x₁ - x₂)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

private def p4 (A B u : ℚ) (hu : u ≠ 0) :
    (p1 A B).Point → (p1 (u ^ 4 * A) (u ^ 6 * B)).Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((p2 hu).mpr h)

private lemma p5 (A B u : ℚ) (hu : u ≠ 0)
    (P Q : (p1 A B).Point) :
    p4 A B u hu (P + Q) = p4 A B u hu P + p4 A B u hu Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have hvertical :
          (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (p1 (u ^ 4 * A) (u ^ 6 * B)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (p1 A B).negY x₂ y₂) := by
        simp only [negY, p1, zero_mul, sub_zero, ← mul_neg,
          mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (p1 A B).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change 0 = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_of_Y_eq (hvertical.mpr hxy).1 (hvertical.mpr hxy).2]
      · have hxy' := mt hvertical.mp hxy
        rw [Point.add_some hxy]
        change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_some hxy']
        simp only [Point.some.injEq]
        constructor
        · rw [p3 hu]
          simp only [addX, p1]
          ring
        · rw [p3 hu]
          simp only [addY, negY, negAddY, addX, p1]
          ring

private lemma p6 (A B u : ℚ) (hu : u ≠ 0) :
    Function.Bijective (p4 A B u hu) := by
  constructor
  · intro P Q he
    cases P with
    | zero => cases Q <;> cases he; rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => cases he
      | some x₂ y₂ h₂ =>
        have hh := Point.some.inj he
        simp only [Point.some.injEq]
        exact ⟨(mul_right_inj' (pow_ne_zero 2 hu)).mp hh.1,
          (mul_right_inj' (pow_ne_zero 3 hu)).mp hh.2⟩
  · intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some x y h =>
      have hx : u ^ 2 * (x / u ^ 2) = x := by field_simp
      have hy : u ^ 3 * (y / u ^ 3) = y := by field_simp
      have hn : (p1 A B).Nonsingular (x / u ^ 2) (y / u ^ 3) :=
        (p2 hu).mp (by simpa only [hx, hy] using h)
      refine ⟨.some _ _ hn, ?_⟩
      simpa only [p4, Point.some.injEq] using And.intro hx hy

private noncomputable def p7 (A B u : ℚ) (hu : u ≠ 0) :
    (p1 A B).Point ≃+ (p1 (u ^ 4 * A) (u ^ 6 * B)).Point :=
  AddEquiv.ofBijective
    ({ toFun := p4 A B u hu, map_zero' := rfl, map_add' := p5 A B u hu } :
      (p1 A B).Point →+ (p1 (u ^ 4 * A) (u ^ 6 * B)).Point)
    (p6 A B u hu)


theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1.H2 := by
  intro E a b _ha hb
  have hu : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  convert Nonempty.intro
    (p7 ((a : ℚ) ^ 2 * E.A) ((a : ℚ) ^ 3 * E.B) (b : ℚ) hu).symm using 1 <;>
    congr 2 <;> ext <;>
    simp [EllipticCurveRank.RatEllipticCurve.quadraticTwist, p1] <;> ring
