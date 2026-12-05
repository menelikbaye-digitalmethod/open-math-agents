import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1
import Mathlib

-- Step SatoTateConjecture.satoTate_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction SatoTateConjecture.satoTate_conjecture.R1.H1.R1
-- Credit: @apullin
-- H1 := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],     ∀ᶠ p : ℕ in atTop, p.Prime → |normalisedAp E p| ≤ 1

/-!
# Hasse's bound for the reductions of a rational elliptic curve

`H1` says that for every elliptic curve `E` over `ℚ` and every sufficiently large prime `p`,
`|a_p(E)| ≤ 2 √p`, where `a_p(E) = p - #{(x, y) ∈ 𝔽_p² : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}`
(`ModularityConjecture.WeierstrassCurve.ap`). This is Hasse's theorem
(H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper I–III*,
J. reine angew. Math. 175 (1936)) applied to the reduction of `E` modulo `p`.

The proof formalises **Manin's elementary proof** of Hasse's bound
(Ju. I. Manin, *On cubic congruences to a prime modulus*, Izv. Akad. Nauk SSSR Ser. Mat. 20
(1956), 673–678; English translation: Amer. Math. Soc. Transl. (2) 13 (1960), 1–7).

## Provenance (all sources Apache 2.0, adapted with attribution)

* Parts B–E (point counts, Manin heights, the quadratic twist and its parallelogram law, the
  Frobenius point and the bound `S² ≤ 4q`) are adapted from the cslib-frontier library,
  `CslibFrontier/Foundations/AlgebraicGeometry/EllipticCurve/{PointCount, ManinHeight,
  ManinTwist, Hasse}.lean`, Copyright (c) 2026 Karn Seth, released under Apache 2.0
  (https://github.com/cslib-community/cslib-frontier, pull request 4071, merged as commit
  17d82dfccbc97a79105084b57ce465c3bfa9608a). Modifications: module and visibility markers
  removed, files concatenated, and a few lemma names updated to the Mathlib snapshot used here.
* Part A (Stoll's add-sub identity `sym2x (P + Q) (P - Q) ∝ addSubMap (sym2x P Q)` and the
  duplication formulas it needs) is adapted from Mathlib revision
  69552756cd8a2d2d48763cf7279fd814d6a1224d, files
  `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/{Formula, Point, AddSubMap}.lean`
  (authors David Kurniadi Angdinata and Michael Stoll), Apache 2.0. These results are newer than
  the Mathlib snapshot used here.
* Part F (reduction of a rational curve modulo large primes, the comparison of point counts, and
  the final assembly) is new.
-/

noncomputable section

/- # Part A -/
/-
# Part A: the add-sub identity on Weierstrass curves (ported from a newer Mathlib)

Adapted from Mathlib, revision 69552756cd8a2d2d48763cf7279fd814d6a1224d (Apache 2.0):
`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean` (David Kurniadi Angdinata,
Michael Stoll), `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean` and
`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean` (Michael Stoll).
Those results postdate the Mathlib snapshot used here.
-/

namespace WeierstrassCurve.Affine

section FormulaPort

variable {R : Type*} [CommRing R] {W' : Affine R} {F : Type*} [Field F] {W : Affine F}

/-- The explicit formula for the `x`-coordinate of `P + Q` when `P ≠ ±Q`. -/
lemma addX_of_X_ne' [DecidableEq F] {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) /
        (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne [DecidableEq F] {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end FormulaPort

namespace Point

section PointPort

variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]

lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne' hn]

lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne' hn]
  grind only [negY]

end PointPort

section AddSubPort

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

variable {F : Type*} [Field F] {W : Affine F}

lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆,
        (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 => exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end AddSubPort

end Point

end WeierstrassCurve.Affine

/- # Part B: point counts (adapted from cslib-frontier, PointCount.lean) -/



/-
# Point counts of Weierstrass curves over finite fields

Over a finite field `F` of odd characteristic, completing the square turns the equation of a
Weierstrass curve `W` into `Y² = g(X)` with the monic cubic
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. The fibre of the affine curve over `x` then has
`1 + χ(g(x))` points, where `χ` is the quadratic character of `F`, and summing over `x` gives
`#E(F) = q + 1 + ∑ₓ χ(g(x))` for `q = #F`.

## Main definitions

* `WeierstrassCurve.cubicPoly α β γ`: the monic cubic `X³ + α X² + β X + γ`.
* `WeierstrassCurve.ofCubic α β γ`: the Weierstrass curve `Y² = X³ + α X² + β X + γ`.
* `WeierstrassCurve.cubicCharSum α β γ`: the character sum `∑ₓ χ(x³ + α x² + β x + γ)`.

## Main results

* `WeierstrassCurve.Affine.natCard_point_eq_one_add_equation`: for `Δ ≠ 0`, the points are the
  point at infinity and the affine solutions of the Weierstrass equation.
* `WeierstrassCurve.Δ_ofCubic`: completing the square preserves the discriminant.
* `WeierstrassCurve.natCard_fiber`: the fibre over `x` has `1 + χ(g(x))` points.
* `WeierstrassCurve.natCard_point_eq`: `#E(F) = q + 1 + ∑ₓ χ(g(x))`.
* `WeierstrassCurve.natCard_point_zmod_two`: over `ZMod 2` there are between `1` and `5` points.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 9.3.4:
  Example 9.69 (p. 346) counts the points of `y² = f(x)` over `ℤ_p` through quadratic residues.
-/



open Polynomial

namespace WeierstrassCurve

/- ### Finiteness and the point count -/

namespace Affine

variable {R : Type*} [CommRing R] [Finite R] (W : Affine R)

/-- The points of a Weierstrass curve over a finite ring form a finite type. -/
instance : Finite W.Point :=
  @Finite.of_equiv _ _ (inferInstanceAs (Finite (Option _))) W.nonsingularPointEquiv.symm

/-- The number of points is one (the point at infinity) plus the number of nonsingular affine
points. -/
theorem natCard_point_eq_one_add_nonsingular :
    Nat.card W.Point = 1 + Nat.card {xy : R × R // W.Nonsingular xy.1 xy.2} := by
  rw [Nat.card_congr W.nonsingularPointEquiv, add_comm]
  exact Finite.card_option

/-- For `Δ ≠ 0`, the number of points is one plus the number of affine solutions of the
Weierstrass equation. -/
theorem natCard_point_eq_one_add_equation (hΔ : W.Δ ≠ 0) :
    Nat.card W.Point = 1 + Nat.card {xy : R × R // W.Equation xy.1 xy.2} := by
  rw [natCard_point_eq_one_add_nonsingular]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    (equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm))

end Affine

/- ### Curves `Y² = g(X)` for a monic cubic `g` -/

section Cubic

variable {R : Type*} [CommRing R]

/-- The monic cubic `X³ + α X² + β X + γ`. -/
def cubicPoly (α β γ : R) : R[X] := X ^ 3 + C α * X ^ 2 + C β * X + C γ

/-- The Weierstrass curve `Y² = X³ + α X² + β X + γ`. -/
def ofCubic (α β γ : R) : WeierstrassCurve R := ⟨0, α, 0, β, γ⟩

variable (α β γ : R)

@[simp] lemma ofCubic_a₁ : (ofCubic α β γ).a₁ = 0 := rfl
@[simp] lemma ofCubic_a₂ : (ofCubic α β γ).a₂ = α := rfl
@[simp] lemma ofCubic_a₃ : (ofCubic α β γ).a₃ = 0 := rfl
@[simp] lemma ofCubic_a₄ : (ofCubic α β γ).a₄ = β := rfl
@[simp] lemma ofCubic_a₆ : (ofCubic α β γ).a₆ = γ := rfl

lemma eval_cubicPoly (x : R) :
    (cubicPoly α β γ).eval x = x ^ 3 + α * x ^ 2 + β * x + γ := by
  simp [cubicPoly]

lemma monic_cubicPoly : (cubicPoly α β γ).Monic := by
  unfold cubicPoly
  monicity!

variable [Nontrivial R]

lemma natDegree_cubicPoly : (cubicPoly α β γ).natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

lemma cubicPoly_ne_zero : cubicPoly α β γ ≠ 0 :=
  (monic_cubicPoly α β γ).ne_zero

end Cubic

/-- The character sum `∑ₓ χ(x³ + α x² + β x + γ)` of the quadratic character `χ` of `F`. -/
def cubicCharSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α β γ : F) : ℤ :=
  ∑ x : F, quadraticChar F ((cubicPoly α β γ).eval x)

/- ### Completing the square -/

section CompleteSquare

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

private lemma four_ne_zero_of_two (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma ofCubic_b₂ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₂ = W.b₂ := by
  have := four_ne_zero_of_two h2
  simp only [b₂, ofCubic_a₁, ofCubic_a₂]
  field_simp
  ring

private lemma ofCubic_b₄ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₄ = W.b₄ := by
  simp only [b₄, ofCubic_a₁, ofCubic_a₃, ofCubic_a₄]
  field_simp
  ring

private lemma ofCubic_b₆ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₆ = W.b₆ := by
  have := four_ne_zero_of_two h2
  simp only [b₆, ofCubic_a₃, ofCubic_a₆]
  field_simp
  ring

private lemma ofCubic_b₈ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₈ = W.b₈ := by
  have h4 := four_ne_zero_of_two h2
  have hb8 : W.b₈ = (W.b₂ * W.b₆ - W.b₄ ^ 2) / 4 := by
    rw [eq_div_iff h4, mul_comm]
    exact W.b_relation
  rw [hb8]
  simp only [b₈, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆]
  field_simp
  ring

/-- Completing the square preserves the discriminant: when `2 ≠ 0`, the curve
`Y² = X³ + (b₂/4) X² + (b₄/2) X + b₆/4` has the discriminant of `W`. -/
theorem Δ_ofCubic (h2 : (2 : F) ≠ 0) : (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).Δ = W.Δ := by
  rw [Δ, Δ, ofCubic_b₂ W h2, ofCubic_b₄ W h2, ofCubic_b₆ W h2, ofCubic_b₈ W h2]

/-- Completing the square: `W.Equation x y ↔ (2y + a₁x + a₃)² = 4 g(x)` with
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
lemma equation_iff_sq_eq (h2 : (2 : F) ≠ 0) (x y : F) :
    W.toAffine.Equation x y ↔
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x := by
  have h4 := four_ne_zero_of_two h2
  have hg : 4 * (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    rw [eval_cubicPoly]
    field_simp
    ring
  rw [Affine.equation_iff, hg]
  simp only [b₂, b₄, b₆]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    apply mul_left_cancel₀ h4
    linear_combination h

end CompleteSquare

/- ### The point count -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of square roots of `a` is `1 + χ(a)`. -/
private lemma natCard_sqrts (hF : ringChar F ≠ 2) (a : F) :
    (Nat.card {z : F // z ^ 2 = a} : ℤ) = 1 + quadraticChar F a := by
  have h := quadraticChar_card_sqrts hF a
  rw [← Nat.card_eq_card_toFinset] at h
  rw [add_comm]
  exact h

/-- The fibre of the affine curve over `x` has `1 + χ(g(x))` points, where
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
theorem natCard_fiber (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F) :
    (Nat.card {y : F // W.toAffine.Equation x y} : ℤ) =
      1 + quadraticChar F ((cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set g := (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x
  have e : {y : F // W.toAffine.Equation x y} ≃ {z : F // z ^ 2 = 4 * g} :=
    Equiv.subtypeEquiv ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.addRight (W.a₁ * x + W.a₃)))
      fun y ↦ by
        rw [equation_iff_sq_eq W h2, add_assoc]
        exact Iff.rfl
  rw [Nat.card_congr e, natCard_sqrts hF, map_mul, show (4 : F) = 2 ^ 2 by norm_num,
    quadraticChar_sq_one' h2, one_mul]

/-- The number of affine solutions of the Weierstrass equation is `q + ∑ₓ χ(g(x))`. -/
theorem natCard_equation (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    (Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} : ℤ) =
      Fintype.card F + cubicCharSum (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ W.toAffine.Equation x y),
    Nat.card_sigma, Nat.cast_sum]
  simp only [natCard_fiber hF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, cubicCharSum]

/-- **Point count.** An elliptic curve over a finite field `F` of odd characteristic has
`q + 1 + ∑ₓ χ(g(x))` points, where `g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
theorem natCard_point_eq (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card W.toAffine.Point : ℤ) =
      Fintype.card F + 1 + cubicCharSum (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4) := by
  rw [W.toAffine.natCard_point_eq_one_add_equation W.isUnit_Δ.ne_zero, Nat.cast_add,
    natCard_equation hF]
  ring

end Count

/-- Over `ZMod 2` every Weierstrass curve has between `1` and `5` points. -/
theorem natCard_point_zmod_two (W : WeierstrassCurve (ZMod 2)) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5 := by
  have hle : Nat.card {xy : ZMod 2 × ZMod 2 // W.toAffine.Nonsingular xy.1 xy.2} ≤ 4 := by
    have h := Finite.card_subtype_le fun xy : ZMod 2 × ZMod 2 ↦ W.toAffine.Nonsingular xy.1 xy.2
    rwa [Nat.card_prod, Nat.card_zmod] at h
  rw [W.toAffine.natCard_point_eq_one_add_nonsingular]
  omega

end WeierstrassCurve

/- # Part C: Manin heights (adapted from cslib-frontier, ManinHeight.lean) -/



/-
# Heights of primitive polynomial triples

Manin's proof of Hasse's bound measures points of a quadratic twist by degrees of polynomial
triples. A triple `w : Fin 3 → k[X]` is primitive if no prime divides all three components, and
its height is the largest degree of a component. Proportional primitive triples have the same
height; the symmetric product of two coprime pairs is primitive, of height the sum of the
heights of the pairs; and the add-sub map of an elliptic curve over `k`, applied to a primitive
triple over `k[X]`, gives a primitive triple of twice the height.

## Main definitions

* `WeierstrassCurve.Manin.IsPrimTriple`: no prime divides all three components.
* `WeierstrassCurve.Manin.hgt`: the largest degree of a component.
* `WeierstrassCurve.Manin.sym2Pair`: the symmetric product `(r r', r s' + s r', s s')`.

## Main results

* `WeierstrassCurve.Manin.hgt_eq_of_smul_eq`: proportional primitive triples have equal heights.
* `WeierstrassCurve.Manin.isPrim_sym2Pair`, `WeierstrassCurve.Manin.hgt_sym2Pair`: the
  symmetric product of coprime pairs.
* `WeierstrassCurve.Manin.isPrim_addSubMap`, `WeierstrassCurve.Manin.hgt_addSubMap`: the add-sub
  map preserves primitivity and doubles the height.

## Implementation notes

This file, `ManinTwist` and `Hasse` adapt Manin's elementary proof of Hasse's bound
[Manin1956]. His §2 (pp. 675–676) follows the heights of a sequence of points on the twist,
obtained from the Frobenius point by adding multiples of the generic point, shows that they satisfy
the recurrence `d (n + 1) + d (n - 1) = 2 d n + 2`, and solves it in closed form. His Lemma 2
(p. 676) is the cancellation count that brings the number of solutions into the height. The Lean
development follows this plan but is not a literal transcription:

* **The recurrence.** It is the parallelogram law `WeierstrassCurve.Manin.parallelogram`. That law
  comes from conjugating Mathlib's add-sub map identity on the twist (`ManinTwist`) and comparing
  heights of primitive triples (this file), rather than from Manin's own computation.
* **The sequence index.** The closed form `WeierstrassCurve.Manin.d_P₁_sub_zsmul_P₀` is stated for
  `P₁ - n • P₀`, with `P₁` the Frobenius point and `P₀` the generic point. Manin's sequence adds
  the generic point, so his index corresponds to `-n`.
* **The cancellation count.** Lemma 2 corresponds to `WeierstrassCurve.Manin.d_P₁_sub_P₀`: the
  reduced denominator of `x(P₁ - P₀) / D` is `∏_c (T - c)^(1 + χ(g(c)))`, of degree `q + S`.
* **Affine points and the point at infinity.** Manin counts the solutions of the congruence
  `y² ≡ g(x)`, which are the affine points; there are `q + S` of them
  (`WeierstrassCurve.natCard_equation`). The Lean endpoints count `W.toAffine.Point`, which also
  contains the point at infinity, so `#E(F) = q + 1 + S` (`WeierstrassCurve.natCard_point_eq`).
* **The quadratic term and characteristic three.** Manin works with a cubic without an `x²` term,
  and removing that term needs `3` to be invertible. Here `g = X³ + α X² + β X + γ` keeps the
  quadratic term, so only odd characteristic is needed (to complete the square), and
  characteristic three is included.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], Izv. Akad. Nauk SSSR
  Ser. Mat. 20:5 (1956), pp. 673–678: §2 (pp. 675–676) and Lemma 2 (p. 676).
* Hasse's bound is Theorem 9.72 of
  [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020] (p. 351), which
  states it without proof.
-/



open Polynomial

namespace WeierstrassCurve

/-- `addSubMap` commutes with base change of the curve. -/
lemma addSubMap_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (f : R →+* S) (i : Fin 3) :
    (W.map f).addSubMap i = MvPolynomial.map f (W.addSubMap i) := by
  fin_cases i <;> simp [addSubMap, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

namespace Manin

variable {k : Type*} [Field k]

/-- A triple over `k[X]` is primitive if no prime divides all three components. -/
def IsPrimTriple (w : Fin 3 → k[X]) : Prop := ∀ π : k[X], Prime π → ¬ ∀ i, π ∣ w i

/-- The height of a triple over `k[X]`: the largest degree of a component. -/
def hgt (w : Fin 3 → k[X]) : ℕ := Finset.univ.sup fun i ↦ (w i).natDegree

/-- The symmetric product `(r r', r s' + s r', s s')` of the pairs `(r, s)` and `(r', s')`. -/
def sym2Pair (r s r' s' : k[X]) : Fin 3 → k[X] := ![r * r', r * s' + s * r', s * s']

/- ### The height of a triple -/

lemma natDegree_le_hgt (w : Fin 3 → k[X]) (i : Fin 3) : (w i).natDegree ≤ hgt w :=
  Finset.le_sup (f := fun i ↦ (w i).natDegree) (Finset.mem_univ i)

lemma hgt_le_iff {w : Fin 3 → k[X]} {n : ℕ} : hgt w ≤ n ↔ ∀ i, (w i).natDegree ≤ n := by
  simp [hgt, Finset.sup_le_iff]

lemma exists_natDegree_eq_hgt (w : Fin 3 → k[X]) : ∃ i, (w i).natDegree = hgt w := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (w i).natDegree)
  exact ⟨i, hi.symm⟩

lemma hgt_eq_of_le_of_le {w : Fin 3 → k[X]} {n : ℕ} (hle : ∀ i, (w i).natDegree ≤ n)
    (hge : ∃ i, n ≤ (w i).natDegree) : hgt w = n := by
  obtain ⟨i, hi⟩ := hge
  exact le_antisymm (hgt_le_iff.2 hle) (hi.trans (natDegree_le_hgt w i))

/- ### Primitive triples -/

/-- A triple is primitive iff every common divisor of its components is a unit. -/
lemma isPrimTriple_iff {w : Fin 3 → k[X]} :
    IsPrimTriple w ↔ ∀ d : k[X], (∀ i, d ∣ w i) → IsUnit d := by
  constructor
  · intro hw d hd
    by_contra hu
    by_cases h0 : d = 0
    · subst h0
      exact hw X prime_X fun i ↦ (zero_dvd_iff.1 (hd i)) ▸ dvd_zero X
    · obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
      exact hw π hπ.prime fun i ↦ hπd.trans (hd i)
  · intro h π hπ hdvd
    exact hπ.not_isUnit (h π hdvd)

private lemma natDegree_mul_of_isUnit {a : k[X]} (ha : IsUnit a) (p : k[X]) :
    (a * p).natDegree = p.natDegree := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 ha
  exact natDegree_C_mul hr.ne_zero

/-- Primitive triples that are proportional over `RatFunc k` have the same height. -/
theorem hgt_eq_of_smul_eq {v w : Fin 3 → k[X]} (hv : IsPrimTriple v) (hw : IsPrimTriple w)
    {t : RatFunc k} (h : t • (fun i ↦ algebraMap k[X] (RatFunc k) (v i)) =
      fun i ↦ algebraMap k[X] (RatFunc k) (w i)) :
    hgt v = hgt w := by
  have hb : algebraMap k[X] (RatFunc k) t.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 t.denom_ne_zero
  have hab : IsCoprime t.num t.denom := RatFunc.isCoprime_num_denom t
  have key : ∀ i, t.num * v i = t.denom * w i := by
    intro i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [← RatFunc.num_div_denom t, div_mul_eq_mul_div, div_eq_iff hb] at hi
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_mul, hi, mul_comm]
  have hbu : IsUnit t.denom := isPrimTriple_iff.1 hv _ fun i ↦
    hab.symm.dvd_of_dvd_mul_left (Dvd.intro _ (key i).symm)
  have hau : IsUnit t.num := isPrimTriple_iff.1 hw _ fun i ↦
    hab.dvd_of_dvd_mul_left (Dvd.intro _ (key i))
  unfold hgt
  congr 1
  funext i
  rw [← natDegree_mul_of_isUnit hau, key i, natDegree_mul_of_isUnit hbu]

/- ### The symmetric product of two coprime pairs -/

/-- The symmetric product of two coprime pairs is primitive. -/
theorem isPrim_sym2Pair {r s r' s' : k[X]} (h : IsCoprime r s) (h' : IsCoprime r' s') :
    IsPrimTriple (sym2Pair r s r' s') := by
  intro π hπ hdvd
  have h0 : π ∣ r * r' := hdvd 0
  have h1 : π ∣ r * s' + s * r' := hdvd 1
  have h2 : π ∣ s * s' := hdvd 2
  rcases hπ.dvd_or_dvd h0 with hr | hr'
  · have hs : ¬ π ∣ s := fun hs ↦ hπ.not_isUnit (h.isUnit_of_dvd' hr hs)
    have hs' : π ∣ s' := (hπ.dvd_or_dvd h2).resolve_left hs
    have hsr' : π ∣ s * r' := (dvd_add_right (dvd_mul_of_dvd_left hr s')).1 h1
    exact hπ.not_isUnit (h'.isUnit_of_dvd' ((hπ.dvd_or_dvd hsr').resolve_left hs) hs')
  · have hs' : ¬ π ∣ s' := fun hs' ↦ hπ.not_isUnit (h'.isUnit_of_dvd' hr' hs')
    have hs : π ∣ s := (hπ.dvd_or_dvd h2).resolve_right hs'
    have hrs' : π ∣ r * s' := (dvd_add_left (dvd_mul_of_dvd_left hs r')).1 h1
    exact hπ.not_isUnit (h.isUnit_of_dvd' ((hπ.dvd_or_dvd hrs').resolve_right hs') hs)

/-- For a coprime pair, a coefficient at `max (deg r) (deg s)` is nonzero. -/
private lemma coeff_max_ne_zero {r s : k[X]} (h : IsCoprime r s) :
    r.coeff (max r.natDegree s.natDegree) ≠ 0 ∨ s.coeff (max r.natDegree s.natDegree) ≠ 0 := by
  by_cases hs : s = 0
  · subst hs
    left
    rw [natDegree_zero, max_eq_left (Nat.zero_le _)]
    exact mt leadingCoeff_eq_zero.1 (isCoprime_zero_right.1 h).ne_zero
  by_cases hr : r = 0
  · subst hr
    right
    rw [natDegree_zero, max_eq_right (Nat.zero_le _)]
    exact mt leadingCoeff_eq_zero.1 hs
  rcases le_total r.natDegree s.natDegree with hle | hle
  · right
    rw [max_eq_right hle]
    exact mt leadingCoeff_eq_zero.1 hs
  · left
    rw [max_eq_left hle]
    exact mt leadingCoeff_eq_zero.1 hr

/-- The product of two nonzero linear forms `(a Z + b)(a' Z + b')` is nonzero. -/
private lemma coeffs_mul_ne_zero {a b a' b' : k} (h : a ≠ 0 ∨ b ≠ 0) (h' : a' ≠ 0 ∨ b' ≠ 0) :
    a * a' ≠ 0 ∨ a * b' + b * a' ≠ 0 ∨ b * b' ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  rcases h with ha | hb <;> rcases h' with ha' | hb' <;> simp_all

/-- The height of the symmetric product of two coprime pairs is the sum of their heights. -/
theorem hgt_sym2Pair {r s r' s' : k[X]} (h : IsCoprime r s) (h' : IsCoprime r' s') :
    hgt (sym2Pair r s r' s') =
      max r.natDegree s.natDegree + max r'.natDegree s'.natDegree := by
  set n := max r.natDegree s.natDegree
  set n' := max r'.natDegree s'.natDegree
  have hr : r.natDegree ≤ n := le_max_left _ _
  have hs : s.natDegree ≤ n := le_max_right _ _
  have hr' : r'.natDegree ≤ n' := le_max_left _ _
  have hs' : s'.natDegree ≤ n' := le_max_right _ _
  have hmul : ∀ {p q : k[X]}, p.natDegree ≤ n → q.natDegree ≤ n' →
      (p * q).natDegree ≤ n + n' := fun hp hq ↦ natDegree_mul_le.trans (add_le_add hp hq)
  apply hgt_eq_of_le_of_le
  · intro i
    fin_cases i
    · exact hmul hr hr'
    · exact natDegree_add_le_of_degree_le (hmul hr hs') (hmul hs hr')
    · exact hmul hs hs'
  · rcases coeffs_mul_ne_zero (coeff_max_ne_zero h) (coeff_max_ne_zero h') with h0 | h1 | h2
    · refine ⟨0, le_natDegree_of_ne_zero ?_⟩
      change (r * r').coeff (n + n') ≠ 0
      rwa [coeff_mul_add_eq_of_natDegree_le hr hr']
    · refine ⟨1, le_natDegree_of_ne_zero ?_⟩
      change (r * s' + s * r').coeff (n + n') ≠ 0
      rwa [coeff_add, coeff_mul_add_eq_of_natDegree_le hr hs',
        coeff_mul_add_eq_of_natDegree_le hs hr']
    · refine ⟨2, le_natDegree_of_ne_zero ?_⟩
      change (s * s').coeff (n + n') ≠ 0
      rwa [coeff_mul_add_eq_of_natDegree_le hs hs']

/- ### The add-sub map doubles the height -/

/-- A homogeneous polynomial of degree `n` over `k`, evaluated at a triple over `k[X]`, has
degree at most `n * hgt w`. -/
private lemma natDegree_eval₂_C_le {P : MvPolynomial (Fin 3) k} {n : ℕ} (hP : P.IsHomogeneous n)
    (w : Fin 3 → k[X]) : (MvPolynomial.eval₂ C w P).natDegree ≤ n * hgt w := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have hn : n = ∑ i, d i := by
    rw [hP.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  calc ∑ i, (w i ^ d i).natDegree ≤ ∑ i, d i * hgt w :=
        Finset.sum_le_sum fun i _ ↦
          natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_le_hgt w i))
    _ = n * hgt w := by rw [← Finset.sum_mul, hn]

/-- The coefficient at `T ^ (n * H)` of a homogeneous polynomial of degree `n` over `k`,
evaluated at a triple of polynomials of degree at most `H`, is its value at the coefficients at
`T ^ H`. -/
private lemma coeff_eval₂_C_of_isHomogeneous {P : MvPolynomial (Fin 3) k} {n : ℕ}
    (hP : P.IsHomogeneous n) {w : Fin 3 → k[X]} {H : ℕ} (hw : ∀ i, (w i).natDegree ≤ H) :
    (MvPolynomial.eval₂ C w P).coeff (n * H) =
      MvPolynomial.eval (fun i ↦ (w i).coeff H) P := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', finsetSum_coeff]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn : n = ∑ i, d i := by
    rw [hP.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  have hp : ∀ i, (w i ^ d i).natDegree ≤ d i * H := fun i ↦
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hw i))
  rw [coeff_C_mul, Fin.prod_univ_three, Fin.prod_univ_three, hn, Fin.sum_univ_three, add_mul,
    add_mul, coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (add_le_add (hp 0) (hp 1)))
      (hp 2), coeff_mul_add_eq_of_natDegree_le (hp 0) (hp 1), coeff_pow_of_natDegree_le (hw 0),
    coeff_pow_of_natDegree_le (hw 1), coeff_pow_of_natDegree_le (hw 2)]

/-- The coefficients at `T ^ hgt w` of a primitive triple are not all zero. -/
private lemma coeff_hgt_ne_zero {w : Fin 3 → k[X]} (hw : IsPrimTriple w) :
    (fun i ↦ (w i).coeff (hgt w)) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := exists_natDegree_eq_hgt w
  have hwi : w i = 0 := by
    rw [← leadingCoeff_eq_zero, leadingCoeff, hi]
    exact congrFun h0 i
  have hH : hgt w = 0 := by rw [← hi, hwi, natDegree_zero]
  refine hw X prime_X fun j ↦ ?_
  have hj : w j = 0 := by
    rw [eq_C_of_natDegree_le_zero ((natDegree_le_hgt w j).trans hH.le), ← hH]
    rw [congrFun h0 j, Pi.zero_apply, map_zero]
  rw [hj]
  exact dvd_zero X

/-- The add-sub map of `E.map C` sends primitive triples to primitive triples. -/
theorem isPrim_addSubMap (E : WeierstrassCurve k) (hΔ : E.Δ ≠ 0) {w : Fin 3 → k[X]}
    (hw : IsPrimTriple w) :
    IsPrimTriple fun j ↦ MvPolynomial.eval w ((E.map C).addSubMap j) := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  intro π hπ hdvd
  refine hw π hπ fun i ↦ hπ.dvd_of_dvd_pow (n := 4) ?_
  rw [← addSubMapCoeff_condition (E.map C) w i]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdvd j) _

/-- The add-sub map of `E.map C` doubles the height of a primitive triple. -/
theorem hgt_addSubMap (E : WeierstrassCurve k) (hΔ : E.Δ ≠ 0) {w : Fin 3 → k[X]}
    (hw : IsPrimTriple w) :
    hgt (fun j ↦ MvPolynomial.eval w ((E.map C).addSubMap j)) = 2 * hgt w := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  have hA : ∀ j, MvPolynomial.eval w ((E.map C).addSubMap j) =
      MvPolynomial.eval₂ C w (E.addSubMap j) := fun j ↦ by
    rw [addSubMap_map, MvPolynomial.eval_map]
  apply hgt_eq_of_le_of_le
  · intro j
    rw [hA]
    exact natDegree_eval₂_C_le (isHomogeneous_addSubMap E j) w
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (addSubMap_ne_zero E (coeff_hgt_ne_zero hw))
    refine ⟨j, le_natDegree_of_ne_zero ?_⟩
    rw [hA, coeff_eval₂_C_of_isHomogeneous (isHomogeneous_addSubMap E j) (natDegree_le_hgt w)]
    exact hj

end Manin

end WeierstrassCurve

/- # Part D: the twist and the parallelogram law (adapted from cslib-frontier, ManinTwist.lean) -/



/-
# The quadratic twist and Manin's parallelogram law

Let `g = X³ + α X² + β X + γ` over a field `k` and `D = g(T) ∈ k[T]`. The curve
`Y² = X³ + α D X² + β D² X + γ D³` over `k(T)` is the quadratic twist of `Y² = g(X)` by `D`:
`(x, y) ↦ (x / D, y / D²)` identifies it with `D Y² = g(X)`, which contains the generic point
`P₀ = (D T, D²)`. Manin's height of a point is `d P = max (deg r) (deg s)` where `x(P) / D = r / s`
in lowest terms (and `d 0 = 0`). It satisfies the exact parallelogram law
`d (P + Q) + d (P - Q) = 2 d P + 2 d Q`. The proof conjugates Stoll's identity
`WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x` on the twist by
`Λ = diag(1, D, D²)`, which turns it into the add-sub map of `Y² = g(X)` applied to primitive
triples over `k[T]`, and then compares heights.

## Main definitions

* `WeierstrassCurve.Manin.twistPoly`, `WeierstrassCurve.Manin.twist`: the twist over `k[T]` and
  over `k(T)`.
* `WeierstrassCurve.Manin.P₀`: the point `(D T, D²)` of the twist.
* `WeierstrassCurve.Manin.xPair`, `WeierstrassCurve.Manin.d`: the reduced pair of `x / D` and
  Manin's height.

## Main results

* `WeierstrassCurve.Manin.d_P₀`: `d P₀ = 1`.
* `WeierstrassCurve.Manin.parallelogram`: `d (P + Q) + d (P - Q) = 2 d P + 2 d Q`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2. The implementation
  notes of `ManinHeight` explain how this development follows it.
-/



open Polynomial

namespace WeierstrassCurve.Manin

variable {k : Type*} [Field k]

/- ### The twist and the point `P₀` -/

/-- The twist `Y² = X³ + α D X² + β D² X + γ D³` over `k[T]`, where `D = g(T)` for
`g = X³ + α X² + β X + γ`. -/
def twistPoly (α β γ : k) : WeierstrassCurve k[X] :=
  ⟨0, C α * cubicPoly α β γ, 0, C β * cubicPoly α β γ ^ 2, C γ * cubicPoly α β γ ^ 3⟩

/-- The twist over `k(T) = RatFunc k`. -/
def twist (α β γ : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly α β γ).map (algebraMap k[X] (RatFunc k))

variable (α β γ : k)

@[simp] lemma twistPoly_a₁ : (twistPoly α β γ).a₁ = 0 := rfl
@[simp] lemma twistPoly_a₂ : (twistPoly α β γ).a₂ = C α * cubicPoly α β γ := rfl
@[simp] lemma twistPoly_a₃ : (twistPoly α β γ).a₃ = 0 := rfl
@[simp] lemma twistPoly_a₄ : (twistPoly α β γ).a₄ = C β * cubicPoly α β γ ^ 2 := rfl
@[simp] lemma twistPoly_a₆ : (twistPoly α β γ).a₆ = C γ * cubicPoly α β γ ^ 3 := rfl

/-- The discriminant of the twist is `D⁶` times that of `Y² = g(X)`. -/
lemma twistPoly_Δ : (twistPoly α β γ).Δ = cubicPoly α β γ ^ 6 * C (ofCubic α β γ).Δ := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄,
    twistPoly_a₆, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆, map_add, map_sub,
    map_mul, map_neg, map_pow, map_ofNat, map_zero]
  ring

/-- `(D T, D²)` lies on the twist over `k[T]`. -/
lemma equation_P₀ :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X) (cubicPoly α β γ ^ 2) := by
  rw [Affine.equation_iff]
  simp only [twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄, twistPoly_a₆]
  unfold cubicPoly
  ring

variable {α β γ}

lemma twistPoly_Δ_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) : (twistPoly α β γ).Δ ≠ 0 := by
  rw [twistPoly_Δ]
  exact mul_ne_zero (pow_ne_zero _ (cubicPoly_ne_zero α β γ)) (C_ne_zero.2 hΔ)

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)` when `Δ ≠ 0`. -/
lemma nonsingular_of_equation (hΔ : (ofCubic α β γ).Δ ≠ 0) {x y : k[X]}
    (h : (twistPoly α β γ).toAffine.Equation x y) :
    (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  ((twistPoly α β γ).toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (twistPoly_Δ_ne_zero hΔ)).1 h)

variable (α β γ) in
open scoped Classical in
/-- The point `P₀ = (D T, D²)` of the twist (`0` if these coordinates are singular, which does
not happen when `Δ ≠ 0`, see `P₀_eq`). -/
def P₀ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) (cubicPoly α β γ * X))
      (algebraMap k[X] (RatFunc k) (cubicPoly α β γ ^ 2)) then .some _ _ h else .zero

lemma P₀_eq (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₀ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₀ α β γ)) := by
  rw [P₀, dif_pos (nonsingular_of_equation hΔ (equation_P₀ α β γ))]

/- ### Manin's height -/

/-- The reduced pair `(num, denom)` of `x / D` for an affine point `(x, y)` of the twist, and
`(1, 0)` for the point at infinity. -/
def xPair : (twist α β γ).toAffine.Point → k[X] × k[X]
  | .zero => (1, 0)
  | .some x _ _ => ((x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).num,
      (x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).denom)

/-- Manin's height of a point of the twist: `max (deg r) (deg s)` for `x / D = r / s` in lowest
terms, and `0` at infinity. -/
def d (P : (twist α β γ).toAffine.Point) : ℕ := max (xPair P).1.natDegree (xPair P).2.natDegree

lemma xPair_some {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y) :
    xPair (.some x y h) = ((x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).num,
      (x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).denom) := by
  simp only [xPair]

lemma isCoprime_xPair (P : (twist α β γ).toAffine.Point) :
    IsCoprime (xPair P).1 (xPair P).2 := by
  cases P with
  | zero => exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom _

lemma algebraMap_cubicPoly_ne_zero (α β γ : k) :
    algebraMap k[X] (RatFunc k) (cubicPoly α β γ) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (cubicPoly_ne_zero α β γ)

/-- The height of an affine point of the twist depends only on `x / D`. -/
lemma d_some_eq_of_div {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y)
    {r : RatFunc k} (hx : x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ) = r) :
    d (.some x y h) = max r.num.natDegree r.denom.natDegree := by
  rw [d, xPair_some, hx]

/-- A point with x-coordinate `D f` for a polynomial `f` has height `deg f`. -/
lemma d_some_of_x_eq {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y) (f : k[X])
    (hx : x = algebraMap k[X] (RatFunc k) (cubicPoly α β γ * f)) :
    d (.some x y h) = f.natDegree := by
  rw [d, xPair_some, hx, map_mul, mul_div_cancel_left₀ _ (algebraMap_cubicPoly_ne_zero α β γ),
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

/-- `d P₀ = 1`. -/
theorem d_P₀ (hΔ : (ofCubic α β γ).Δ ≠ 0) : d (P₀ α β γ) = 1 := by
  rw [P₀_eq hΔ, d_some_of_x_eq _ X rfl, natDegree_X]

/- ### The parallelogram law -/

/-- The components of `addSubMap` are homogeneous quadratics. -/
private lemma eval₂_smul_addSubMap {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (c : S) (v : Fin 3 → S) (j : Fin 3) :
    MvPolynomial.eval₂ f (c • v) (W.addSubMap j) =
      c ^ 2 * MvPolynomial.eval₂ f v (W.addSubMap j) := by
  fin_cases j <;> simp [addSubMap] <;> ring

variable (α β γ) in
/-- The diagonal `![1, D, D²]` of the conjugation `Λ` between the twist and `Y² = g(X)`. -/
private def twistScale : Fin 3 → RatFunc k :=
  ![1, algebraMap k[X] (RatFunc k) (cubicPoly α β γ),
    algebraMap k[X] (RatFunc k) (cubicPoly α β γ) ^ 2]

variable (α β γ) in
/-- The add-sub map of `Y² = g(X)` at `Λ u` is `Λ` applied to the add-sub map of the twist at
`u`. -/
private lemma eval₂_addSubMap_twistScale (u : Fin 3 → RatFunc k) (j : Fin 3) :
    MvPolynomial.eval₂ ((algebraMap k[X] (RatFunc k)).comp C)
        (fun i ↦ twistScale α β γ i * u i) ((ofCubic α β γ).addSubMap j) =
      twistScale α β γ j * MvPolynomial.eval u ((twist α β γ).addSubMap j) := by
  rw [twist, addSubMap_map, MvPolynomial.eval_map]
  fin_cases j <;> simp [addSubMap, twistScale, b₂, b₄, b₆, b₈, map_ofNat] <;> ring

/-- `(xRep P 0, D · xRep P 1)` is a nonzero multiple of the reduced pair `xPair P`. -/
private lemma exists_xRep_eq (P : (twist α β γ).toAffine.Point) :
    ∃ l : RatFunc k, l ≠ 0 ∧ P.xRep 0 = l * algebraMap k[X] (RatFunc k) (xPair P).1 ∧
      algebraMap k[X] (RatFunc k) (cubicPoly α β γ) * P.xRep 1 =
        l * algebraMap k[X] (RatFunc k) (xPair P).2 := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by simp [← Affine.Point.zero_def, xPair],
      by simp [← Affine.Point.zero_def, xPair]⟩
  | some x y h =>
    simp only [Affine.Point.xRep_some, xPair_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    have hD := algebraMap_cubicPoly_ne_zero α β γ
    have hx : x = algebraMap k[X] (RatFunc k) (cubicPoly α β γ) *
        (x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)) := by field_simp
    generalize x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ) = z at hx ⊢
    have hb : algebraMap k[X] (RatFunc k) z.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (RatFunc.denom_ne_zero _)
    refine ⟨algebraMap k[X] (RatFunc k) (cubicPoly α β γ) / algebraMap k[X] (RatFunc k) z.denom,
      div_ne_zero hD hb, ?_, ?_⟩
    · rw [hx]
      conv_lhs => rw [← RatFunc.num_div_denom z]
      field_simp
    · field_simp

/-- `Λ · sym2x P Q` is a nonzero multiple of the primitive triple
`sym2Pair (xPair P) (xPair Q)`. -/
private lemma exists_twistScale_sym2x (P Q : (twist α β γ).toAffine.Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧ (fun i ↦ twistScale α β γ i * P.sym2x Q i) =
      c • fun i ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair P).1 (xPair P).2 (xPair Q).1 (xPair Q).2 i) := by
  obtain ⟨l, hl, h0, h1⟩ := exists_xRep_eq P
  obtain ⟨l', hl', h0', h1'⟩ := exists_xRep_eq Q
  refine ⟨l * l', mul_ne_zero hl hl', ?_⟩
  funext i
  fin_cases i
  · simp [twistScale, Affine.Point.sym2x_eq, sym2Pair, h0, h0']
    ring
  · simp only [twistScale, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Affine.Point.sym2x_eq, Nat.succ_eq_add_one, Nat.reduceAdd, sym2Pair, Pi.smul_apply, map_add,
      map_mul, smul_eq_mul]
    linear_combination Q.xRep 0 * h1 + P.xRep 0 * h1' +
      l' * algebraMap k[X] (RatFunc k) (xPair Q).2 * h0 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h0'
  · simp only [twistScale, Fin.reduceFinMk, Matrix.cons_val, Affine.Point.sym2x_eq,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sym2Pair, Pi.smul_apply, map_mul,
      smul_eq_mul]
    linear_combination (algebraMap k[X] (RatFunc k) (cubicPoly α β γ) * Q.xRep 1) * h1 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h1'

open scoped Classical in
/-- Stoll's identity conjugated by `Λ`: the add-sub map of `Y² = g(X)` over `k[T]`, applied to
the triple of `(P, Q)`, is proportional to the triple of `(P + Q, P - Q)`. -/
private lemma exists_smul_eq_addSubMap (P Q : (twist α β γ).toAffine.Point) :
    ∃ s : RatFunc k, s • (fun j ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair (P + Q)).1 (xPair (P + Q)).2 (xPair (P - Q)).1 (xPair (P - Q)).2 j)) =
      fun j ↦ algebraMap k[X] (RatFunc k) (MvPolynomial.eval
        (sym2Pair (xPair P).1 (xPair P).2 (xPair Q).1 (xPair Q).2)
        (((ofCubic α β γ).map C).addSubMap j)) := by
  obtain ⟨t, -, hts⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  obtain ⟨c, hc, hcS⟩ := exists_twistScale_sym2x P Q
  obtain ⟨c', -, hcS'⟩ := exists_twistScale_sym2x (P + Q) (P - Q)
  set w := sym2Pair (xPair P).1 (xPair P).2 (xPair Q).1 (xPair Q).2
  set v := sym2Pair (xPair (P + Q)).1 (xPair (P + Q)).2 (xPair (P - Q)).1 (xPair (P - Q)).2
  refine ⟨t * c' / c ^ 2, funext fun j ↦ ?_⟩
  have key : algebraMap k[X] (RatFunc k)
      (MvPolynomial.eval w (((ofCubic α β γ).map C).addSubMap j)) * c ^ 2 =
      t * c' * algebraMap k[X] (RatFunc k) (v j) := by
    rw [addSubMap_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left, mul_comm,
      ← eval₂_smul_addSubMap]
    have h1 : (algebraMap k[X] (RatFunc k)) ∘ w = fun i ↦ algebraMap k[X] (RatFunc k) (w i) :=
      rfl
    rw [h1, ← hcS, eval₂_addSubMap_twistScale, ← congrFun hts j]
    have h2 := congrFun hcS' j
    simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [mul_assoc t, ← h2]
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc), key]

open scoped Classical in
/-- **Manin's parallelogram law.** On the twist, `d (P + Q) + d (P - Q) = 2 d P + 2 d Q` for all
points `P` and `Q`. -/
theorem parallelogram (hΔ : (ofCubic α β γ).Δ ≠ 0) (P Q : (twist α β γ).toAffine.Point) :
    d (P + Q) + d (P - Q) = 2 * d P + 2 * d Q := by
  obtain ⟨s, hs⟩ := exists_smul_eq_addSubMap P Q
  have hw := isPrim_sym2Pair (isCoprime_xPair P) (isCoprime_xPair Q)
  have h := hgt_eq_of_smul_eq
    (isPrim_sym2Pair (isCoprime_xPair (P + Q)) (isCoprime_xPair (P - Q)))
    (isPrim_addSubMap (ofCubic α β γ) hΔ hw) hs
  rw [hgt_addSubMap _ hΔ hw, hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _),
    hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _)] at h
  simp only [d]
  omega

end WeierstrassCurve.Manin

/- # Part E: Hasse's bound (adapted from cslib-frontier, Hasse.lean) -/



/-
# Hasse's bound via Manin's proof

Let `F` be a finite field of odd characteristic with `q` elements, let
`g = X³ + α X² + β X + γ` over `F` with `Δ ≠ 0`, and let `S = ∑ₓ χ(g(x))`
(`WeierstrassCurve.cubicCharSum`). On the twist of `Y² = g(X)` over `F(T)`
(`WeierstrassCurve.Manin.twist`), the Frobenius point `P₁ = (D T^q, D^((q+3)/2))` has height `q`
and `P₁ - P₀` has height `q + 1 + S`, where `D = g(T)`. The parallelogram law and `d P₀ = 1` then
force `d (P₁ - n • P₀) = n² + S n + q` for every integer `n`. Heights are nonnegative and `q` is
odd, so `S² ≤ 4 q`. Together with the point count `#E(F) = q + 1 + S`
(`WeierstrassCurve.natCard_point_eq`) this is Hasse's bound. The argument is Manin's elementary
proof [Manin1956]; the implementation notes of `ManinHeight` map its steps to this development.

The height of `P₁ - P₀` comes from the group law: `x(P₁ - P₀) / D = N / (T^q - T)²` with
`N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` and `m = q / 2`. Since `T^q - T = ∏_c (T - c)`,
the reduced denominator is `∏_c (T - c)^(1 + χ(g(c)))`; the exponent of each factor is read off
from Euler's criterion `g(c)^m = χ(g(c))` and from the simple roots of `g`.

## Main definitions

* `WeierstrassCurve.Manin.P₁`: the Frobenius point of the twist.

## Main results

* `WeierstrassCurve.Manin.d_P₁_sub_P₀`: `d (P₁ - P₀) = q + 1 + S`.
* `WeierstrassCurve.Manin.d_P₁_sub_zsmul_P₀`: `d (P₁ - n • P₀) = n² + S n + q`.
* `WeierstrassCurve.cubicCharSum_sq_le`: `S² ≤ 4 q`.
* `WeierstrassCurve.hasse_bound`: `(#E(F) - (q + 1))² ≤ 4 q` for every elliptic curve over a
  finite field of odd characteristic.
* `WeierstrassCurve.abs_natCard_point_sub_le`: `|#E(F) - (q + 1)| ≤ 2 √q`.
* `WeierstrassCurve.hasse_bound_zmod`: `p + 1 - 2 √p ≤ #E(ZMod p) ≤ p + 1 + 2 √p` for every
  prime `p`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2 (pp. 675–676) and
  Lemma 2 (p. 676).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Theorem 9.72
  (p. 351), which states the bound over `ZMod p` without proof.
-/



open Polynomial

namespace WeierstrassCurve.Manin

/- ### Two facts about integer sequences -/

/-- Two functions `ℤ → ℤ` that satisfy `f (m + 1) + f (m - 1) = 2 f m + 2` and agree at `0` and
`1` agree everywhere. -/
private lemma eq_of_rec {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ m, f (m + 1) + f (m - 1) = 2 * f m + 2)
    (hg : ∀ m, g (m + 1) + g (m - 1) = 2 * g m + 2) (n : ℤ) : f n = g n := by
  suffices h : f n = g n ∧ f (n + 1) = g (n + 1) from h.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have a := hf ((i : ℤ) + 1)
    have b := hg ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at a b
    omega
  | pred i ih =>
    rw [sub_add_cancel]
    refine ⟨?_, ih.1⟩
    have a := hf (-(i : ℤ))
    have b := hg (-(i : ℤ))
    omega

/-- An integer quadratic `n² + S n + q` with `q` odd that is nonnegative on `ℤ` has `S² ≤ 4 q`.
For `S = 2 k` evaluate at `-k`; for `S = 2 k + 1` evaluate at `-(k + 1)`, which gives
`k (k + 1) ≤ q`, and `k (k + 1)` is even while `q` is odd. -/
private lemma sq_le_of_forall_nonneg {q S : ℤ} (hq : Odd q)
    (h : ∀ n : ℤ, 0 ≤ n ^ 2 + S * n + q) : S ^ 2 ≤ 4 * q := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' S
  · have := h (-k)
    nlinarith
  · have h1 := h (-(k + 1))
    have hle : k * (k + 1) ≤ q := by nlinarith
    have hne : k * (k + 1) ≠ q := fun he ↦
      Int.not_even_iff_odd.2 hq (he ▸ Int.even_mul_succ_self k)
    have hlt : k * (k + 1) < q := lt_of_le_of_ne hle hne
    nlinarith

/- ### Simple roots of the cubic and reduced fractions -/

section SimpleRoots

variable {k : Type*} [Field k] {α β γ : k}

/-- If `Δ ≠ 0`, the roots of `g` are simple: `g'(c) ≠ 0` at every root `c`. This is the
nonsingularity of `Y² = g(X)` at `(c, 0)`. -/
lemma derivative_cubicPoly_eval_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) {c : k}
    (hc : (cubicPoly α β γ).IsRoot c) : (derivative (cubicPoly α β γ)).eval c ≠ 0 := by
  have heq : (ofCubic α β γ).toAffine.Equation c 0 := by
    rw [Affine.equation_iff]
    have := hc.eq_zero
    rw [eval_cubicPoly] at this
    simp only [ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆]
    linear_combination -this
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 heq
  rw [Affine.nonsingular_iff] at hns
  have hd : (derivative (cubicPoly α β γ)).eval c = 3 * c ^ 2 + 2 * α * c + β := by
    simp [cubicPoly]
    ring
  rw [hd]
  simpa [eq_comm] using hns.2

/-- If `Δ ≠ 0`, every root of `g` has multiplicity at most one. -/
lemma rootMultiplicity_cubicPoly_le_one (hΔ : (ofCubic α β γ).Δ ≠ 0) (c : k) :
    (cubicPoly α β γ).rootMultiplicity c ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (cubicPoly_ne_zero α β γ)] at h
  exact derivative_cubicPoly_eval_ne_zero hΔ h.1 h.2

/-- If `x = M / H` with `M` and `H` nonzero and coprime, then the reduced numerator and
denominator of `x` have the degrees of `M` and `H`. -/
private lemma natDegree_num_denom_of_eq_div {x : RatFunc k} {M H : k[X]} (hM : M ≠ 0)
    (hH : H ≠ 0) (hMH : IsCoprime M H)
    (hx : x = algebraMap k[X] (RatFunc k) M / algebraMap k[X] (RatFunc k) H) :
    x.num.natDegree = M.natDegree ∧ x.denom.natDegree = H.natDegree := by
  have e : x.num * H = M * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hH).2 hx
  have h1 : x.denom ∣ H :=
    (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨M, by rw [e, mul_comm]⟩
  have h2 : H ∣ x.denom := hMH.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← e, mul_comm]⟩
  have hdeg : x.denom.natDegree = H.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2))
  refine ⟨?_, hdeg⟩
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact div_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hM)
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hH)
  have := congrArg natDegree e
  rw [natDegree_mul (RatFunc.num_ne_zero hx0) hH, natDegree_mul hM (RatFunc.denom_ne_zero x),
    hdeg] at this
  omega

end SimpleRoots

/- ### The Frobenius point `P₁` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F]

/-- `D^q = g(T^q)` over `F`, where `q = |F|`. -/
private lemma cubicPoly_pow_card (α β γ : F) :
    cubicPoly α β γ ^ Fintype.card F = (X ^ Fintype.card F) ^ 3 +
      C α * (X ^ Fintype.card F) ^ 2 + C β * X ^ Fintype.card F + C γ := by
  rw [← FiniteField.expand_card]
  simp [cubicPoly]

/-- `P₁ = (D T^q, D^((q+3)/2))` lies on the twist over `F[T]`, since `D^q = g(T^q)`. -/
lemma equation_P₁ (hF : ringChar F ≠ 2) (α β γ : F) :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X ^ Fintype.card F)
      (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2)) := by
  have hodd : (Fintype.card F + 3) / 2 * 2 = Fintype.card F + 3 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  rw [Affine.equation_iff]
  simp only [twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄, twistPoly_a₆]
  rw [← pow_mul, hodd]
  linear_combination cubicPoly α β γ ^ 3 * cubicPoly_pow_card α β γ

variable {α β γ : F}

variable (α β γ) in
open scoped Classical in
/-- The Frobenius point `P₁ = (D T^q, D^((q+3)/2))` of the twist (`0` if these coordinates are
singular, which does not happen in odd characteristic when `Δ ≠ 0`, see `P₁_eq`). -/
def P₁ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F))
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2))) then
    .some _ _ h
  else .zero

lemma P₁_eq (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₁ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₁ hF α β γ)) := by
  rw [P₁, dif_pos (nonsingular_of_equation hΔ (equation_P₁ hF α β γ))]

/-- `d P₁ = q`. -/
theorem d_P₁ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    d (P₁ α β γ) = Fintype.card F := by
  rw [P₁_eq hF hΔ, d_some_of_x_eq _ (X ^ Fintype.card F) rfl, natDegree_X_pow]

/- ### The height of `P₁ - P₀` -/

/-- `X ^ q - X = ∏ c, (X - C c)` over `F`. -/
private lemma X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroots := FiniteField.roots_X_pow_card_sub_X F
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have hcard : (X ^ Fintype.card F - X : F[X]).roots.card =
      (X ^ Fintype.card F - X : F[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq F h1, Finset.card_val, Finset.card_univ]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard, hroots]
  rfl

/-- Every `X - C c` divides `X ^ q - X`. -/
private lemma X_sub_C_dvd_X_pow_card_sub_X (c : F) :
    X - C c ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

variable (α β γ) in
/-- The numerator `N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` of `x(P₁ - P₀) / D`, where
`m = q / 2`. -/
private def d1Num : F[X] :=
  cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 -
    (C α + X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

variable (α β γ) in
/-- `N = T^(2q+1) + (terms of degree at most 2q)`, using `D^q = g(T^q)`. -/
private lemma d1Num_eq (hF : ringChar F ≠ 2) :
    d1Num α β γ = X ^ (2 * Fintype.card F + 1) + (C β * X ^ Fintype.card F + C γ +
      2 * cubicPoly α β γ ^ (Fintype.card F / 2 + 1) + cubicPoly α β γ +
      X ^ (Fintype.card F + 2) + 2 * C α * X ^ (Fintype.card F + 1) - C α * X ^ 2 - X ^ 3) := by
  have hodd : 2 * (Fintype.card F / 2) + 1 = Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have he : cubicPoly α β γ ^ (2 * (Fintype.card F / 2) + 1) = (X ^ Fintype.card F) ^ 3 +
      C α * (X ^ Fintype.card F) ^ 2 + C β * X ^ Fintype.card F + C γ := by
    rw [hodd]
    exact cubicPoly_pow_card α β γ
  unfold d1Num
  linear_combination he

variable (α β γ) in
/-- `deg N = 2 q + 1`. -/
private lemma natDegree_d1Num (hF : ringChar F ≠ 2) :
    (d1Num α β γ).natDegree = 2 * Fintype.card F + 1 := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h3 : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [d1Num_eq α β γ hF, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  have hD : (cubicPoly α β γ ^ (Fintype.card F / 2 + 1)).natDegree ≤
      3 * (Fintype.card F / 2 + 1) := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_cubicPoly, mul_comm]
  have hc := natDegree_cubicPoly α β γ
  have hsub {f g : F[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
      (f - g).natDegree ≤ n := by
    simpa only [max_self] using natDegree_sub_le_of_le hf hg
  refine lt_of_le_of_lt (b := 2 * Fintype.card F) ?_ (by omega)
  repeat' first
    | with_reducible apply hsub
    | with_reducible apply natDegree_add_le_of_degree_le
  · compute_degree
    omega
  · simp
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat]
    omega
  · omega
  · rw [natDegree_X_pow]
    omega
  · compute_degree
    omega
  · compute_degree
    omega
  · rw [natDegree_X_pow]
    omega

/-- If `g(c) = 0`, then `(T - c)²` does not divide `D (D^m + 1)²`: `c` is a simple root of `D`
and `(D^m + 1)(c) = 1`. -/
private lemma not_sq_dvd_of_eval_eq_zero (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0)
    {c : F} (h0 : (cubicPoly α β γ).eval c = 0) :
    ¬ (X - C c) ^ 2 ∣ cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 := by
  intro hDm
  have hm : 0 < Fintype.card F / 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    have := Fintype.one_lt_card (α := F)
    omega
  have hcop : IsCoprime (X - C c) (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) := by
    refine (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, h0, zero_pow hm.ne', eval_one,
      zero_add] at h
    exact one_ne_zero h
  have hD2 := (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hDm
  have := rootMultiplicity_cubicPoly_le_one hΔ c
  rw [← not_lt, ← Nat.succ_le_iff, le_rootMultiplicity_iff (cubicPoly_ne_zero α β γ)] at this
  exact this hD2

open scoped Classical in
/-- The group law on the twist: `x(P₁ - P₀) / D = N / (T^q - T)²`, so `d (P₁ - P₀)` is the
height of `N / (T^q - T)²`. -/
private lemma d_P₁_sub_P₀_eq (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    d (P₁ α β γ - P₀ α β γ) = max
      (algebraMap F[X] (RatFunc F) (d1Num α β γ) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).num.natDegree
      (algebraMap F[X] (RatFunc F) (d1Num α β γ) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).denom.natDegree := by
  have hodd : (Fintype.card F + 3) / 2 = Fintype.card F / 2 + 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hDι := algebraMap_cubicPoly_ne_zero α β γ
  have hx : algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F) ≠
      algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X) := by
    intro h
    rw [map_mul, map_mul] at h
    exact hQ (sub_eq_zero.2 (RatFunc.algebraMap_injective _ (mul_left_cancel₀ hDι h)))
  rw [P₁_eq hF hΔ, P₀_eq hΔ, sub_eq_add_neg, Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx]
  refine d_some_eq_of_div _ ?_
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃,
    twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, map_zero, zero_mul, sub_zero, add_zero,
    d1Num, hodd, map_mul, map_pow, map_sub, map_add, map_one] at hQι ⊢
  field_simp
  ring

variable [DecidableEq F]

variable (α β γ) in
/-- The exponent `1 + χ(g(c)) ∈ {0, 1, 2}` of `T - c` in the reduced denominator of
`N / (T^q - T)²`. -/
private def d1Exp (c : F) : ℕ := (1 + quadraticChar F ((cubicPoly α β γ).eval c)).toNat

variable (α β γ) in
/-- The reduced denominator `H = ∏_c (T - c)^(1 + χ(g(c)))` of `N / (T^q - T)²`. -/
private def d1Den : F[X] := ∏ c, (X - C c) ^ d1Exp α β γ c

variable (α β γ) in
/-- The common factor `G = ∏_c (T - c)^(1 - χ(g(c)))` of `N` and `(T^q - T)²`. -/
private def d1Gcd : F[X] := ∏ c, (X - C c) ^ (2 - d1Exp α β γ c)

private lemma d1Exp_le_two (c : F) : d1Exp α β γ c ≤ 2 := by
  rw [d1Exp]
  by_cases ha : (cubicPoly α β γ).eval c = 0
  · rw [ha, quadraticChar_zero]
    decide
  rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> decide

private lemma d1Gcd_mul_d1Den : d1Gcd α β γ * d1Den α β γ = (X ^ Fintype.card F - X) ^ 2 := by
  rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, d1Gcd, d1Den, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← pow_add, Nat.sub_add_cancel (d1Exp_le_two c)]

private lemma d1Gcd_ne_zero : d1Gcd α β γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma d1Den_ne_zero : d1Den α β γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma natDegree_d1Den : (d1Den α β γ).natDegree = ∑ c, d1Exp α β γ c := by
  rw [d1Den, natDegree_prod_of_monic _ _ fun c _ ↦ (monic_X_sub_C c).pow _]
  simp

/-- `∑_c (1 + χ(g(c))) = q + S`. -/
private lemma sum_d1Exp :
    (∑ c, (d1Exp α β γ c : ℤ)) = Fintype.card F + cubicCharSum α β γ := by
  have h : ∀ c, (d1Exp α β γ c : ℤ) = 1 + quadraticChar F ((cubicPoly α β γ).eval c) := by
    intro c
    refine Int.toNat_of_nonneg ?_
    by_cases ha : (cubicPoly α β γ).eval c = 0
    · rw [ha, quadraticChar_zero]
      decide
    rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> decide
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, cubicCharSum]

/-- The three cases for `c ∈ F`: `g(c) = 0`; `g(c)` is a nonzero square; `g(c)` is not a square.
Euler's criterion gives `g(c)^(q/2) = χ(g(c))`. -/
private lemma d1Exp_cases (hF : ringChar F ≠ 2) (c : F) :
    ((cubicPoly α β γ).eval c = 0 ∧ d1Exp α β γ c = 1) ∨
    ((cubicPoly α β γ).eval c ≠ 0 ∧ (cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = 1 ∧
      d1Exp α β γ c = 2) ∨
    ((cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = -1 ∧ d1Exp α β γ c = 0) := by
  have hpow : (quadraticChar F ((cubicPoly α β γ).eval c) : F) =
      (cubicPoly α β γ).eval c ^ (Fintype.card F / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hF _
  by_cases ha : (cubicPoly α β γ).eval c = 0
  · refine Or.inl ⟨ha, ?_⟩
    rw [d1Exp, ha, quadraticChar_zero]
    rfl
  rcases quadraticChar_dichotomy ha with h | h
  · refine Or.inr (Or.inl ⟨ha, by rw [← hpow, h, Int.cast_one], ?_⟩)
    rw [d1Exp, h]
    rfl
  · refine Or.inr (Or.inr ⟨by rw [← hpow, h, Int.cast_neg, Int.cast_one], ?_⟩)
    rw [d1Exp, h]
    rfl

/-- `G` divides `N`: `T - c` divides both summands of `N` when `g(c) = 0`, and `(T - c)²` does
when `χ(g(c)) = -1`. -/
private lemma d1Gcd_dvd_d1Num (hF : ringChar F ≠ 2) : d1Gcd α β γ ∣ d1Num α β γ := by
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun c _ ↦ ?_
  · exact (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hab).pow
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨_, _, he⟩ | ⟨hm, he⟩
  · rw [he, show 2 - 1 = 1 from rfl, pow_one]
    have hD : X - C c ∣ cubicPoly α β γ := dvd_iff_isRoot.2 h0
    exact dvd_sub (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_right (dvd_pow hQ two_ne_zero) _)
  · rw [he, pow_zero]
    exact one_dvd _
  · rw [he]
    have hD : X - C c ∣ cubicPoly α β γ ^ (Fintype.card F / 2) + 1 := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, hm, eval_one, neg_add_cancel]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _)

/-- If `N = G M`, then `M` and `H` are coprime: no `T - c` with `1 + χ(g(c)) > 0` divides `M`.
For `χ(g(c)) = 1` this is `N(c) = 4 g(c) ≠ 0`; for `g(c) = 0` it is
`not_sq_dvd_of_eval_eq_zero`. -/
private lemma isCoprime_d1Den (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) {M : F[X]}
    (hM : d1Num α β γ = d1Gcd α β γ * M) : IsCoprime M (d1Den α β γ) := by
  refine IsCoprime.prod_right fun c _ ↦ ?_
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  suffices hndvd : 0 < d1Exp α β γ c → ¬ X - C c ∣ M by
    rcases Nat.eq_zero_or_pos (d1Exp α β γ c) with h | h
    · rw [h, pow_zero]
      exact isCoprime_one_right
    · exact IsCoprime.pow_right ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (hndvd h)).symm
  intro hpos hdvd
  have hN : X - C c ∣ d1Num α β γ := hM ▸ dvd_mul_of_dvd_right hdvd _
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨h0, h1, _⟩ | ⟨_, he⟩
  · have hG : X - C c ∣ d1Gcd α β γ := by
      have := Finset.dvd_prod_of_mem (fun c ↦ (X - C c) ^ (2 - d1Exp α β γ c))
        (Finset.mem_univ c)
      rwa [he, show 2 - 1 = 1 from rfl, pow_one] at this
    have hN2 : (X - C c) ^ 2 ∣ d1Num α β γ := hM ▸ pow_two (X - C c) ▸ mul_dvd_mul hG hdvd
    refine not_sq_dvd_of_eval_eq_zero hF hΔ h0 ?_
    have := dvd_add hN2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2)
      (C α + X ^ Fintype.card F + X))
    rwa [d1Num, sub_add_cancel] at this
  · rw [dvd_iff_isRoot, IsRoot.def, d1Num] at hN
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C,
      FiniteField.pow_card, sub_self, h1] at hN
    have h4 : (cubicPoly α β γ).eval c * 2 ^ 2 = 0 := by
      rw [← hN]
      ring
    exact mul_ne_zero h0 (pow_ne_zero 2 (Ring.two_ne_zero hF)) h4
  · omega

open scoped Classical in
/-- Manin's value `d (P₁ - P₀) = q + 1 + S`, where `S = ∑ₓ χ(g(x))`. -/
theorem d_P₁_sub_P₀ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    (d (P₁ α β γ - P₀ α β γ) : ℤ) = Fintype.card F + 1 + cubicCharSum α β γ := by
  obtain ⟨M, hM⟩ := d1Gcd_dvd_d1Num (α := α) (β := β) (γ := γ) hF
  have hN0 : d1Num α β γ ≠ 0 := by
    refine ne_zero_of_natDegree_gt (n := 0) ?_
    rw [natDegree_d1Num α β γ hF]
    omega
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hM
    exact hN0 hM
  have hGι : algebraMap F[X] (RatFunc F) (d1Gcd α β γ) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 d1Gcd_ne_zero
  have hx : algebraMap F[X] (RatFunc F) (d1Num α β γ) /
      algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2) =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) (d1Den α β γ) := by
    rw [hM, ← d1Gcd_mul_d1Den, map_mul, map_mul, mul_div_mul_left _ _ hGι]
  obtain ⟨h1, h2⟩ := natDegree_num_denom_of_eq_div hM0 d1Den_ne_zero
    (isCoprime_d1Den hF hΔ hM) hx
  rw [d_P₁_sub_P₀_eq hF hΔ, h1, h2]
  have hdegN := natDegree_d1Num α β γ hF
  rw [hM, natDegree_mul d1Gcd_ne_zero hM0] at hdegN
  have hdegQ := congrArg natDegree (d1Gcd_mul_d1Den (α := α) (β := β) (γ := γ))
  rw [natDegree_mul d1Gcd_ne_zero d1Den_ne_zero, natDegree_pow,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card] at hdegQ
  rw [max_eq_left (by omega), show M.natDegree = (d1Den α β γ).natDegree + 1 by omega,
    natDegree_d1Den, Nat.cast_add, Nat.cast_sum, sum_d1Exp, Nat.cast_one]
  ring

open scoped Classical in
/-- Manin's closed form: `d (P₁ - n • P₀) = n² + S n + q` for every `n : ℤ`. This is a two-sided
induction from the parallelogram law with `P = P₁ - n • P₀` and `Q = P₀`, starting from
`d P₁ = q` and `d (P₁ - P₀) = q + 1 + S`. -/
theorem d_P₁_sub_zsmul_P₀ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) (n : ℤ) :
    (d (P₁ α β γ - n • P₀ α β γ) : ℤ) = n ^ 2 + cubicCharSum α β γ * n + Fintype.card F := by
  have hrec : ∀ m : ℤ, (d (P₁ α β γ - (m + 1) • P₀ α β γ) : ℤ) +
      d (P₁ α β γ - (m - 1) • P₀ α β γ) = 2 * d (P₁ α β γ - m • P₀ α β γ) + 2 := by
    intro m
    have h := parallelogram hΔ (P₁ α β γ - m • P₀ α β γ) (P₀ α β γ)
    rw [d_P₀ hΔ] at h
    have e1 : P₁ α β γ - m • P₀ α β γ + P₀ α β γ = P₁ α β γ - (m - 1) • P₀ α β γ := by
      rw [sub_zsmul, one_zsmul]
      abel
    have e2 : P₁ α β γ - m • P₀ α β γ - P₀ α β γ = P₁ α β γ - (m + 1) • P₀ α β γ := by
      rw [add_zsmul, one_zsmul]
      abel
    rw [e1, e2] at h
    omega
  refine eq_of_rec (f := fun n ↦ (d (P₁ α β γ - n • P₀ α β γ) : ℤ))
    (g := fun n ↦ n ^ 2 + cubicCharSum α β γ * n + Fintype.card F) ?_ ?_ hrec
    (fun m ↦ by ring) n
  · simp only [zero_zsmul, sub_zero, d_P₁ hF hΔ]
    ring
  · simp only [one_zsmul, d_P₁_sub_P₀ hF hΔ]
    ring

end Frobenius

end WeierstrassCurve.Manin

namespace WeierstrassCurve

/-- **Manin's bound** on the character sum: `S² ≤ 4 q` when `Y² = g(X)` is elliptic over a finite
field of odd characteristic with `q` elements. -/
theorem cubicCharSum_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α β γ : F} (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    cubicCharSum α β γ ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have hodd : Odd (Fintype.card F : ℤ) := by
    have := FiniteField.odd_card_of_char_ne_two hF
    exact_mod_cast Nat.odd_iff.2 this
  exact Manin.sq_le_of_forall_nonneg hodd fun n ↦ by
    rw [← Manin.d_P₁_sub_zsmul_P₀ hF hΔ n]
    exact Nat.cast_nonneg _

/-- **Hasse's bound**: an elliptic curve `E` over a finite field `F` of odd characteristic with
`q` elements has `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  rw [natCard_point_eq hF W, add_sub_cancel_left]
  refine cubicCharSum_sq_le hF ?_
  rw [Δ_ofCubic W (Ring.two_ne_zero hF)]
  exact W.isUnit_Δ.ne_zero

/-- **Hasse's bound**, real form: `|#E(F) - (q + 1)| ≤ 2 √q`. -/
theorem abs_natCard_point_sub_le {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)| ≤
      2 * Real.sqrt (Fintype.card F) := by
  have h : ((Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
    exact_mod_cast hasse_bound hF W
  calc |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)|
      ≤ Real.sqrt (4 * Fintype.card F) := Real.abs_le_sqrt h
    _ = 2 * Real.sqrt (Fintype.card F) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- **Hasse's bound** over `ZMod p` for every prime `p` (Theorem 9.72 of [KatzLindell2020]):
`p + 1 - 2 √p ≤ #E(ZMod p) ≤ p + 1 + 2 √p`. -/
theorem hasse_bound_zmod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    (p : ℝ) + 1 - 2 * Real.sqrt p ≤ Nat.card W.toAffine.Point ∧
      (Nat.card W.toAffine.Point : ℝ) ≤ p + 1 + 2 * Real.sqrt p := by
  rcases eq_or_ne p 2 with rfl | hp
  · obtain ⟨h1, h5⟩ := natCard_point_zmod_two W
    have h1' : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h1
    have h5' : (Nat.card W.toAffine.Point : ℝ) ≤ 5 := by exact_mod_cast h5
    have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    simp only [Nat.cast_ofNat]
    exact ⟨by linarith, by linarith⟩
  · have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have h := abs_natCard_point_sub_le hF W
    rw [ZMod.card] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact ⟨by linarith, by linarith⟩

end WeierstrassCurve

/-
# Part F: reducing a rational Weierstrass curve modulo a large prime

For a prime `p`, the rationals whose denominator is prime to `p` form a subring of `ℚ`, and the
cast `ℚ → ZMod p` is a ring homomorphism on it. A rational Weierstrass curve whose coefficients
lie in this subring therefore reduces to a Weierstrass curve over `ZMod p`, whose discriminant is
the reduction of the rational discriminant. Its affine points are exactly the solutions counted by
`ModularityConjecture.setOfPointsModN`, so Hasse's bound for the reduction bounds the trace
`ModularityConjecture.WeierstrassCurve.ap` by `2 √p` for every large prime `p`.
-/

namespace OMAHasseBridge

open ModularityConjecture SatoTateConjecture

section Reduction

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is not divisible by `p`. -/
def goodSubring : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' := by
    intro a b ha hb h
    exact (hp.out.dvd_mul.1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by
    change ¬ p ∣ (1 : ℚ).den
    rw [Rat.den_one]
    exact hp.out.not_dvd_one
  add_mem' := by
    intro a b ha hb h
    exact (hp.out.dvd_mul.1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    rw [Rat.den_zero]
    exact hp.out.not_dvd_one
  neg_mem' := by
    intro a ha
    change ¬ p ∣ (-a).den
    rw [Rat.neg_den]
    exact ha

lemma mem_goodSubring {q : ℚ} : q ∈ goodSubring p ↔ ¬ p ∣ q.den := Iff.rfl

lemma den_cast_ne_zero (a : goodSubring p) : ((a.1.den : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact a.2

/-- The reduction map `goodSubring p → ZMod p`, given by the cast `ℚ → ZMod p`. -/
def redHom : goodSubring p →+* ZMod p where
  toFun q := ((q.1 : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := by
    change (((a.1 * b.1 : ℚ)) : ZMod p) = (a.1 : ZMod p) * (b.1 : ZMod p)
    exact Rat.cast_mul_of_ne_zero (den_cast_ne_zero p a) (den_cast_ne_zero p b)
  map_zero' := by simp
  map_add' a b := by
    change (((a.1 + b.1 : ℚ)) : ZMod p) = (a.1 : ZMod p) + (b.1 : ZMod p)
    exact Rat.cast_add_of_ne_zero (den_cast_ne_zero p a) (den_cast_ne_zero p b)

lemma redHom_apply (a : goodSubring p) : redHom p a = ((a.1 : ℚ) : ZMod p) := rfl

lemma ratRed_eq_cast (q : ℚ) : ratRed q p = ((q : ℚ) : ZMod p) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  rfl

variable (E : WeierstrassCurve ℚ)

/-- A rational Weierstrass curve with coefficients in `goodSubring p`. -/
def goodCurve (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) : WeierstrassCurve (goodSubring p) :=
  ⟨⟨E.a₁, h₁⟩, ⟨E.a₂, h₂⟩, ⟨E.a₃, h₃⟩, ⟨E.a₄, h₄⟩, ⟨E.a₆, h₆⟩⟩

variable {p E}

lemma goodCurve_map_subtype (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) :
    (goodCurve p E h₁ h₂ h₃ h₄ h₆).map (goodSubring p).subtype = E := by
  rcases E with ⟨a₁, a₂, a₃, a₄, a₆⟩
  rfl

lemma goodCurve_Δ (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) :
    ((goodCurve p E h₁ h₂ h₃ h₄ h₆).Δ : ℚ) = E.Δ := by
  have h := WeierstrassCurve.map_Δ (goodCurve p E h₁ h₂ h₃ h₄ h₆) (goodSubring p).subtype
  rw [goodCurve_map_subtype] at h
  rw [h]
  rfl

/-- The reduction of `E` modulo `p`. -/
def redCurve (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) : WeierstrassCurve (ZMod p) :=
  (goodCurve p E h₁ h₂ h₃ h₄ h₆).map (redHom p)

lemma redCurve_Δ (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) :
    (redCurve h₁ h₂ h₃ h₄ h₆).Δ = ((E.Δ : ℚ) : ZMod p) := by
  rw [redCurve, WeierstrassCurve.map_Δ, redHom_apply, goodCurve_Δ]

lemma redCurve_Δ_ne_zero (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) (hd : ¬ p ∣ E.Δ.den)
    (hn : ¬ (p : ℤ) ∣ E.Δ.num) : (redCurve h₁ h₂ h₃ h₄ h₆).Δ ≠ 0 := by
  rw [redCurve_Δ, Rat.cast_def]
  refine div_ne_zero ?_ ?_
  · rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hd

lemma redCurve_equation_iff (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) [E.IsElliptic] (xy : ZMod p × ZMod p) :
    (redCurve h₁ h₂ h₃ h₄ h₆).toAffine.Equation xy.1 xy.2 ↔ xy ∈ setOfPointsModN E p := by
  rcases xy with ⟨x, y⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [setOfPointsModN, Set.mem_ofPred_eq, ratRed_eq_cast]
  rfl

/-- The point count of the reduction is one more than the number of affine solutions. -/
lemma natCard_redCurve (h₁ : ¬ p ∣ E.a₁.den) (h₂ : ¬ p ∣ E.a₂.den) (h₃ : ¬ p ∣ E.a₃.den)
    (h₄ : ¬ p ∣ E.a₄.den) (h₆ : ¬ p ∣ E.a₆.den) [E.IsElliptic]
    (hΔ : (redCurve h₁ h₂ h₃ h₄ h₆).Δ ≠ 0) :
    Nat.card (redCurve h₁ h₂ h₃ h₄ h₆).toAffine.Point = 1 + Nat.card (setOfPointsModN E p) := by
  rw [WeierstrassCurve.Affine.natCard_point_eq_one_add_equation _ hΔ]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight (redCurve_equation_iff h₁ h₂ h₃ h₄ h₆))

end Reduction

/-- If `0 < n < p` then `p` does not divide `n`. -/
lemma not_dvd_of_lt {p n : ℕ} (hn : 0 < n) (hnp : n < p) : ¬ p ∣ n :=
  fun h ↦ absurd (Nat.le_of_dvd hn h) (not_le.2 hnp)

/-- **Hasse's bound for the reductions of a rational elliptic curve.** For every prime `p`
exceeding the denominators of the coefficients and the numerator and denominator of the
discriminant, `|a_p| ≤ 2 √p`. -/
theorem abs_ap_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (h₁ : E.a₁.den < p) (h₂ : E.a₂.den < p) (h₃ : E.a₃.den < p) (h₄ : E.a₄.den < p)
    (h₆ : E.a₆.den < p) (hd : E.Δ.den < p) (hn : E.Δ.num.natAbs < p) :
    |(ModularityConjecture.WeierstrassCurve.ap E p : ℝ)| ≤ 2 * Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  have g₁ := not_dvd_of_lt E.a₁.den_pos h₁
  have g₂ := not_dvd_of_lt E.a₂.den_pos h₂
  have g₃ := not_dvd_of_lt E.a₃.den_pos h₃
  have g₄ := not_dvd_of_lt E.a₄.den_pos h₄
  have g₆ := not_dvd_of_lt E.a₆.den_pos h₆
  have gd := not_dvd_of_lt E.Δ.den_pos hd
  have hΔ0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have gn : ¬ (p : ℤ) ∣ E.Δ.num := by
    rw [Int.natCast_dvd]
    exact not_dvd_of_lt (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hΔ0)) hn
  have hΔ := redCurve_Δ_ne_zero g₁ g₂ g₃ g₄ g₆ gd gn
  have : (redCurve g₁ g₂ g₃ g₄ g₆).IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  have hcard := natCard_redCurve g₁ g₂ g₃ g₄ g₆ hΔ
  obtain ⟨hlo, hhi⟩ := WeierstrassCurve.hasse_bound_zmod (redCurve g₁ g₂ g₃ g₄ g₆)
  rw [hcard] at hlo hhi
  have hap : (ModularityConjecture.WeierstrassCurve.ap E p : ℝ) =
      (p : ℝ) - (Nat.card (setOfPointsModN E p) : ℝ) := by
    simp only [ModularityConjecture.WeierstrassCurve.ap, Int.cast_sub, Int.cast_natCast]
    rfl
  rw [hap, abs_le]
  push_cast at hlo hhi
  constructor <;> linarith

end OMAHasseBridge

theorem OMA.solution : OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1.H1 := by
  intro E _
  rw [Filter.eventually_atTop]
  refine ⟨E.a₁.den + E.a₂.den + E.a₃.den + E.a₄.den + E.a₆.den + E.Δ.den + E.Δ.num.natAbs + 1,
    fun p hle hp ↦ ?_⟩
  have h := OMAHasseBridge.abs_ap_le E p hp (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hs : 0 < 2 * Real.sqrt p := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  rw [SatoTateConjecture.normalisedAp, abs_div, abs_of_pos hs, div_le_one hs]
  exact h
