import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3
-- (analytic rank 1 implies Mordell-Weil rank 1).
-- Credit: @ancientastronauttheorist
--
-- Descent from the Heegner field, with no appeal to the rationality of the Heegner point.
-- Notation: for d : ℤ, E^d is the quadratic twist y² = x³ + d(b₂/4)x² + d²(b₄/2)x + d³(b₆/4).
-- Heegner condition on d (no conductor needed): every prime p dividing
--     2 · num(Δ) · den(a₁) ⋯ den(a₆) is prime to d and d is a square mod p³, i.e. p splits in ℚ(√d).
-- H1 (Waldspurger 1985, Bump-Friedberg-Hoffstein 1990, Murty-Murty 1991, Friedberg-Hoffstein 1995
--     with prescribed local conditions): if ord_{s=1} L(E,s) = 1 there is a Heegner d < 0 with
--     ord_{s=1} L(E^d,s) = 0.
-- H2 (Gross-Zagier 1986 + Kolyvagin 1988-90 over K = ℚ(√d), under the Heegner hypothesis): if
--     ord L(E) = 1 and ord L(E^d) = 0, so ord L(E/K) = 1, then E(K) has ℤ-rank exactly 1.
-- H3 (Kolyvagin 1988, with Bump-Friedberg-Hoffstein / Murty-Murty; also Kato): if L(E,1) ≠ 0 then
--     E(ℚ) is a torsion group. It is applied to the twist E^d only.
-- Proved here: the classical rank formula over a quadratic field,
--     rank E(K) = rank E(ℚ) + rank E^d(ℚ)        (theorem rank_quadratic_extension),
-- as an identity of cardinals, with no finite generation assumed. Ingredients: Galois descent of
-- points (a point of E(K) fixed by Gal(K/ℚ) is rational), bijectivity of a change of Weierstrass
-- variables on points, the twist isomorphism E^d(K) ≅ E(K) anticommuting with Gal(K/ℚ), so that
-- E^d(ℚ) is exactly the -1 eigenspace of E(K), and the fact that E(K)⁺ × E(K)⁻ → E(K) has kernel
-- and cokernel killed by 2.
-- main: 1 = rank E(K) = rank E(ℚ) + rank E^d(ℚ) = rank E(ℚ) + 0.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3

open WeierstrassCurve WeierstrassCurve.Affine

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.finrank ℤ (E⁄K).Point = 1

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

-- ### A. The quadratic field

/-- For `d < 0` the ring `ℚ[X]/(X² - d)` is a quadratic number field with a square root `r` of `d`
and an automorphism sending `r` to `-r`. -/
theorem exists_quadratic_field (d : ℤ) (hd : d < 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      ∃ (r : K) (σ : K →ₐ[ℚ] K), r ^ 2 = (d : K) ∧ σ r = -r := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; simp
    · intro x hx
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hx
      nlinarith [sq_nonneg x]
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
  have hroot : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
      ((d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h
    rw [sub_eq_zero] at h
    exact h.trans (map_intCast _ _)
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)), inferInstance, inferInstance,
    ?_, AdjoinRoot.root _,
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (-AdjoinRoot.root _) ?_, hroot, ?_⟩
  · rw [PowerBasis.finrank (AdjoinRoot.powerBasis hirr.ne_zero), AdjoinRoot.powerBasis_dim, hdeg]
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      neg_sq, hroot]
    exact sub_eq_zero.2 (map_intCast _ _).symm
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

-- ### B. Change of variables on points

/-- Variable change: the `Y`-partial derivative scales by `u³`. -/
theorem vb_polY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) + W.a₁ * ((C.u : F) ^ 2 * x + C.r)
        + W.a₃ = (C.u : F) ^ 3 * (2 * y + W₂.a₁ * x + W₂.a₃) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Variable change: the `X`-partial derivative transforms as `u⁴ W₂_X - s u³ W₂_Y`. -/
theorem vb_polX {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    W.a₁ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        - (3 * ((C.u : F) ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x + C.r) + W.a₄)
      = (C.u : F) ^ 4 * (W₂.a₁ * y - (3 * x ^ 2 + 2 * W₂.a₂ * x + W₂.a₄))
        - C.s * (C.u : F) ^ 3 * (2 * y + W₂.a₁ * x + W₂.a₃) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Variable change: the Weierstrass polynomial scales by `u⁶`. -/
theorem vb_polEq {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2
        + W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        + W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        - (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2
          + W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)
      = (C.u : F) ^ 6 * (y ^ 2 + W₂.a₁ * x * y + W₂.a₃ * y
          - (x ^ 3 + W₂.a₂ * x ^ 2 + W₂.a₄ * x + W₂.a₆)) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Variable change transports nonsingular points of `W₂ = C • W` to nonsingular points of `W`. -/
theorem vb_nonsingular {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) {x y : F}
    (hxy : W₂.Nonsingular x y) :
    W.Nonsingular ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [nonsingular_iff'] at hxy ⊢
  rw [equation_iff'] at hxy ⊢
  refine ⟨by rw [vb_polEq W W₂ C h, hxy.1, mul_zero], ?_⟩
  rw [vb_polX W W₂ C h, vb_polY W W₂ C h]
  by_cases hD : 2 * y + W₂.a₁ * x + W₂.a₃ = 0
  · left
    rw [hD, mul_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hu) (hxy.2.resolve_right (not_not.mpr hD))
  · exact Or.inr (mul_ne_zero (pow_ne_zero _ hu) hD)

/-- Variable change: negation commutes with the coordinate change. -/
theorem vb_negY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    W.negY ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * W₂.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have := vb_polY W W₂ C h x y
  simp only [negY]
  linear_combination -this

/-- Variable change: the slope transforms as `ℓ ↦ u ℓ + s`. -/
theorem vb_slope {F : Type} [Field F] [DecidableEq F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W₂.Equation x₁ y₁) (h₂ : W₂.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W₂.negY x₂ y₂)) :
    W.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * W₂.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W₂.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hy₁₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx hy₁₂
    have hD : y₁ - W₂.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vb_negY W W₂ C h]
      intro he
      apply hD
      have : (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) = 0 := by linear_combination he
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
    have e1 : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t -
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        = (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) := by
      rw [vb_negY W W₂ C h]; ring
    have e2 : 3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄
        - W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        = (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W₂.a₂ * x₁ + W₂.a₄ - W₂.a₁ * y₁)
          + C.s * (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) := by
      have := vb_polX W W₂ C h x₁ y₁
      simp only [negY]
      linear_combination -this
    rw [e1, e2]
    generalize y₁ - W₂.negY x₁ y₁ = D at hD ⊢
    field_simp
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro he
      apply hd
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination he
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    rw [show (C.u : F) ^ 2 * x₁ + C.r - ((C.u : F) ^ 2 * x₂ + C.r) = (C.u : F) ^ 2 * (x₁ - x₂) by
      ring]
    rw [show (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        - ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) ^ 3 * (y₁ - y₂) + (C.u : F) ^ 2 * C.s * (x₁ - x₂) by ring]
    generalize x₁ - x₂ = d at hd ⊢
    field_simp

/-- Variable change: the `X`-coordinate of a sum. -/
theorem vb_addX {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x₁ x₂ ℓ : F) :
    W.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * W₂.addX x₁ x₂ ℓ + C.r := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Variable change: the `Y`-coordinate of a sum. -/
theorem vb_addY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x₁ x₂ y₁ ℓ : F) :
    W.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * W₂.addY x₁ x₂ y₁ ℓ + (C.u : F) ^ 2 * C.s * W₂.addX x₁ x₂ ℓ + C.t := by
  have h3 : W.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * W₂.negAddY x₁ x₂ y₁ ℓ + (C.u : F) ^ 2 * C.s * W₂.addX x₁ x₂ ℓ + C.t := by
    simp only [negAddY]
    rw [vb_addX W W₂ C h]
    ring
  simp only [addY]
  rw [h3, vb_addX W W₂ C h]
  exact vb_negY W W₂ C h _ _

/-- A change of Weierstrass variables over a field induces an injective homomorphism of the groups
of nonsingular points, `(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
theorem exists_variableChange_hom {F : Type} [Field F] [DecidableEq F]
    (W W₂ : WeierstrassCurve.Affine F) (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) :
    ∃ θ : W₂.Point →+ W.Point, Function.Injective θ ∧
      ∀ (x y : F) (hxy : W₂.Nonsingular x y), ∃ hxy' : W.Nonsingular
          ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t),
        θ (Point.some x y hxy) = Point.some _ _ hxy' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have key : ∃ θ : W₂.Point →+ W.Point, θ 0 = 0 ∧ ∀ (x y : F) (hxy : W₂.Nonsingular x y),
      θ (Point.some x y hxy) = Point.some _ _ (vb_nonsingular W W₂ C h hxy) := by
    refine ⟨{
      toFun := fun P => match P with
        | .zero => 0
        | .some _ _ hxy => .some _ _ (vb_nonsingular W W₂ C h hxy)
      map_zero' := rfl
      map_add' := ?_ }, rfl, fun _ _ _ => rfl⟩
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W₂.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      symm
      apply Point.add_of_Y_eq (by rw [hxy.1])
      rw [vb_negY W W₂ C h, hxy.1, hxy.2]
    · rw [Point.add_some hxy]
      have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
          (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
            W.negY ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
        rintro ⟨ex, ey⟩
        have hx : x₁ = x₂ := by
          have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination ex
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
        apply hxy
        refine ⟨hx, ?_⟩
        rw [vb_negY W W₂ C h, hx] at ey
        have : (C.u : F) ^ 3 * (y₁ - W₂.negY x₂ y₂) = 0 := by linear_combination ey
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
      show Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_some hxy', Point.some.injEq, vb_slope W W₂ C h h₁.1 h₂.1 hxy,
        vb_addX W W₂ C h, vb_addY W W₂ C h]
      exact ⟨rfl, rfl⟩
  obtain ⟨θ, h0, hs⟩ := key
  refine ⟨θ, ?_, fun x y hxy => ⟨vb_nonsingular W W₂ C h hxy, hs x y hxy⟩⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hP
  · rfl
  · rw [hs, ← Point.zero_def, h0] at hP
    exact absurd hP.symm (Point.some_ne_zero _)
  · rw [hs, ← Point.zero_def, h0] at hP
    exact absurd hP (Point.some_ne_zero _)
  · rw [hs, hs, Point.some.injEq] at hP
    obtain ⟨ex, ey⟩ := hP
    have hx : x₁ = x₂ := by
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination ex
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
    subst hx
    have : (C.u : F) ^ 3 * (y₁ - y₂) = 0 := by linear_combination ey
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
    subst hy
    rfl

-- ### C. The two embeddings into `E(K)`

/-- The twist is an elliptic curve: `Δ(E^d) = d⁶ Δ(E)`. -/
theorem twist_isElliptic (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (hd : d ≠ 0) :
    (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).IsElliptic := by
  constructor
  have h := (WeierstrassCurve.isUnit_Δ (W := E))
  have key : (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).Δ
      = (d : ℚ) ^ 6 * E.Δ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [key]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 (Int.cast_ne_zero.mpr hd))).mul h

/-- Base change `E(ℚ) → E(K)`: an injective homomorphism into the Galois-fixed points. -/
theorem exists_baseChange_hom (E : WeierstrassCurve.Affine ℚ) {K : Type} [Field K] [CharZero K]
    [DecidableEq K] (σ : K →ₐ[ℚ] K) :
    ∃ φ : E.Point →+ (E⁄K).Point, Function.Injective φ ∧ ∀ P, Point.map σ (φ P) = φ P := by
  have h : ∀ Q : (E⁄ℚ).Point,
      Point.map σ (Point.map (Algebra.ofId ℚ K) Q) = Point.map (Algebra.ofId ℚ K) Q := by
    intro Q
    rw [Point.map_map, Subsingleton.elim (σ.comp (Algebra.ofId ℚ K)) (Algebra.ofId ℚ K)]
  exact ⟨Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K), Point.map_injective _, h⟩

/-- Over `K` the twist is the change of variables `u = 1/√d`, `s = -a₁/2`, `t = -a₃/2` of `E`. -/
theorem twist_baseChange_eq (E : WeierstrassCurve.Affine ℚ) (d : ℤ) {K : Type} [Field K] [CharZero K]
    (r : K) (hr0 : r ≠ 0) (hr : r ^ 2 = (d : K)) :
    ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).baseChange K) =
      (⟨(Units.mk0 r hr0)⁻¹, 0, -(algebraMap ℚ K E.a₁) / 2, -(algebraMap ℚ K E.a₃) / 2⟩ :
        WeierstrassCurve.VariableChange K) • (E.baseChange K) := by
  have h2 : (d : K) = r ^ 2 := hr.symm
  have h4 : ((4 : ℚ) : K) = 4 := by norm_num
  ext
  all_goals simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_def,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_zero, map_div₀, map_mul,
    map_pow, map_add, map_intCast, map_ofNat, h2, inv_inv, Units.val_mk0, Units.val_inv_eq_inv_val,
    eq_ratCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_pow]
  all_goals (try field_simp)
  all_goals ring

/-- The twist embedding `E^d(ℚ) → E(K)`: an injective homomorphism into the `-1` eigenspace. -/
theorem exists_twist_hom (E : WeierstrassCurve.Affine ℚ) (d : ℤ) (hd : d ≠ 0)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (r : K) (hr : r ^ 2 = (d : K))
    (σ : K →ₐ[ℚ] K) (hσ : σ r = -r) :
    ∃ ψ : WeierstrassCurve.Affine.Point (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ :
        WeierstrassCurve.Affine ℚ) →+ (E⁄K).Point,
      Function.Injective ψ ∧ ∀ P, Point.map σ (ψ P) = -ψ P := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd
    have h0 : ((d : ℤ) : K) = 0 := by rw [← hr]; ring
    exact_mod_cast h0
  obtain ⟨φ, hφ, hσφ⟩ := exists_baseChange_hom
    (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ) σ
  obtain ⟨θ, hθ, hθs⟩ := exists_variableChange_hom (E⁄K)
    ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ)⁄K)
    (⟨(Units.mk0 r hr0)⁻¹, 0, -(algebraMap ℚ K E.a₁) / 2, -(algebraMap ℚ K E.a₃) / 2⟩ :
        WeierstrassCurve.VariableChange K)
    (twist_baseChange_eq E d r hr0 hr)
  refine ⟨θ.comp φ, hθ.comp hφ, fun P => ?_⟩
  have hP := hσφ P
  simp only [AddMonoidHom.comp_apply]
  generalize φ P = Q at hP ⊢
  rcases Q with _ | ⟨x, y, hxy⟩
  · change Point.map σ (θ 0) = -θ 0
    rw [_root_.map_zero, _root_.map_zero, neg_zero]
  · rw [Point.map_some, Point.some.injEq] at hP
    obtain ⟨hx, hy⟩ := hP
    obtain ⟨h', he⟩ := hθs x y hxy
    rw [he, Point.map_some, Point.neg_some, Point.some.injEq]
    have hσi : σ r⁻¹ = -r⁻¹ := by rw [map_inv₀, hσ, inv_neg]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_add, map_mul, map_pow, map_neg,
      map_div₀, map_zero, map_ofNat, AlgHom.commutes, hσi, hx, hy, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃]
    constructor
    · ring
    · ring

-- ### D. Eigenspace counting

/-- Points of infinite order in the `+1` and the `-1` eigenspace of an endomorphism are
`ℤ`-linearly independent, so the rank is at least two. -/
theorem two_le_rank_of_eigen {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (φ : A →+ M) (ψ : B →+ M) (τ : M →+ M) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hτφ : ∀ a, τ (φ a) = φ a) (hτψ : ∀ b, τ (ψ b) = -ψ b)
    (a : A) (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) (b : B) (hb : ∀ n : ℕ, n ≠ 0 → n • b ≠ 0) :
    2 ≤ Module.rank ℤ M := by
  have hz : ∀ {X : Type} [AddCommGroup X] (x : X), (∀ n : ℕ, n ≠ 0 → n • x ≠ 0) →
      ∀ m : ℤ, m • x = 0 → m = 0 := by
    intro X _ x hx m hm
    by_contra h0
    apply hx m.natAbs (by simpa using h0)
    rcases Int.natAbs_eq m with h | h
    · rw [← natCast_zsmul, ← h]; exact hm
    · have : (m.natAbs : ℤ) = -m := by omega
      rw [← natCast_zsmul, this, neg_smul, hm, neg_zero]
  have hli : LinearIndependent ℤ ![φ a, ψ b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : τ (s • φ a + t • ψ b) = 0 := by rw [hst, map_zero]
    rw [map_add, map_zsmul, map_zsmul, hτφ, hτψ, smul_neg] at h1
    have e1 : (2 * s) • φ a = 0 := by
      have := congrArg₂ (· + ·) hst h1
      simp only [add_zero] at this
      rw [mul_smul, two_smul, ← this]; abel
    have e2 : (2 * t) • ψ b = 0 := by
      have := congrArg₂ (· - ·) hst h1
      simp only [sub_zero] at this
      rw [mul_smul, two_smul, ← this]; abel
    rw [← map_zsmul] at e1 e2
    have e1' := hz a ha _ (hφ (by rw [e1, map_zero]))
    have e2' := hz b hb _ (hψ (by rw [e2, map_zero]))
    constructor <;> omega
  have := hli.cardinal_le_rank
  simpa using this

/-- A group of nonzero `finrank` has an element of infinite order. -/
theorem exists_infinite_order_of_finrank_ne_zero {A : Type} [AddCommGroup A]
    (h : Module.finrank ℤ A ≠ 0) : ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro x
  obtain ⟨n, hn, hx⟩ := hno x
  exact ⟨n, by exact_mod_cast hn, by rw [natCast_zsmul]; exact hx⟩

-- ### E. New in this file: Galois descent and the rank formula

/-- QD helper. A square root of a negative integer is not rational. -/
theorem qd_not_rat {K : Type} [Field K] [CharZero K]
    (d : ℤ) (hd : d < 0) (r : K) (hr : r ^ 2 = (d : K)) (q : ℚ) :
    algebraMap ℚ K q ≠ r := by
  intro h
  have h2 : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K (d : ℚ) := by
    rw [map_pow, h, hr, map_intCast]
  have h3 : q ^ 2 = (d : ℚ) := (algebraMap ℚ K).injective h2
  have h4 : (d : ℚ) < 0 := by exact_mod_cast hd
  nlinarith [sq_nonneg q]

/-- QD. A quadratic field containing a square root `r` of a negative integer is `ℚ ⊕ ℚ r`. -/
theorem quad_decomp {K : Type} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (hd : d < 0) (r : K) (hr : r ^ 2 = (d : K)) (x : K) :
    ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * r := by
  have hli : LinearIndependent ℚ ![(1 : K), r] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right one_ne_zero, rfl⟩
    · exfalso
      apply qd_not_rat d hd r hr (-s / t)
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have ht' : algebraMap ℚ K t ≠ 0 := by
        rw [Ne, map_eq_zero]; exact ht
      rw [map_div₀, map_neg]
      field_simp
      linear_combination -hst
  have : Module.Finite ℚ K := Module.finite_of_finrank_pos (by omega)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hK])
  have hB := B.sum_repr x
  rw [Fin.sum_univ_two] at hB
  refine ⟨B.repr x 0, B.repr x 1, ?_⟩
  have hB0 : B 0 = 1 := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hB1 : B 1 = r := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one] at hB
  exact hB.symm

/-- SIG helper. The conjugation sends `a + b r` to `a - b r`. -/
theorem sig_conj {K : Type} [Field K] [CharZero K] (r : K) (σ : K →ₐ[ℚ] K) (hσ : σ r = -r)
    (a b : ℚ) :
    σ (algebraMap ℚ K a + algebraMap ℚ K b * r) = algebraMap ℚ K a - algebraMap ℚ K b * r := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hσ]
  ring

/-- SIG. The conjugation `r ↦ -r` is an involution. -/
theorem sigma_invol {K : Type} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (hd : d < 0) (r : K) (hr : r ^ 2 = (d : K)) (σ : K →ₐ[ℚ] K) (hσ : σ r = -r) (x : K) :
    σ (σ x) = x := by
  obtain ⟨a, b, rfl⟩ := quad_decomp hK d hd r hr x
  rw [sig_conj r σ hσ, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, hσ]
  ring

/-- SIG. The fixed field of the conjugation is `ℚ`. -/
theorem sigma_fixed {K : Type} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (hd : d < 0) (r : K) (hr : r ^ 2 = (d : K)) (σ : K →ₐ[ℚ] K) (hσ : σ r = -r) (x : K)
    (hx : σ x = x) : ∃ q : ℚ, algebraMap ℚ K q = x := by
  obtain ⟨a, b, rfl⟩ := quad_decomp hK d hd r hr x
  rw [sig_conj r σ hσ] at hx
  have hbr : algebraMap ℚ K b * r = 0 := by linear_combination (-(1 : K) / 2) * hx
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hd0 : (d : K) = 0 := by rw [← hr]; ring
    exact hd.ne (by exact_mod_cast hd0)
  have hb : algebraMap ℚ K b = 0 := (mul_eq_zero.mp hbr).resolve_right hr0
  exact ⟨a, by rw [hb, zero_mul, add_zero]⟩

/-- INV. An involution of the field acts as an involution on points. -/
theorem map_sigma_invol (W : WeierstrassCurve.Affine ℚ) {K : Type} [Field K] [CharZero K]
    [DecidableEq K] (σ : K →ₐ[ℚ] K) (hσσ : ∀ x, σ (σ x) = x) (P : (W⁄K).Point) :
    Point.map σ (Point.map σ P) = P := by
  rw [Point.map_map, show σ.comp σ = AlgHom.id ℚ K from AlgHom.ext hσσ]
  cases P <;> rfl

/-- BCD. Galois descent of points: base change `E(ℚ) → E(K)` is an injective homomorphism onto
the points fixed by `σ`, provided the fixed field of `σ` is `ℚ`. -/
theorem exists_plus_hom (E : WeierstrassCurve.Affine ℚ) {K : Type} [Field K] [CharZero K]
    [DecidableEq K] (σ : K →ₐ[ℚ] K) (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, algebraMap ℚ K q = x) :
    ∃ φ : E.Point →+ (E⁄K).Point, Function.Injective φ ∧ (∀ P, Point.map σ (φ P) = φ P) ∧
      ∀ P : (E⁄K).Point, Point.map σ P = P → ∃ Q, φ Q = P := by
  have hσφ : ∀ Q : (E⁄ℚ).Point,
      Point.map σ (Point.map (Algebra.ofId ℚ K) Q) = Point.map (Algebra.ofId ℚ K) Q := by
    intro Q
    rw [Point.map_map, Subsingleton.elim (σ.comp (Algebra.ofId ℚ K)) (Algebra.ofId ℚ K)]
  refine ⟨Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K), Point.map_injective _,
    hσφ, fun P hP => ?_⟩
  · rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · rw [Point.map_some, Point.some.injEq] at hP
      obtain ⟨hx, hy⟩ := hP
      obtain ⟨a, rfl⟩ := hfix x hx
      obtain ⟨b, rfl⟩ := hfix y hy
      have h' : (E⁄ℚ).Nonsingular a b :=
        (E.baseChange_nonsingular (Algebra.ofId ℚ K).injective a b).mp h
      exact ⟨Point.some a b h', rfl⟩

/-- VCS. A change of Weierstrass variables induces a bijective homomorphism on points. -/
theorem exists_variableChange_bij {F : Type} [Field F] [DecidableEq F]
    (W W₂ : WeierstrassCurve.Affine F) (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) :
    ∃ θ : W₂.Point →+ W.Point, Function.Bijective θ ∧
      ∀ (x y : F) (hxy : W₂.Nonsingular x y), ∃ hxy' : W.Nonsingular
          ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t),
        θ (Point.some x y hxy) = Point.some _ _ hxy' := by
  obtain ⟨θ, hinj, hθ⟩ := exists_variableChange_hom W W₂ C h
  refine ⟨θ, ⟨hinj, ?_⟩, hθ⟩
  have h' : W = C⁻¹ • W₂ := by rw [h, inv_smul_smul]
  obtain ⟨θ', -, hθ'⟩ := exists_variableChange_hom W₂ W C⁻¹ h'
  intro P
  refine ⟨θ' P, ?_⟩
  rcases P with _ | ⟨X, Y, hXY⟩
  · change θ (θ' 0) = 0
    rw [map_zero, map_zero]
  · obtain ⟨h1, e1⟩ := hθ' X Y hXY
    rw [e1]
    obtain ⟨h2, e2⟩ := hθ _ _ h1
    rw [e2, Point.some.injEq]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have eu : ((C⁻¹).u : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
    have er : (C⁻¹).r = -C.r * (C.u : F)⁻¹ ^ 2 := by
      rw [← Units.val_inv_eq_inv_val]; rfl
    have es : (C⁻¹).s = -C.s * (C.u : F)⁻¹ := by
      rw [← Units.val_inv_eq_inv_val]; rfl
    have et : (C⁻¹).t = (C.r * C.s - C.t) * (C.u : F)⁻¹ ^ 3 := by
      rw [← Units.val_inv_eq_inv_val]; rfl
    rw [eu, er, es, et]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- TSG. The twist isomorphism `E^d(K) ≅ E(K)` anticommutes with the conjugation. -/
theorem exists_twist_theta (E : WeierstrassCurve.Affine ℚ) (d : ℤ) (hd : d ≠ 0)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (r : K) (hr : r ^ 2 = (d : K))
    (σ : K →ₐ[ℚ] K) (hσ : σ r = -r) :
    ∃ θ : ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ :
        WeierstrassCurve.Affine ℚ)⁄K).Point →+ (E⁄K).Point,
      Function.Bijective θ ∧ ∀ Q, Point.map σ (θ Q) = -θ (Point.map σ Q) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd
    have h0 : ((d : ℤ) : K) = 0 := by rw [← hr]; ring
    exact_mod_cast h0
  obtain ⟨θ, hθ, hθs⟩ := exists_variableChange_bij (E⁄K)
    ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ)⁄K)
    (⟨(Units.mk0 r hr0)⁻¹, 0, -(algebraMap ℚ K E.a₁) / 2, -(algebraMap ℚ K E.a₃) / 2⟩ :
        WeierstrassCurve.VariableChange K)
    (twist_baseChange_eq E d r hr0 hr)
  choose hns hθs' using hθs
  refine ⟨θ, hθ, fun Q => ?_⟩
  rcases Q with _ | ⟨x, y, hxy⟩
  · change Point.map σ (θ 0) = -θ (Point.map σ 0)
    rw [_root_.map_zero, _root_.map_zero, _root_.map_zero, _root_.map_zero, neg_zero]
  · rw [Point.map_some, hθs', hθs', Point.map_some, Point.neg_some, Point.some.injEq]
    have hσi : σ r⁻¹ = -r⁻¹ := by rw [map_inv₀, hσ, inv_neg]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_add, map_mul, map_pow, map_neg,
      map_div₀, map_zero, map_ofNat, AlgHom.commutes, hσi, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃]
    constructor
    · ring
    · ring

/-- MIN. The twist embedding `E^d(ℚ) → E(K)` is an injective homomorphism onto the `-1`
eigenspace of `σ`. -/
theorem exists_minus_hom (E : WeierstrassCurve.Affine ℚ) (d : ℤ) (hd : d ≠ 0)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (r : K) (hr : r ^ 2 = (d : K))
    (σ : K →ₐ[ℚ] K) (hσ : σ r = -r)
    (hfix : ∀ x : K, σ x = x → ∃ q : ℚ, algebraMap ℚ K q = x) :
    ∃ ψ : WeierstrassCurve.Affine.Point (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ :
        WeierstrassCurve.Affine ℚ) →+ (E⁄K).Point,
      Function.Injective ψ ∧ (∀ P, Point.map σ (ψ P) = -ψ P) ∧
      ∀ P : (E⁄K).Point, Point.map σ P = -P → ∃ R, ψ R = P := by
  obtain ⟨φ, hφ, hσφ, hsurj⟩ := exists_plus_hom
    (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ) σ hfix
  obtain ⟨θ, hθ, hθσ⟩ := exists_twist_theta E d hd r hr σ hσ
  refine ⟨θ.comp φ, hθ.1.comp hφ, fun P => ?_, fun P hP => ?_⟩
  · rw [AddMonoidHom.comp_apply, hθσ, hσφ]
  · obtain ⟨Q, rfl⟩ := hθ.2 P
    rw [hθσ, neg_inj] at hP
    obtain ⟨R, hR⟩ := hsurj Q (hθ.1 hP)
    exact ⟨R, by rw [AddMonoidHom.comp_apply, hR]⟩

/-- RK1. A homomorphism whose kernel is killed by 2 and whose image contains all doubles
preserves the `ℤ`-rank. -/
theorem rank_eq_of_two_torsion_ker_coker {X M : Type} [AddCommGroup X] [AddCommGroup M]
    (f : X →+ M) (hker : ∀ x, f x = 0 → (2 : ℕ) • x = 0) (hcoker : ∀ m : M, ∃ x, f x = (2 : ℕ) • m) :
    Module.rank ℤ X = Module.rank ℤ M := by
  have h1 := LinearMap.rank_range_add_rank_ker f.toIntLinearMap
  have h2 := Submodule.rank_quotient_add_rank (LinearMap.range f.toIntLinearMap)
  have hk : Module.rank ℤ (LinearMap.ker f.toIntLinearMap) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨2, two_ne_zero, ?_⟩
    apply Subtype.ext
    have hx := hker x.1 x.2
    rw [Submodule.coe_smul, Submodule.coe_zero, two_smul]
    rw [two_smul] at hx
    exact hx
  have hq : Module.rank ℤ (M ⧸ LinearMap.range f.toIntLinearMap) = 0 := by
    rw [rank_eq_zero_iff]
    intro m
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨2, two_ne_zero, ?_⟩
    obtain ⟨x, hx⟩ := hcoker m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨x, ?_⟩
    rw [AddMonoidHom.coe_toIntLinearMap, hx, two_smul, two_smul]
  rw [hk, add_zero] at h1
  rw [hq, zero_add] at h2
  rw [← h1, ← h2]

/-- RK2. The `ℤ`-rank of a product is the sum of the ranks (no freeness assumed). -/
theorem rank_prod_int {A B : Type} [AddCommGroup A] [AddCommGroup B] :
    Module.rank ℤ (A × B) = Module.rank ℤ A + Module.rank ℤ B := by
  rw [LinearMap.rank_eq_of_surjective (LinearMap.snd_surjective (R := ℤ) (M := A) (M₂ := B)),
    LinearMap.ker_snd, rank_range_of_injective _ LinearMap.inl_injective, add_comm]

/-- RK3. Eigenspace decomposition of the rank under an involution. -/
theorem rank_eq_add_of_involution {A B M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] (φ : A →+ M) (ψ : B →+ M) (τ : M →+ M)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (hτ : ∀ m, τ (τ m) = m)
    (hτφ : ∀ a, τ (φ a) = φ a) (hτψ : ∀ b, τ (ψ b) = -ψ b)
    (hplus : ∀ m, τ m = m → ∃ a, φ a = m) (hminus : ∀ m, τ m = -m → ∃ b, ψ b = m) :
    Module.rank ℤ M = Module.rank ℤ A + Module.rank ℤ B := by
  rw [← rank_prod_int]
  symm
  apply rank_eq_of_two_torsion_ker_coker (φ.coprod ψ)
  · rintro ⟨a, b⟩ h
    rw [AddMonoidHom.coprod_apply] at h
    have h' : φ a - ψ b = 0 := by
      have := congrArg τ h
      rwa [map_add, hτφ, hτψ, map_zero, ← sub_eq_add_neg] at this
    have ha : φ ((2 : ℕ) • a) = 0 := by
      rw [map_nsmul, two_smul]
      calc φ a + φ a = (φ a + ψ b) + (φ a - ψ b) := by abel
        _ = 0 := by rw [h, h', add_zero]
    have hb : ψ ((2 : ℕ) • b) = 0 := by
      rw [map_nsmul, two_smul]
      calc ψ b + ψ b = (φ a + ψ b) - (φ a - ψ b) := by abel
        _ = 0 := by rw [h, h', sub_zero]
    rw [← map_zero φ] at ha
    rw [← map_zero ψ] at hb
    exact Prod.ext (hφ ha) (hψ hb)
  · intro m
    obtain ⟨a, ha⟩ := hplus (m + τ m) (by rw [map_add, hτ, add_comm])
    obtain ⟨b, hb⟩ := hminus (m - τ m) (by rw [map_sub, hτ, neg_sub])
    refine ⟨(a, b), ?_⟩
    rw [AddMonoidHom.coprod_apply, ha, hb, two_smul]
    abel

/-- CAP. **Rank formula over a quadratic field**: `rank E(K) = rank E(ℚ) + rank E^d(ℚ)` for
`K = ℚ(√d)`, `d < 0`, as cardinals. -/
theorem rank_quadratic_extension (E : WeierstrassCurve.Affine ℚ) (d : ℤ) (hd : d < 0)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (r : K) (hr : r ^ 2 = (d : K)) (σ : K →ₐ[ℚ] K) (hσ : σ r = -r) :
    Module.rank ℤ (E⁄K).Point = Module.rank ℤ E.Point +
      Module.rank ℤ (WeierstrassCurve.Affine.Point
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ)) := by
  have hfix := sigma_fixed hK d hd r hr σ hσ
  obtain ⟨φ, hφ, hσφ, hφs⟩ := exists_plus_hom E σ hfix
  obtain ⟨ψ, hψ, hσψ, hψs⟩ := exists_minus_hom E d hd.ne r hr σ hσ hfix
  exact rank_eq_add_of_involution φ ψ (Point.map σ) hφ hψ
    (map_sigma_invol E σ (sigma_invol hK d hd r hr σ hσ)) hσφ hσψ hφs hψs

/-- LITE (contingency only, not used by main; see the brief). -/
theorem exists_infinite_order_plus {A B M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] (φ : A →+ M) (ψ : B →+ M) (τ : M →+ M) (hτ : ∀ m, τ (τ m) = m)
    (hplus : ∀ m, τ m = m → ∃ a, φ a = m) (hminus : ∀ m, τ m = -m → ∃ b, ψ b = m)
    (hB : ∀ b : B, ∃ n : ℕ, n ≠ 0 ∧ n • b = 0)
    (m : M) (hm : ∀ n : ℕ, n ≠ 0 → n • m ≠ 0) : ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0 := by
  obtain ⟨a, ha⟩ := hplus (m + τ m) (by rw [map_add, hτ, add_comm])
  obtain ⟨b, hb⟩ := hminus (m - τ m) (by rw [map_sub, hτ, neg_sub])
  obtain ⟨n, hn, hnb⟩ := hB b
  refine ⟨a, fun k hk hka => ?_⟩
  apply hm (2 * k * n) (by positivity)
  have h2 : (2 : ℕ) • m = φ a + ψ b := by rw [ha, hb, two_nsmul]; abel
  have hk' : (k * n) • φ a = 0 := by
    rw [← map_nsmul, mul_nsmul, hka, nsmul_zero, map_zero]
  have hn' : (k * n) • ψ b = 0 := by
    rw [← map_nsmul, mul_comm, mul_nsmul, hnb, nsmul_zero, map_zero]
  have h3 : (2 * k * n) • m = (k * n) • ((2 : ℕ) • m) := by
    rw [smul_smul]; congr 1; ring
  rw [h3, h2, nsmul_add, hk', hn', add_zero]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3 := by
  intro h1 h2 h3 E hE L hL hord
  obtain ⟨d, hd, hheeg, L₁, hL₁, h0⟩ := h1 E L hL hord
  have := twist_isElliptic E d hd.ne
  obtain ⟨K, _, _, hK, r, σ, hr, hσ⟩ := exists_quadratic_field d hd
  classical
  have hrk := h2 E d L L₁ hd hheeg hL hord hL₁ h0 K hK ⟨r, hr⟩
  have hadd := rank_quadratic_extension E d hd hK r hr σ hσ
  have htors : Module.rank ℤ (WeierstrassCurve.Affine.Point
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve.Affine ℚ)) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨n, hn, hx⟩ := h3 _ L₁ hL₁ h0 x
    exact ⟨n, by exact_mod_cast hn, by rw [natCast_zsmul]; exact hx⟩
  have hK1 : Module.rank ℤ (E⁄K).Point = 1 := by
    have h := hrk
    rw [Module.finrank, Cardinal.toNat_eq_one] at h
    exact h
  rw [htors, add_zero] at hadd
  show Module.finrank ℤ E.Point = 1
  apply Module.finrank_eq_of_rank_eq
  rw [← hadd, hK1, Nat.cast_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
