import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2
-- (analytic rank 0 implies Mordell-Weil rank 0).
-- Credit: @ancientastronauttheorist
--
-- The classical architecture of the Gross-Zagier-Kolyvagin proof, with the three deep inputs
-- isolated and the quadratic-twist descent proved here.
-- Notation: for d : ℤ, E^d is the quadratic twist y² = x³ + d(b₂/4)x² + d²(b₄/2)x + d³(b₆/4).
-- Heegner condition on d (no conductor needed): every prime p dividing
--     2 · num(Δ) · den(a₁) ⋯ den(a₆) is prime to d and d is a square mod p³, i.e. p splits in ℚ(√d).
-- H1 (Bump-Friedberg-Hoffstein 1990, Murty-Murty 1991, Friedberg-Hoffstein 1995 with prescribed
--     local conditions): if ord_{s=1} L(E,s) = 0 there is a Heegner d < 0 with ord_{s=1} L(E^d,s) = 1.
-- H2 (Gross-Zagier 1986, with Waldspurger / Bump-Friedberg-Hoffstein for the auxiliary field):
--     analytic rank 1 gives a rational point of infinite order.
-- H3 (Gross-Zagier + Kolyvagin 1988-90 over K = ℚ(√d), under the Heegner hypothesis): if
--     ord L(E) = 0 and ord L(E^d) = 1, so ord L(E/K) = 1, then E(K) has ℤ-rank at most 1.
-- main: constructs K = ℚ[X]/(X² - d), the base-change embedding E(ℚ) → E(K), and the twist
--     embedding E^d(ℚ) → E(K), (x, y) ↦ (x/d, y/(d√d) - (a₁x/d + a₃)/2), proves both are injective
--     group homomorphisms landing in the +1 and -1 eigenspaces of Gal(K/ℚ), so a point of infinite
--     order in each would give rank E(K) ≥ 2, against H3. Along the way it proves that a change of
--     Weierstrass variables induces an injective homomorphism of groups of points.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 1

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 1 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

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

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2 := by
  intro h1 h2 h3 E hE L hL h0
  by_contra hne
  obtain ⟨Q, hQ⟩ := exists_infinite_order_of_finrank_ne_zero hne
  obtain ⟨d, hd, hheeg, L₁, hL₁, h1ord⟩ := h1 E L hL h0
  have := twist_isElliptic E d hd.ne
  obtain ⟨R, hR⟩ := h2 _ L₁ hL₁ h1ord
  obtain ⟨K, _, _, hK, r, σ, hr, hσ⟩ := exists_quadratic_field d hd
  classical
  have hrank := h3 E d L L₁ hd hheeg hL h0 hL₁ h1ord K hK ⟨r, hr⟩
  obtain ⟨φ, hφ, hσφ⟩ := exists_baseChange_hom E σ
  obtain ⟨ψ, hψ, hσψ⟩ := exists_twist_hom E d hd.ne r hr σ hσ
  have h2le := two_le_rank_of_eigen φ ψ (Point.map σ) hφ hψ hσφ hσψ Q hQ R hR
  exact absurd (h2le.trans hrank) (by norm_num)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1
