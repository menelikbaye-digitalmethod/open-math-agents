import Mathlib

/-!
Source: https://mathoverflow.net/questions/72930
Credit: Igor Belegradek

The question asks: What is the normalizer of `SO(2)` in `Diff(S²)`, where
`SO(2)` acts on the unit 2-sphere `S² ⊂ ℝ³` by rotations about the `z`-axis?

We formalize `S²` as `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with its
standard `C^∞` smooth manifold structure (`𝓡 2`) and `Diff(S²)` as the group
`S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2` of smooth diffeomorphisms. Alongside the rotations `rot θ`
about the `z`-axis, we define the reflections `sigma : (x, y, z) ↦ (x, -y, z)`
(which reverses `SO(2)` orientation) and `tau : (x, y, z) ↦ (x, y, -z)` (which
exchanges the north and south poles), generating a Klein four-group `⟨σ, τ⟩`.

The theorem gives an exact bijective classification of the normalizer:
1. A diffeomorphism `f ∈ Diff(S²)` normalizes `{rot θ | θ ∈ ℝ}` if and only if
   there exists a unique `(ε, δ) ∈ Bool × Bool` such that composing `f` with
   `σ^ε` and `τ^δ` yields a pole-fixing `SO(2)`-equivariant map of the global
   form `(x, y, z) ↦ (a z * x - b z * y, b z * x + a z * y, ψ z)` for smooth
   functions `a, b, ψ` on `[-1, 1]` satisfying `ψ(-1) = -1`, `ψ(1) = 1`,
   `ψ'(z) > 0` on `[-1, 1]`, and `(a(z)² + b(z)²)(1 - z²) = 1 - ψ(z)²`.
2. Conversely, every `(ε, δ)` and every triple `(a, b, ψ)` satisfying these
   exact conditions on `[-1, 1]` defines a unique smooth diffeomorphism `f` in
   the normalizer of `SO(2)` (no hidden pole boundary conditions remain).
3. The functions `(a, b, ψ)` are uniquely determined on `[-1, 1]` by the
   pole-fixing map `g`.
-/

namespace OMA.S_mo_72930

open scoped Manifold ContDiff

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : R3) 1

/-- Construct a vector in `ℝ³` from its three coordinates. -/
noncomputable def mkR3 (x y z : ℝ) : R3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => x
    | 1 => y
    | 2 => z

/-- Restrict a linear isometry of `ℝ³` to a smooth diffeomorphism of `S²`. -/
noncomputable def ofLinearIsometryEquiv (L : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 where
  toFun p := ⟨L p.1, by simp⟩
  invFun p := ⟨L.symm p.1, by simp⟩
  left_inv p := Subtype.ext (L.symm_apply_apply p.1)
  right_inv p := Subtype.ext (L.apply_symm_apply p.1)
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (L.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
  contMDiff_invFun := by
    have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _

/-- Rotation of `ℝ³` about the `z`-axis by angle `θ`. -/
noncomputable def rotLinear (θ : ℝ) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun v := mkR3 (v 0 * Real.cos θ - v 1 * Real.sin θ) (v 0 * Real.sin θ + v 1 * Real.cos θ) (v 2)
  invFun v := mkR3 (v 0 * Real.cos (-θ) - v 1 * Real.sin (-θ))
    (v 0 * Real.sin (-θ) + v 1 * Real.cos (-θ)) (v 2)
  map_add' u v := by
    ext i
    match i with
    | 0 =>
      change (u 0 + v 0) * Real.cos θ - (u 1 + v 1) * Real.sin θ =
        (u 0 * Real.cos θ - u 1 * Real.sin θ) + (v 0 * Real.cos θ - v 1 * Real.sin θ)
      ring
    | 1 =>
      change (u 0 + v 0) * Real.sin θ + (u 1 + v 1) * Real.cos θ =
        (u 0 * Real.sin θ + u 1 * Real.cos θ) + (v 0 * Real.sin θ + v 1 * Real.cos θ)
      ring
    | 2 => rfl
  map_smul' c v := by
    ext i
    match i with
    | 0 =>
      change (c * v 0) * Real.cos θ - (c * v 1) * Real.sin θ =
        c * (v 0 * Real.cos θ - v 1 * Real.sin θ)
      ring
    | 1 =>
      change (c * v 0) * Real.sin θ + (c * v 1) * Real.cos θ =
        c * (v 0 * Real.sin θ + v 1 * Real.cos θ)
      ring
    | 2 => rfl
  left_inv v := by
    ext i
    match i with
    | 0 =>
      change (v 0 * Real.cos θ - v 1 * Real.sin θ) * Real.cos (-θ) -
        (v 0 * Real.sin θ + v 1 * Real.cos θ) * Real.sin (-θ) = v 0
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    | 1 =>
      change (v 0 * Real.cos θ - v 1 * Real.sin θ) * Real.sin (-θ) +
        (v 0 * Real.sin θ + v 1 * Real.cos θ) * Real.cos (-θ) = v 1
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination v 1 * Real.cos_sq_add_sin_sq θ
    | 2 => rfl
  right_inv v := by
    ext i
    match i with
    | 0 =>
      change (v 0 * Real.cos (-θ) - v 1 * Real.sin (-θ)) * Real.cos θ -
        (v 0 * Real.sin (-θ) + v 1 * Real.cos (-θ)) * Real.sin θ = v 0
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    | 1 =>
      change (v 0 * Real.cos (-θ) - v 1 * Real.sin (-θ)) * Real.sin θ +
        (v 0 * Real.sin (-θ) + v 1 * Real.cos (-θ)) * Real.cos θ = v 1
      rw [Real.cos_neg, Real.sin_neg]
      linear_combination v 1 * Real.cos_sq_add_sin_sq θ
    | 2 => rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (v 0 * Real.cos θ - v 1 * Real.sin θ) ^ 2 +
      (v 0 * Real.sin θ + v 1 * Real.cos θ) ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Reflection `(x, y, z) ↦ (x, -y, z)` of `ℝ³`. -/
noncomputable def sigmaLinear : R3 ≃ₗᵢ[ℝ] R3 where
  toFun v := mkR3 (v 0) (-v 1) (v 2)
  invFun v := mkR3 (v 0) (-v 1) (v 2)
  map_add' u v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => change -(u 1 + v 1) = -u 1 + -v 1; ring
    | 2 => rfl
  map_smul' c v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => change -(c * v 1) = c * (-v 1); ring
    | 2 => rfl
  left_inv v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => exact neg_neg (v 1)
    | 2 => rfl
  right_inv v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => exact neg_neg (v 1)
    | 2 => rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change v 0 ^ 2 + (-v 1) ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    ring

/-- Reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ³`. -/
noncomputable def tauLinear : R3 ≃ₗᵢ[ℝ] R3 where
  toFun v := mkR3 (v 0) (v 1) (-v 2)
  invFun v := mkR3 (v 0) (v 1) (-v 2)
  map_add' u v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => change -(u 2 + v 2) = -u 2 + -v 2; ring
  map_smul' c v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => change -(c * v 2) = c * (-v 2); ring
  left_inv v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact neg_neg (v 2)
  right_inv v := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact neg_neg (v 2)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change v 0 ^ 2 + v 1 ^ 2 + (-v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    ring

/-- Rotation of `S²` about the `z`-axis by angle `θ`. -/
noncomputable def rot (θ : ℝ) : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  ofLinearIsometryEquiv (rotLinear θ)

/-- Reflection `(x, y, z) ↦ (x, -y, z)` on `S²`. -/
noncomputable def sigma : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  ofLinearIsometryEquiv sigmaLinear

/-- Reflection `(x, y, z) ↦ (x, y, -z)` on `S²`. -/
noncomputable def tau : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  ofLinearIsometryEquiv tauLinear

/-- Element of the Klein four-group `⟨σ, τ⟩` indexed by `(ε, δ) : Bool × Bool`. -/
noncomputable def signReflect (ε δ : Bool) : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  (if ε then sigma else Diffeomorph.refl (𝓡 2) S2 ∞).trans
    (if δ then tau else Diffeomorph.refl (𝓡 2) S2 ∞)

/-- `f` lies in the normalizer of the `SO(2)` subgroup `{rot θ | θ : ℝ}` in `Diff(S²)`. -/
def normalizesSO2 (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) : Prop :=
  Set.range (fun θ => f.symm.trans ((rot θ).trans f)) = Set.range rot

/-- Smooth data `(a, b, ψ)` on `[-1, 1]` parametrizing an orientation-preserving meridian push
and parallel twist in the pole-fixing centralizer of `SO(2)` in `Diff(S²)`. -/
def IsPoleFixingData (a b ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ a (Set.Icc (-1) 1) ∧
  ContDiffOn ℝ ∞ b (Set.Icc (-1) 1) ∧
  ContDiffOn ℝ ∞ ψ (Set.Icc (-1) 1) ∧
  ψ (-1) = -1 ∧
  ψ 1 = 1 ∧
  (∀ z ∈ Set.Icc (-1) 1, 0 < derivWithin ψ (Set.Icc (-1) 1) z) ∧
  (∀ z ∈ Set.Icc (-1) 1, (a z ^ 2 + b z ^ 2) * (1 - z ^ 2) = 1 - ψ z ^ 2)

/-- `g : S² → S²` is given on all of `S²` by
`(x, y, z) ↦ (a z * x - b z * y, b z * x + a z * y, ψ z)`. -/
def HasFormula (g : S2 → S2) (a b ψ : ℝ → ℝ) : Prop :=
  ∀ p : S2,
    (g p : R3) 0 = a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1 ∧
    (g p : R3) 1 = b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1 ∧
    (g p : R3) 2 = ψ ((p : R3) 2)

theorem main :
    (∀ f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2,
      normalizesSO2 f ↔
        ∃! s : Bool × Bool,
          ∃ a b ψ : ℝ → ℝ,
            IsPoleFixingData a b ψ ∧
            HasFormula (f.trans (signReflect s.1 s.2)) a b ψ) ∧
    (∀ (ε δ : Bool) (a b ψ : ℝ → ℝ),
      IsPoleFixingData a b ψ →
        ∃! f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2,
          normalizesSO2 f ∧
          HasFormula (f.trans (signReflect ε δ)) a b ψ) ∧
    (∀ (a₁ b₁ ψ₁ a₂ b₂ ψ₂ : ℝ → ℝ) (g : S2 → S2),
      IsPoleFixingData a₁ b₁ ψ₁ →
      IsPoleFixingData a₂ b₂ ψ₂ →
      HasFormula g a₁ b₁ ψ₁ →
      HasFormula g a₂ b₂ ψ₂ →
      ∀ z ∈ Set.Icc (-1) 1, a₁ z = a₂ z ∧ b₁ z = b₂ z ∧ ψ₁ z = ψ₂ z) := by
  sorry

end OMA.S_mo_72930
