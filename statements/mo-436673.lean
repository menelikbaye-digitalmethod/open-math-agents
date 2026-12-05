import Mathlib

/-!
# MathOverflow 436673: Effect of the surjectivity of Galois representation

Source: https://mathoverflow.net/questions/436673

**The question.** `K` is a number field, `E` an elliptic curve over `K`, `m` an integer, and
`ρ : Gal(K̄/K) → GL₂(ℤ/mℤ)` is the Galois representation on `E[m]`. The asker recalls that the
Weil pairing gives `ζ_m ∈ K(E[m])` and `σ(ζ_m) = ζ_m ^ det ρ(σ)` (`ζ_m` a primitive `m`-th root of
unity), supposes `im ρ = GL₂(ℤ/mℤ)`, and asks: "isn't it true that the fixed field of
`SL₂(ℤ/mℤ)` corresponds to `K(ζ_m)`?"

**The claim formalized (the affirmative answer).** For every number field `K`, every elliptic curve
`E` over `K` and every integer `m ≥ 1`: if `ρ` is the representation of `Gal(K̄/K)` on
`E[m] ≅ (ℤ/m)²` (with respect to some basis), `ζ` is a primitive `m`-th root of unity in `K̄` with
`σ ζ = ζ ^ det ρ(σ)` for all `σ`, and `ρ` is surjective, then the fixed field in `K̄` of
`ρ⁻¹(SL₂(ℤ/m))` is `K(ζ)`.

## Conventions and reading choices

* `K : Type` with `[NumberField K]`; `K̄` is any algebraic closure of `K` (`Kbar` with
  `[IsAlgClosure K Kbar]`) and `Gal(K̄/K)` is the group `Kbar ≃ₐ[K] Kbar` of `K`-algebra
  automorphisms (`K̄/K` is Galois since `K` has characteristic `0`). Universe `0` loses nothing:
  number fields and their algebraic closures are countable.
* `E : WeierstrassCurve K` with `[E.IsElliptic]` (unit discriminant): an elliptic curve in general
  Weierstrass form. `E(K̄)` is `(E.toAffine⁄Kbar).Point` (the nonsingular points over `K̄` together
  with the point at infinity, with Mathlib's group law) and `E[m]` is `AddSubgroup.torsionBy`
  of it. The instance `[DecidableEq Kbar]` is only needed by Mathlib's definition of the group law;
  every instance will do (there is always the classical one).
* `m : ℕ` with `0 < m`: this is the question's "any integer `m`" (for `m = 0` or `m < 0` the objects
  `ℤ/mℤ`, `E[m]`, "primitive `m`-th root of unity" are not what the question means).
* The representation. For `m ≥ 1` and characteristic `0` one has `E[m] ≅ (ℤ/m)²`, and the question's
  `ρ` is the matrix of the Galois action on `E[m]` in a basis. We take an arbitrary group
  isomorphism `b : E[m] ≃+ (Fin 2 → ZMod m)` (a choice of basis; the claim is for every choice) and a
  homomorphism `ρ : Gal(K̄/K) →* GL₂(ZMod m)` with `b (σ P) = ρ(σ) * b(P)` for all `σ` and
  `P ∈ E[m]` (matrices act on column vectors). Here `σ P` is `galAct E m σ P`: `σ` applied to the
  coordinates of `P` (Mathlib's `WeierstrassCurve.Affine.Point.map`), a left action. Given `b`,
  the matrix `ρ(σ)` is uniquely determined by this equation, so `ρ` is the Galois representation
  of the question.
* The Weil pairing facts `σ(ζ_m) = ζ_m ^ det ρ(σ)` are part of the question's setup ("we know
  from Weil-pairing that ..."). Mathlib has no Weil pairing, so this identity is the hypothesis
  `hw`; it is a theorem for every `E`, every basis and every primitive `m`-th root of unity `ζ`
  (it follows from the bilinear, alternating, nondegenerate and Galois invariant Weil pairing,
  Silverman AEC III.8.1), so it excludes no instance of the question. The exponent
  `det ρ(σ) ∈ ℤ/m` is read through `ZMod.val`, its representative in `[0, m)` (well defined
  since `ζ ^ m = 1`). The other fact quoted, `ζ_m ∈ K(E[m])`, is a consequence of `hw`: if `σ` fixes
  `K(E[m])` then `ρ(σ) = 1`, so `σ ζ = ζ ^ 1 = ζ`; it is not repeated.
* "`im ρ = GL₂(ℤ/mℤ)`" is `Function.Surjective ρ`.
* "The fixed field of `SL₂(ℤ/mℤ)`" is the fixed field (`IntermediateField.fixedField`) of the
  subgroup `ρ⁻¹(SL₂(ℤ/m))` of `Gal(K̄/K)`, where `SL₂(ℤ/m) ≤ GL₂(ℤ/m)` is the image of
  `Matrix.SpecialLinearGroup.toGL` (`SL2inGL`). Since this subgroup contains `ker ρ`, this is the
  same as the fixed field, inside `K(E[m])`, of `SL₂ ≤ GL₂ ≅ Gal(K(E[m])/K)`.
  `K(ζ)` is `IntermediateField.adjoin K {ζ}`.
* Remark (not a convention). Once `hw` is granted, the conclusion follows from Galois theory
  alone: `σ ∈ ρ⁻¹(SL₂)` iff `det ρ(σ) = 1` iff `σ ζ = ζ`. The curve `E` enters only through the
  definition of `ρ`, and surjectivity is not needed; both are kept because the question has them.
-/

namespace OMA.S_mo_436673

open WeierstrassCurve WeierstrassCurve.Affine

/-- The action of `σ ∈ Gal(K̄/K)` on the `m`-torsion `E[m]` of `E(K̄)`: apply `σ` to the coordinates
of a point (`Point.map`); it preserves `E[m]` because it is additive. -/
noncomputable def galAct {K Kbar : Type} [Field K] [Field Kbar] [Algebra K Kbar] [DecidableEq Kbar]
    (E : WeierstrassCurve K) (m : ℕ) (σ : Kbar ≃ₐ[K] Kbar) :
    AddSubgroup.torsionBy (E.toAffine⁄Kbar).Point m →+
      AddSubgroup.torsionBy (E.toAffine⁄Kbar).Point m :=
  ((Point.map (W' := E.toAffine) (S := K) (σ : Kbar →ₐ[K] Kbar)).comp
      (AddSubgroup.subtype _)).codRestrict _ fun P => by
    have h : m • (P : (E.toAffine⁄Kbar).Point) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.2
    refine AddSubgroup.torsionBy.nsmul_iff.mpr ?_
    rw [AddMonoidHom.comp_apply, ← map_nsmul]
    simp only [AddSubgroup.coe_subtype]
    rw [h, map_zero]

/-- `SL₂(ℤ/m)` as a subgroup of `GL₂(ℤ/m)`: the image of `SpecialLinearGroup.toGL`
(the invertible matrices of determinant `1`). -/
def SL2inGL (m : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :=
  (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) →*
    Matrix.GeneralLinearGroup (Fin 2) (ZMod m)).range

theorem main :
    ∀ (K : Type) [Field K] [NumberField K]
      (Kbar : Type) [Field Kbar] [Algebra K Kbar] [IsAlgClosure K Kbar] [DecidableEq Kbar]
      (E : WeierstrassCurve K) [E.IsElliptic]
      (m : ℕ) (hm : 0 < m)
      (b : AddSubgroup.torsionBy (E.toAffine⁄Kbar).Point m ≃+ (Fin 2 → ZMod m))
      (ρ : (Kbar ≃ₐ[K] Kbar) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
      (hρ : ∀ (σ : Kbar ≃ₐ[K] Kbar) (P : AddSubgroup.torsionBy (E.toAffine⁄Kbar).Point m),
        b (galAct E m σ P) = Matrix.mulVec (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m)) (b P))
      (ζ : Kbar) (hζ : IsPrimitiveRoot ζ m)
      (hw : ∀ σ : Kbar ≃ₐ[K] Kbar,
        σ ζ = ζ ^ (Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m))).val)
      (hsurj : Function.Surjective ρ),
      IntermediateField.fixedField (Subgroup.comap ρ (SL2inGL m)) =
        IntermediateField.adjoin K {ζ} := by
  sorry

end OMA.S_mo_436673
