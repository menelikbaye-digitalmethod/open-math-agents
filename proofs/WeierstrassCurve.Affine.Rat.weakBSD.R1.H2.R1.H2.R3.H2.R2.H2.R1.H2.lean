import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
Complex multiplication by a square root of -1 on Gaussian Sha.

Over the Gaussian field `K = ℚ(ζ₄)` the curve `y² = x³ + z x` has the automorphism
`(x, y) ↦ (-x, -ζ y)`, the coordinate change with `u = ζ`, `r = s = t = 0`, which fixes the
equation because `u⁴ = 1` and `a₁ = a₂ = a₃ = a₆ = 0`. It squares to `(x, y) ↦ (x, -y)`, the
negation. Since `ζ ∈ K` is fixed by the absolute Galois group of `K`, the automorphism of the
geometric points is a morphism `f` of Galois modules with `f ≫ f = -𝟙`. The induced map on
continuous cohomology preserves the locally trivial classes, and `map (-𝟙) = -𝟙` on cohomology,
so it restricts to an additive automorphism of Sha whose square is negation.
-/

namespace OMA.GaussianShaCM

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine

universe u v

section Neg

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma resolutionMap_neg_id (X : TopRep k G) (i : ℕ) :
    resolutionMap (ContinuousMonoidHom.id G) (-𝟙 X) i = -𝟙 (resolutionX X i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [resolutionMap_succ, ih]
    ext F x
    rfl

lemma cochainsMap_neg_id (X : TopRep k G) :
    cochainsMap (ContinuousMonoidHom.id G) (-𝟙 X) = -𝟙 (homogeneousCochains X) := by
  ext i : 1
  erw [cochainsMap_f, resolutionMap_neg_id]
  ext v
  rfl

lemma map_neg_id (X : TopRep k G) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (-𝟙 X) n = -𝟙 _ := by
  show HomologicalComplex.homologyMap (cochainsMap (ContinuousMonoidHom.id G) (-𝟙 X)) n = _
  rw [cochainsMap_neg_id, HomologicalComplex.homologyMap_neg, HomologicalComplex.homologyMap_id]

end Neg

lemma some_congr {L : Type*} [Field L] [DecidableEq L] {V : Affine L} {x₁ x₂ y₁ y₂ : L}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : V.Nonsingular x₁ y₁) :
    ∃ h₂ : V.Nonsingular x₂ y₂, (Point.some x₁ y₁ h₁ : V.Point) = .some x₂ y₂ h₂ := by
  subst hx hy
  exact ⟨h₁, rfl⟩

/-- Multiplication by a square root of `-1` on a curve `y² = x³ + a₄ x`. -/
lemma cm_equiv {L : Type*} [Field L] [DecidableEq L] (V : WeierstrassCurve L) [V.IsElliptic]
    (u : L) (hu : u ^ 2 = -1) (h1 : V.a₁ = 0) (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) (h6 : V.a₆ = 0) :
    ∃ e : V.toAffine.Point ≃+ V.toAffine.Point, ∀ (x y : L) (h : V.toAffine.Nonsingular x y),
      ∃ h', e (.some x y h) = .some (-x) (-u * y) h' := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    norm_num at hu
  let C : VariableChange L := ⟨Units.mk0 u hu0, 0, 0, 0⟩
  have hCu : ((C.u : Lˣ) : L) = u := rfl
  have hu4 : u ^ 4 = 1 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
    norm_num
  have hC : C • V = V := by
    ext
    · rw [variableChange_a₁, h1]; simp [C]
    · rw [variableChange_a₂, h1, h2]; simp [C]
    · rw [variableChange_a₃, h1, h3]; simp [C]
    · rw [variableChange_a₄, h1, h2, h3]
      simp only [C, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
      linear_combination (-V.a₄) * hu4
    · rw [variableChange_a₆, h1, h2, h3, h6]; simp [C]
  have key := geometric_variableChange_equiv V C
  rw [hC] at key
  obtain ⟨e, he⟩ := key
  refine ⟨e, fun x y h => ?_⟩
  obtain ⟨h', he'⟩ := he x y h
  obtain ⟨h'', hh⟩ := some_congr (V := V.toAffine) (x₂ := -x) (y₂ := -u * y)
    (by rw [hCu, hu]; simp [C]) (by rw [hCu]; simp [C]; linear_combination (u * y) * hu) h'
  exact ⟨h'', he'.trans hh⟩

open scoped Classical in
/-- The Galois-equivariant CM action induces an automorphism of Sha squaring to `-1`. -/
lemma sha_cm {K : Type} [Field K] [NumberField K] (W : Affine K) [W.IsElliptic]
    (ι : K) (hι : ι ^ 2 = -1) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h6 : W.a₆ = 0) :
    ∃ i : W.tateShafarevich ≃+ W.tateShafarevich, ∀ x, i (i x) = -x := by
  let Kb := AlgebraicClosure K
  let V : WeierstrassCurve Kb := W⁄Kb
  have : V.IsElliptic := inferInstanceAs ((WeierstrassCurve.map W (algebraMap K Kb)).IsElliptic)
  let u : Kb := algebraMap K Kb ι
  have hu : u ^ 2 = -1 := by simp only [u, ← map_pow, hι, map_neg, map_one]
  obtain ⟨e, he⟩ := cm_equiv V u hu (by simp [V, h1]) (by simp [V, h2]) (by simp [V, h3])
    (by simp [V, h6])
  have comm (σ : Field.absoluteGaloisGroup K) (Q : (W⁄Kb).Point) :
      e (Point.map (W' := W) σ.toAlgHom Q) = Point.map (W' := W) σ.toAlgHom (e Q) := by
    cases Q with
    | zero =>
      change e 0 = Point.map (W' := W) σ.toAlgHom (e 0)
      simp
    | some x y h =>
      obtain ⟨hp, hpoint⟩ := he x y h
      rw [Point.map_some, hpoint, Point.map_some]
      obtain ⟨_, he2⟩ := he _ _ _
      rw [he2]
      have hσu : σ.toAlgHom u = u := σ.toAlgHom.commutes ι
      simp [hσu]
      exact neg_mul _ _
  have hsq (Q : (W⁄Kb).Point) : e (e Q) = -Q := by
    cases Q with
    | zero =>
      change e (e 0) = -0
      simp
    | some x y h =>
      obtain ⟨hp, hpoint⟩ := he x y h
      rw [hpoint]
      obtain ⟨hq, hpoint2⟩ := he _ _ hp
      rw [hpoint2, Point.neg_some]
      obtain ⟨_, hh⟩ := some_congr (V := (W⁄Kb)) (x₂ := x) (y₂ := (W⁄Kb).negY x y)
        (neg_neg x) (by simp [Affine.negY, h1, h3]; linear_combination y * hu) hq
      exact hh
  let A := W.galoisRepresentation
  let ee : A ≃+ A := e
  have hcomm (σ : Field.absoluteGaloisGroup K) (x : A) :
      ee (A.ρ σ x) = A.ρ σ (ee x) := comm σ x
  let : DiscreteTopology A := ⟨rfl⟩
  let f : A ⟶ A := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (X := A) (Y := A) {
    toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }
  have hff : CategoryStruct.comp f f = -𝟙 A := by
    ext x
    exact hsq x
  let ψ : W.tateShafarevich →+ W.tateShafarevich :=
    ((ContinuousCohomology.map (X := A) (Y := A)
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom.toAddMonoidHom.comp
      W.tateShafarevich.subtype).codRestrict _ fun x =>
      ⟨shaMapsLocalZero (K := K) (A := A) (B := A) (n := 1) (x := x.val)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion) f x.property.1,
       shaMapsLocalZero (K := K) (A := A) (B := A) (n := 1) (x := x.val)
        (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦
          v.adicCompletion K) f x.property.2⟩
  have hψ (x : W.tateShafarevich) : ψ (ψ x) = -x := by
    apply Subtype.ext
    have eq := (shaCoefficientComp f f 1).trans
      ((congrArg (fun g : A ⟶ A => ContinuousCohomology.map (X := A) (Y := A)
        (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) hff).trans (map_neg_id A 1))
    exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq
  have hl : Function.LeftInverse (fun x => -ψ x) ψ := fun x => by
    simp only [hψ, neg_neg]
  have hr : Function.RightInverse (fun x => -ψ x) ψ := fun x => by
    simp only [map_neg, hψ, neg_neg]
  exact ⟨AddEquiv.mk ⟨ψ, fun x => -ψ x, hl, hr⟩ (fun x y => ψ.map_add x y), hψ⟩

theorem target : ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich
    ∃ i : S ≃+ S, ∀ x : S, i (i x) = -x := by
  intro z hz _ _ F S
  let K := CyclotomicField 4 ℚ
  haveI : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hι : (IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 = -1 :=
    (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  have hF : F.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simp [F, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hz]
  haveI : (F.baseChange K).toAffine.IsElliptic :=
    inferInstanceAs ((WeierstrassCurve.map F (algebraMap ℚ K)).IsElliptic)
  exact sha_cm (F.baseChange K).toAffine _ hι (by simp [F]) (by simp [F]) (by simp [F])
    (by simp [F])

end OMA.GaussianShaCM

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H2 :=
  OMA.GaussianShaCM.target
