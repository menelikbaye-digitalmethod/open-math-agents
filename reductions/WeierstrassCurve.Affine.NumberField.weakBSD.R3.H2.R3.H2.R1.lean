import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3

/-! Split the quadratic Artin factorization from continuation of its individual factors. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2
-- Credit: @theopavlove

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1

/-- Compare the chosen minimal models by composing the two choices with the given change. -/
lemma local_invariant (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) [W.IsElliptic] (v : VariableChange F) :
    (v • W).localPolynomial R = W.localPolynomial R := by
  let c₁ := (W.exists_isMinimal R).choose
  let c₂ := ((v • W).exists_isMinimal R).choose
  let c := c₂ * v * c₁⁻¹
  have hc : c • W.minimal R = (v • W).minimal R := by
    change (c₂ * v * c₁⁻¹) • (c₁ • W) = c₂ • (v • W)
    simp [mul_smul]
  haveI : (W.minimal R).IsElliptic := by
    change (c₁ • W).IsElliptic
    infer_instance
  haveI : IsMinimal R (c • W.minimal R) := hc ▸ inferInstanceAs (IsMinimal R ((v • W).minimal R))
  have hpoly := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.localPolynomial_eq_of_isMinimal_variableChange
    (R := R) (W.minimal R) c
  have aux : ∀ (A B : WeierstrassCurve F) [IsMinimal R A] [IsMinimal R B], A = B →
      (let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
       let a : ℤ := q + 1 - Nat.card (A.reduction R).toAffine.Point
       if A.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if A.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
       else if A.HasMultiplicativeReduction R then 1 + Polynomial.X else 1) =
      (let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
       let a : ℤ := q + 1 - Nat.card (B.reduction R).toAffine.Point
       if B.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if B.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
       else if B.HasMultiplicativeReduction R then 1 + Polynomial.X else 1) := by
    rintro A _ _ _ rfl
    rfl
  exact (hpoly.trans (aux _ _ hc)).symm

lemma lseries_invariant {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (v : VariableChange F) (s : ℂ) :
    (v • W).LSeries s = W.LSeries s := by
  have h : (v • W).LFunction = W.LFunction := by
    unfold WeierstrassCurve.LFunction
    congr 1
    funext p
    let φ := algebraMap F (p.adicCompletion F)
    change ((v • W).map φ).localEulerFactor _ = (W.map φ).localEulerFactor _
    rw [← W.map_variableChange v φ]
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    rw [local_invariant _ _ _]
  unfold WeierstrassCurve.LSeries
  rw [h]

/-- Artin factorization in the convergence half-plane. One may work with the good
Euler factors first, keeping a finite correction nonzero at the central point. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      ∃ (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧ ∀ z : ℂ, 3/2 < z.re →
          P z * (A⁄F).LSeries z = Q z * (A.LSeries z * D.LSeries z)

/-- Analytic descent: the two ground-field factors individually continue in the
quadratic situation, conditional on continuation of the base-changed curve. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (A⁄F) L) →
      ∃ L₁ L₂ : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H2 := by
  intro hfact hdesc K F _ _ _ _ _ _ _ _ _ _ a b d t v hdeg hd ht ht2
  dsimp only
  intro hA hD L hL
  let A : Affine K := ⟨0,0,0,a,b⟩
  haveI : A.IsElliptic := hA
  haveI : (A⁄F).IsElliptic := by
    change (A.map (algebraMap K F)).IsElliptic
    infer_instance
  have hinv (s : ℂ) : (v • (A⁄F)).LSeries s = (A⁄F).LSeries s := lseries_invariant _ v s
  have hbase : HasseWeil.HasMeromorphicContinuation (A⁄F) L :=
    ⟨hL.1, fun s hs ↦ (hL.2 s hs).trans (hinv s)⟩
  obtain ⟨L₁, L₂, h₁, h₂⟩ := hdesc K F a b d t hdeg hd ht ht2 hA hD ⟨L, hbase⟩
  obtain ⟨S, T, c, e, hP, hQ, hprod⟩ := hfact K F a b d t hdeg hd ht ht2 hA hD
  exact ⟨L₁, L₂, S, T, c, e, h₁, h₂, hP, hQ, fun z hz ↦ by rw [hinv z]; exact hprod z hz⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
