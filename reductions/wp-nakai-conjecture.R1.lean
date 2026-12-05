import OMAStatements.S_wp_nakai_conjecture

/-!
Reduction of Nakai's conjecture for reduced finite-type complex algebras into the low-dimensional
case (ringKrullDim A <= 1, proved for algebraic curves by Mount and Villamayor in 1973) and the
higher-dimensional case (1 < ringKrullDim A, surfaces and higher-dimensional varieties).

Unconditional results established before splitting:
1. Filtration monotonicity hasOrderAtMost_mono (m <= n implies HasOrderAtMost m D ->
   HasOrderAtMost n D) and vanishing-operator order bounds hasOrderAtMost_zero_op across all n.
2. Exact structure theorem hasOrderAtMost_one_iff proving that an operator D in Module.End C A has
   Grothendieck order <= 1 if and only if D = d.toLinearMap + Algebra.lmul C A c for a C-derivation
   d and element c in A, together with unconditional membership of all operators of order <= 1 in
   generatedByDerivations A (nakai_iff_order_ge_two).
3. Unconditional proofs of Algebra.Smooth C A for the trivial ring (Spec 0, via projective
   splitting of subsingleton Kaehler differentials and vanishing H1Cotangent) and for reduced
   complex points where algebraMap C A is surjective (Spec C), plus Noetherianity and finite
   presentation for all remaining finite-type algebras.
-/

open OMA.S_wp_nakai_conjecture

namespace OMA.R_wp_nakai_conjecture_R1

private lemma lmul_apply_eq {A : Type} [CommRing A] [Algebra ℂ A] (a x : A) :
    Algebra.lmul ℂ A a x = a * x := rfl

private lemma hasOrderAtMost_zero_op {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ n : ℕ, HasOrderAtMost n (0 : Module.End ℂ A)
  | 0 => ⟨0, by simp⟩
  | n + 1 => fun a => by
      simpa using hasOrderAtMost_zero_op n

private lemma hasOrderAtMost_succ_of_self {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ {n : ℕ} {D : Module.End ℂ A}, HasOrderAtMost n D → HasOrderAtMost (n + 1) D := by
  intro n
  induction n with
  | zero =>
    rintro D ⟨b, rfl⟩ a
    have hcomm : Algebra.lmul ℂ A b * Algebra.lmul ℂ A a -
        Algebra.lmul ℂ A a * Algebra.lmul ℂ A b = 0 := by
      ext x
      simp [mul_left_comm]
    rw [hcomm]
    exact hasOrderAtMost_zero_op 0
  | succ n ih =>
    intro D hD a
    exact ih (hD a)

private lemma hasOrderAtMost_mono {A : Type} [CommRing A] [Algebra ℂ A]
    {m n : ℕ} (hmn : m ≤ n) {D : Module.End ℂ A} (hD : HasOrderAtMost m D) :
    HasOrderAtMost n D := by
  induction hmn with
  | refl => exact hD
  | step _ ih => exact hasOrderAtMost_succ_of_self ih

private lemma hasOrderAtMost_one_iff {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Module.End ℂ A) :
    HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c := by
  constructor
  · intro hD
    let D₀ : A →ₗ[ℂ] A := D - Algebra.lmul ℂ A (D 1)
    have hD₀_one : D₀ 1 = 0 := by
      simp [D₀]
    have hleib : ∀ a b : A, D₀ (a * b) = a • D₀ b + b • D₀ a := by
      intro a b
      obtain ⟨u, hu⟩ := hD a
      have hu1 := LinearMap.congr_fun hu 1
      simp only [LinearMap.sub_apply, Module.End.mul_apply, lmul_apply_eq, mul_one] at hu1
      have hub := LinearMap.congr_fun hu b
      simp only [LinearMap.sub_apply, Module.End.mul_apply, lmul_apply_eq] at hub
      rw [← hu1] at hub
      simp only [D₀, LinearMap.sub_apply, lmul_apply_eq, smul_eq_mul]
      calc D (a * b) - D 1 * (a * b)
          = (D (a * b) - a * D b) + a * D b - D 1 * (a * b) := by ring
        _ = (D a - a * D 1) * b + a * D b - D 1 * (a * b) := by rw [hub]
        _ = a * (D b - D 1 * b) + b * (D a - D 1 * a) := by ring
    let d : Derivation ℂ A A :=
      { toLinearMap := D₀
        map_one_eq_zero' := hD₀_one
        leibniz' := hleib }
    refine ⟨d, D 1, ?_⟩
    ext x
    simp [d, D₀]
  · rintro ⟨d, c, rfl⟩ a
    refine ⟨d a, ?_⟩
    ext x
    have hl := d.leibniz a x
    simp only [smul_eq_mul] at hl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      lmul_apply_eq, Derivation.coeFn_coe]
    rw [hl]
    ring

private lemma mem_generatedByDerivations_of_le_one {A : Type} [CommRing A] [Algebra ℂ A]
    {n : ℕ} (hn : n ≤ 1) {D : Module.End ℂ A} (hD : HasOrderAtMost n D) :
    D ∈ generatedByDerivations A := by
  obtain ⟨d, c, rfl⟩ := (hasOrderAtMost_one_iff D).mp (hasOrderAtMost_mono hn hD)
  apply Subalgebra.add_mem
  · exact Algebra.subset_adjoin (Or.inr ⟨d, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨c, rfl⟩)

private lemma nakai_iff_order_ge_two (A : Type) [CommRing A] [Algebra ℂ A] :
    (∀ (n : ℕ) (D : Module.End ℂ A), HasOrderAtMost n D → D ∈ generatedByDerivations A) ↔
      (∀ (n : ℕ), 2 ≤ n → ∀ (D : Module.End ℂ A),
        HasOrderAtMost n D → D ∈ generatedByDerivations A) := by
  constructor
  · intro h n _ D hD
    exact h n D hD
  · intro h n D hD
    by_cases hn : n ≤ 1
    · exact mem_generatedByDerivations_of_le_one hn hD
    · have hn2 : 2 ≤ n := by omega
      exact h n hn2 D hD

private lemma smooth_of_not_nontrivial {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (hnt : ¬ Nontrivial A) : Algebra.Smooth ℂ A := by
  have h10 : (1 : A) = 0 := by
    by_contra hne
    exact hnt ⟨1, 0, hne⟩
  have hzero_mod : ∀ {M : Type} [AddCommGroup M] [Module A M] (m : M), m = 0 := by
    intro M _ _ m
    calc m = (1 : A) • m := (one_smul A m).symm
      _ = (0 : A) • m := by rw [h10]
      _ = 0 := zero_smul A m
  have hproj : Module.Projective A Ω[A⁄ℂ] :=
    Module.Projective.of_split (0 : Ω[A⁄ℂ] →ₗ[A] A) (0 : A →ₗ[A] Ω[A⁄ℂ])
      (LinearMap.ext fun ω => (hzero_mod ω).symm)
  have hsub : Subsingleton (Algebra.H1Cotangent ℂ A) :=
    Subsingleton.intro (fun x y => (hzero_mod x).trans (hzero_mod y).symm)
  have hfp : Algebra.FinitePresentation ℂ A :=
    (Algebra.FinitePresentation.of_finiteType (R := ℂ) (A := A)).mp inferInstance
  exact ⟨⟨hproj, hsub⟩, hfp⟩

private lemma smooth_of_surjective_algebraMap {A : Type} [CommRing A] [Algebra ℂ A]
    (hnt : Nontrivial A) (hsurj : Function.Surjective (algebraMap ℂ A)) :
    Algebra.Smooth ℂ A := by
  rcases hnt with ⟨x, y, hxy⟩
  have hinj : Function.Injective (algebraMap ℂ A) := by
    intro z₁ z₂ hz
    by_contra hne
    have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmap0 : algebraMap ℂ A (z₁ - z₂) = 0 := by
      rw [map_sub, hz, sub_self]
    have hone0 : (1 : A) = 0 := by
      calc (1 : A) = algebraMap ℂ A ((z₁ - z₂) * (z₁ - z₂)⁻¹) := by
              rw [mul_inv_cancel₀ hsub, map_one]
        _ = algebraMap ℂ A (z₁ - z₂) * algebraMap ℂ A (z₁ - z₂)⁻¹ := map_mul _ _ _
        _ = 0 := by rw [hmap0, zero_mul]
    apply hxy
    calc x = 1 * x := (one_mul x).symm
      _ = 0 * x := by rw [hone0]
      _ = 0 * y := by rw [zero_mul, zero_mul]
      _ = 1 * y := by rw [← hone0]
      _ = y := one_mul y
  let e : ℂ ≃ₐ[ℂ] A := AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨hinj, hsurj⟩
  exact Algebra.Smooth.of_equiv e

def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    ringKrullDim A ≤ 1 →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    1 < ringKrullDim A →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

theorem main : H1 → H2 → type_of% @OMA.S_wp_nakai_conjecture.main := by
  intro h1 h2 A _ _ _ _ hgen
  by_cases hnt : Nontrivial A
  · by_cases hsurj : Function.Surjective (algebraMap ℂ A)
    · exact smooth_of_surjective_algebraMap hnt hsurj
    · have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
      have hfp : Algebra.FinitePresentation ℂ A :=
        (Algebra.FinitePresentation.of_finiteType (R := ℂ) (A := A)).mp inferInstance
      have hgen_ge2 : ∀ (n : ℕ), 2 ≤ n → ∀ (D : Module.End ℂ A),
          HasOrderAtMost n D → D ∈ generatedByDerivations A :=
        (nakai_iff_order_ge_two A).mp hgen
      have hgen' : ∀ (n : ℕ) (D : Module.End ℂ A),
          HasOrderAtMost n D → D ∈ generatedByDerivations A :=
        (nakai_iff_order_ge_two A).mpr hgen_ge2
      by_cases hdim : ringKrullDim A ≤ 1
      · exact h1 A hnt hsurj hnoeth hfp hdim hasOrderAtMost_one_iff hgen'
      · have hdim' : 1 < ringKrullDim A := lt_of_not_ge hdim
        exact h2 A hnt hsurj hnoeth hfp hdim' hasOrderAtMost_one_iff hgen'
  · exact smooth_of_not_nontrivial hnt

end OMA.R_wp_nakai_conjecture_R1
