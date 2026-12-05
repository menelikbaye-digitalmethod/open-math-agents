import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H1
-- Credit: @jwiedeman
--
-- Weak Mordell–Weil at 2 over ℚ, split along the classical proof (Silverman, AEC VIII.1 and X.1):
-- H1  finiteness of the Selmer group K(S,2) of a number field (a TODO of
--     Mathlib.RingTheory.DedekindDomain.SelmerGroup: class group finite + units finitely generated).
-- H2  explicit 2-descent over a number field K when the 2-division cubic splits over K:
--     a homomorphism E(K) → K(S,2) × K(S,2), S finite, whose kernel lies in 2E(K)
--     (classically P ↦ (x(P) - e₁, x(P) - e₂)).
-- H3  Galois descent of weak Mordell–Weil: if L/ℚ is finite Galois and E(L)/2E(L) is finite
--     then E(ℚ)/2E(ℚ) is finite (the kernel embeds in maps Gal(L/ℚ) → E(L)[2]).
-- `main` takes L to be the splitting field of the 2-division cubic of E.

open scoped WeierstrassCurve.Affine
open IsDedekindDomain NumberField

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1

/-- Finiteness of the 2-Selmer group `K(S,2)` of a number field, `S` a finite set of primes. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    Finite (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2))

/-- Explicit 2-descent with full 2-torsion: if the 2-division cubic of `E` splits over the number
field `K`, there are a finite set `S` of primes and a homomorphism `E(K) → K(S,2) × K(S,2)`
whose kernel is contained in `2E(K)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.twoTorsionPolynomial.toPoly.Splits →
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
      ∃ f : E.Point →+ Additive (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) ×
          selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)),
        f.ker ≤ (nsmulAddMonoidHom (α := E.Point) 2).range

/-- Galois descent: weak Mordell–Weil at 2 over a finite Galois extension `L/ℚ` implies it
over `ℚ`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : Type) [Field L] [NumberField L]
    [DecidableEq L] [IsGalois ℚ L],
    Finite ((E.baseChange L).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (E.baseChange L).toAffine.Point) 2).range) →
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

/-- The 2-division cubic commutes with base change. -/
theorem twoTorsionPolynomial_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (W.map φ).twoTorsionPolynomial = W.twoTorsionPolynomial.map φ := by
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.map, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, map_ofNat, map_mul]

/-- `H1` and `H2` give weak Mordell–Weil at 2 over a number field over which the 2-division
cubic splits. -/
theorem finite_quot_of_split (h1 : H1) (h2 : H2) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hs : E.twoTorsionPolynomial.toPoly.Splits) :
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := by
  obtain ⟨S, hS, f, hf⟩ := h2 K E hs
  have := h1 K S hS
  have : Finite (E.Point ⧸ f.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  refine Finite.of_surjective (QuotientAddGroup.map f.ker
    (nsmulAddMonoidHom (α := E.Point) 2).range (AddMonoidHom.id _) (fun x hx => hf hx)) ?_
  rintro ⟨x⟩
  exact ⟨QuotientAddGroup.mk x, rfl⟩

/-- Splitting of the base-changed cubic. -/
theorem splits_baseChange (E : WeierstrassCurve ℚ) (L : Type) [Field L] [Algebra ℚ L]
    (hs : (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ L)).Splits) :
    (E.baseChange L).twoTorsionPolynomial.toPoly.Splits := by
  rw [WeierstrassCurve.baseChange, twoTorsionPolynomial_map, Cubic.map_toPoly]
  exact hs

/-- The glue for a number field `L`, Galois over `ℚ`, over which the cubic splits. -/
theorem core (h1 : H1) (h2 : H2) (h3 : H3) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hs : (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ L)).Splits) :
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := by
  classical
  have hell : (WeierstrassCurve.baseChange E L).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map E (algebraMap ℚ L)).IsElliptic
  exact h3 E L (finite_quot_of_split h1 h2 L (WeierstrassCurve.baseChange E L)
    (splits_baseChange E L hs))

/-- The same with an arbitrary `ℚ`-algebra structure on `L`, replaced by the canonical one. -/
theorem core' (h1 : H1) (h2 : H2) (h3 : H3) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [CharZero L] [A : Algebra ℚ L] [hfd : FiniteDimensional ℚ L]
    [hgal : IsGalois ℚ L]
    (hs : (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ L)).Splits) :
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := by
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  exact core h1 h2 h3 E L hs

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H1 := by
  intro h1 h2 h3 E hE
  have hcz : CharZero E.twoTorsionPolynomial.toPoly.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have hnorm : Normal ℚ E.twoTorsionPolynomial.toPoly.SplittingField :=
    Polynomial.SplittingField.instNormal _
  have hgal : IsGalois ℚ E.twoTorsionPolynomial.toPoly.SplittingField := IsGalois.mk
  exact @core' h1 h2 h3 E hE E.twoTorsionPolynomial.toPoly.SplittingField _ hcz _ _ hgal
    (Polynomial.SplittingField.splits E.twoTorsionPolynomial.toPoly)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
