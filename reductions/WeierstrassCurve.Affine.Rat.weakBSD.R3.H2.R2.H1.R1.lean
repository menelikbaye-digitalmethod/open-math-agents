import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2
import Mathlib

/-! The auxiliary quadratic-twist proof of the rational rank-zero theorem.
Separate the choice of an imaginary quadratic field with a simple central
zero from the Gross–Zagier and Kolyvagin index statement over that field.
An anti-invariant point of finite index cannot supply a nontorsion point
fixed by conjugation. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField

private lemma torsion_of_fixed_of_antiSpan {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (hi : Function.Injective i) (c : B →+ B)
    (hfix : ∀ P, c (i P) = i P) {Q : B} (hQ : c Q = -Q)
    (hspan : ∀ T : B, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q) (P : A) :
    IsOfFinAddOrder P := by
  obtain ⟨m, hm, k, hk⟩ := hspan (i P)
  have hneg : m • i P = -(m • i P) := calc
    m • i P = c (m • i P) := by rw [map_nsmul, hfix]
    _ = -(m • i P) := by rw [hk, map_zsmul, hQ, smul_neg]
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m + m, by omega, ?_⟩
  apply hi
  rw [map_zero, map_nsmul, add_nsmul]
  nth_rw 1 [hneg]
  exact neg_add_cancel _

/-- Nonvanishing of a first derivative of an auxiliary quadratic twist.
At every bad prime the extended ideal splits into distinct primes. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
          (p.adicCompletionIntegers ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) ∧
      ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U ∧
        meromorphicOrderAt U 1 = 1

/-- Rank-one Heegner index theorem with the action of complex conjugation.
The rational central order is zero, so the non-torsion direction is the
minus eigenspace. Multiplying the Heegner point removes the torsion error
in its transformation law without changing the finite-index property. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    ∃ (c : K ≃ₐ[ℚ] K) (Q : (E.baseChange K).Point),
      Affine.Point.map (W' := E) c.toAlgHom Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
      ∀ T : (E.baseChange K).Point, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H1 := by
  intro twist index E _ L _ hL hzero P
  obtain ⟨K, hF, hNF, hA, hDec, h2, hImag, hSplit, U, hU, hone⟩ := twist E L hL hzero
  obtain ⟨c, Q, hanti, _, hindex⟩ := index E K h2 hImag hSplit L U hL hzero hU hone
  let _ : Algebra ℚ ℚ := Algebra.id ℚ
  let i : E.Point →+ (E.baseChange K).Point := Affine.Point.baseChange (W' := E) ℚ K
  have hi : Function.Injective i := Affine.Point.map_injective (Algebra.ofId ℚ K)
  let σ := Affine.Point.map (W' := E) c.toAlgHom
  have hfix (T : E.Point) : σ (i T) = i T :=
    Affine.Point.map_baseChange (W' := E) c.toAlgHom T
  exact torsion_of_fixed_of_antiSpan i hi σ hfix hanti hindex P

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
