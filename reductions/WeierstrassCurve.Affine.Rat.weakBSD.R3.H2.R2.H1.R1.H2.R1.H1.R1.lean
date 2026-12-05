import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
-- Kolyvagin's finite-index theorem after Gross–Zagier nonvanishing.
-- exact-bsd:Theorem 2.3 over the rationals; Heegner Euler system over a split quadratic field.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
      meromorphicOrderAt U 1 = 1 → ∃ P : (E.baseChange K).Point, Finite ((E.baseChange K).Point ⧸ Submodule.span ℤ ({P} : Set (E.baseChange K).Point))

-- A finite quotient by a cyclic submodule leaves at most one free generator.
def H2 : Prop := ∀ (A : Type) [AddCommGroup A] (P : A),
  Finite (A ⧸ Submodule.span ℤ ({P} : Set A)) → Module.rank ℤ A ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro hindex hr E _ K _ _ _ _ hK hI hS U hU h1
  obtain ⟨P, hf⟩ := hindex E K hK hI hS U hU h1
  exact hr _ P hf

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1
