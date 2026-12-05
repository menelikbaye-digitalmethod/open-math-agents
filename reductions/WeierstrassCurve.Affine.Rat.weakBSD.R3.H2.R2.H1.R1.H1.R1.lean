import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField Classical
-- exact-bsd:Lemma 2.6 gives the splitting conditions and a twist of complementary order.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
          (p.adicCompletionIntegers ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) ∧
      ∃ d : ℤ, d < 0 ∧ (∃ r : K, r^2 = (d : K)) ∧ ∃ V : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V ∧ meromorphicOrderAt V 1 = 1

-- Artin formalism for the quadratic base change and its nontrivial character.
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (K : Type) [Field K] [NumberField K] [Algebra ℚ K] (d : ℤ),
  Module.finrank ℚ K = 2 → d < 0 → (∃ r : K, r ^ 2 = (d : K)) →
  ∀ L V : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
  HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V →
  HasseWeil.HasMeromorphicContinuation (E.baseChange K) (L * V)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H1 := by
  intro ht hbc E _ L hL ho
  obtain ⟨K, hF, hn, ha, hdec, hdim, hsign, hsplit, d, hd, hr, V, hv, h1⟩ := ht E L hL ho
  refine ⟨K, hF, hn, ha, hdec, hdim, hsign, hsplit, L*V,
    hbc E K d hdim hd hr L V hL hv, ?_⟩
  rw [meromorphicOrderAt_mul (hL.1 1) (hv.1 1), ho, h1, zero_add]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1
