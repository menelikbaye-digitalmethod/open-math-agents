import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical
-- exact-bsd:Theorem 2.3 and Mordell–Weil, specialized to a nonzero central value.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
  Finite E.Point ∧ Finite E.tateShafarevich

-- The Kummer exact sequence bounds finite-level Selmer classes by the product
-- of the orders of the point group and Sha, independently of the exponent.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite E.Point → Finite E.tateShafarevich →
  ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.map (W' := E) j (c σ) =
                  Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.map (W' := E) j (c σ) =
                  Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → c = d) →
      S.card ≤ Nat.card E.Point * Nat.card E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.H1 := by
  intro hfin hkum E _ L hL h0
  obtain ⟨hp, hs⟩ := hfin E L hL h0
  exact ⟨_, hkum E hp hs⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
