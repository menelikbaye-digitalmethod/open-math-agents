import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1

open scoped Classical
-- Wiles, the 3–5 trick on the twisted full-level-five modular curve.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)

-- Isomorphic residual representations have congruent good Frobenius traces,
-- hence congruent coefficients away from their conductors and five.
def H2 : Prop := ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic],
  (∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)) → ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H3 := by
  intro hcurve hf E _
  obtain ⟨E', hE', h3, he⟩ := hcurve E
  exact ⟨E', hE', h3, hf E E' he⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
