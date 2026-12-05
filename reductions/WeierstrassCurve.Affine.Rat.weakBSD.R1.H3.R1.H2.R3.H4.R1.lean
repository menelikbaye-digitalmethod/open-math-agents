import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1

-- Conrad–Diamond–Taylor, Lemma 7.2.3: exceptional modular curves give finitely many rational j-invariants and modular representatives.
def H1 : Prop := ∃ S : Finset ℚ, (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬((¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.j ∈ S) ∧ ∀ j ∈ S, ∃ A : WeierstrassCurve.Affine ℚ, ∃ _ : A.IsElliptic, A.j = j ∧ ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

-- At fixed j, quadratic twisting preserves modularity. The exceptional
-- j-invariants zero and 1728 are covered by the CM theta theorem.
def H2 : Prop := ∀ (A E : WeierstrassCurve.Affine ℚ) [A.IsElliptic] [E.IsElliptic],
  A.j = E.j → (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)) → ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H4 := by
  intro hs ht E _ h3 h5
  obtain ⟨S, hlist, hreps⟩ := hs
  obtain ⟨A, hA, he, hm⟩ := hreps E.j (hlist E h3 h5)
  exact ht A E he hm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1
