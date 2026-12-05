import Mathlib

/-!
# Residually finite ascending HNN extensions of finitely generated torsion groups

Source: https://mathoverflow.net/questions/428347
Credit: @petepp2

For a group `G` with an injective endomorphism `φ`, the ascending HNN extension is
`G_φ = ⟨G, t ∣ t⁻¹ g t = φ(g)⟩`. Does there exist a finitely generated torsion group `G` with an
injective but non-surjective endomorphism `φ` such that `G_φ` is residually finite? (Sapir and Wise
showed that an ascending HNN extension of a finitely generated residually finite torsion group need
not be residually finite.)

We state the positive answer. `G_φ` is Mathlib's `HNNExtension G ⊤ φ(G) ψ`, where
`ψ : ⊤ ≃* φ(G)` is induced by `φ`; residual finiteness means every non-identity element survives
in some finite quotient.
-/

namespace OMA.S_mo_428347

/-- `H` is residually finite. -/
def ResiduallyFinite (H : Type) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 → ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ h ∉ N

/-- MathOverflow 428347: some finitely generated torsion group has a residually finite ascending
HNN extension along an injective, non-surjective endomorphism. -/
theorem main : ∃ (G : Type) (_ : Group G) (φ : G →* G) (hφ : Function.Injective φ),
    Group.FG G ∧ IsMulTorsion G ∧ ¬ Function.Surjective φ ∧
    ResiduallyFinite
      (HNNExtension G ⊤ φ.range (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) := by
  sorry

end OMA.S_mo_428347
