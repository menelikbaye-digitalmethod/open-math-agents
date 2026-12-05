import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.GroupWithZero.Action.Basic

namespace OMA.S_arxiv_2211_00438

/-- Representatives of the cosets of the Frobenius image, with identity representative 1. -/
def Transversal {G Q : Type*} [Group G] [Group Q] (π : G →* Q) :=
  {r : Q → G // (∀ q, π (r q) = q) ∧ r 1 = 1}

/-- Breuil, Herzig, Hu, Morra and Schraen, Lemma 3.2.1.
The étale decomposition is expressed as uniqueness of the Frobenius coordinates for each
transversal. The group G acts through the operators denoted δ_n in the paper. -/
theorem main : ∀ {G Q D : Type} [Group G] [Group Q] [Fintype Q]
    [AddCommGroup D] [DistribMulAction G D]
    (π : G →* Q) (φG : G →* G) (φ : D →+ D),
    (∀ g, π g = 1 → ∃ h, φG h = g) →
    (∀ g x, φ (g • x) = φG g • φ x) →
    Nonempty (Transversal π) →
    (∀ (r : Transversal π) (x : D), ∃! c : Q → D, (∑ q, r.val q • φ (c q)) = x) →
    ∃! ψ : D →+ D,
      Function.LeftInverse ψ φ ∧
      (∀ g x, π g ≠ 1 → ψ (g • φ x) = 0) ∧
      (∀ (r : Transversal π) (x : D),
        (∑ q, r.val q • φ (ψ ((r.val q)⁻¹ • x))) = x) ∧
      (∀ (aG : G ≃* G) (a : D ≃+ D),
        (∀ g, π (aG g) = 1 ↔ π g = 1) →
        (∀ g x, a (g • x) = aG g • a x) →
        (∀ x, a (φ x) = φ (a x)) →
        ∀ x, ψ (a x) = a (ψ x)) := by sorry

end OMA.S_arxiv_2211_00438
