import Mathlib

/-!
# Subgroups of torsion-free hyperbolic groups versus subgroups of hyperbolic groups

Source: https://mathoverflow.net/questions/345550

Express the inclusion in question by asking for a torsion-free hyperbolic
ambient group given an embedding into a word-hyperbolic group.
-/

namespace OMA.S_mo_345550

def cayleyGraph {G : Type} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- The four-point characterization of hyperbolicity for a word metric. -/
def WordHyperbolic (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ δ : ℕ, ∀ a b c d : G,
      let dist := (cayleyGraph S).dist
      dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + δ

def TorsionFree (G : Type) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g → g = 1

theorem main :
    ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → TorsionFree G →
      (∃ (H : Type) (_ : Group H), WordHyperbolic H ∧
        ∃ f : G →* H, Function.Injective f) →
      ∃ (K : Type) (_ : Group K), WordHyperbolic K ∧ TorsionFree K ∧
        ∃ f : G →* K, Function.Injective f := by
  sorry

end OMA.S_mo_345550
