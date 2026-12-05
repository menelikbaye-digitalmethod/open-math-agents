import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1
import Mathlib

-- Reduction ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H2.R1 of step ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
# Degree-transfer form of the reconstruction step

`H1` is the open core: the step whose degree-gap hypothesis is imposed on the
degrees of `H` instead of those of `G`. `H2` is the proved Kelly bridge
`deg_hyp`, which transfers degrees across a hypomorphism. The glue uses `H2`
to rewrite the step's degree-gap premise from `G` to `H`, then applies `H1`.
Neither hypothesis restates the other.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R1

open SimpleGraph ReconstructionConjecture Finset Classical

/-- Open core: the step with the degree gap imposed on the degrees of `H`. -/
def H1 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W],
  3 ≤ Fintype.card V → ∀ (G : SimpleGraph V) (H : SimpleGraph W),
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Gᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, H.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Hᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  (∀ w : W, ∃ a b : W, a ≠ w ∧ b ≠ w ∧ H.degree a + 1 = H.degree b) →
  G.Connected → Gᶜ.Connected → Hypomorphic G H → Nonempty (G ≃g H)

/-- Upstream-proved bridge: Kelly's lemma, degrees across a hypomorphism. -/
def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
  ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
    (∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) → ∀ v, H.degree (σ v) = G.degree v

/-- H2 is proved outright from the parent module's `deg_hyp`. -/
lemma bridge : H2 := by
  intro V W _ _ hV G H σ hc v
  exact OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1.deg_hyp hV G H σ hc v

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1.H2 := by
  intro hOpen hKelly
  intro V W _ _ hn G H iG icG iH icH deck hc hcc hyp
  obtain ⟨σ, σc⟩ := hyp
  have deckH : ∀ w : W, ∃ a b : W, a ≠ w ∧ b ≠ w ∧ H.degree a + 1 = H.degree b := by
    intro w
    let v : V := σ.symm w
    obtain ⟨a, b, ha, hb, hgap⟩ := deck v
    refine ⟨σ a, σ b, ?_, ?_, ?_⟩
    · intro heq
      apply ha
      simpa [v] using congrArg σ.symm heq
    · intro heq
      apply hb
      simpa [v] using congrArg σ.symm heq
    · rw [hKelly hn G H σ σc a, hKelly hn G H σ σc b]
      exact hgap
  exact hOpen hn G H iG icG iH icH deckH hc hcc ⟨σ, σc⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R1
