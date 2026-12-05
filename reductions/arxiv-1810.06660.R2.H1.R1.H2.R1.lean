import OMAReductions.R_arxiv_1810_06660_R2_H1_R1
import Mathlib

/-!
Reduction of the step `R2.H1.R1.H2`: the case of Cayley graphs of a group whose connection set
consists of elements of even order (`H1`), and the remaining graphs (`H2`).
-/

namespace OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1

/-- Dense regular graphs without a binary Cayley presentation that are Cayley graphs of some
group with every element of the connection set of even order. -/
def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → 16 ≤ n → n ≤ 2*k → Even n →
    (∀ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
    ¬ ∀ u v, G.Adj u v ↔ f u + f v ∈ S) →
    ∀ (Γ : Type) [Group Γ] (f : Fin n ≃ Γ) (S : Finset Γ),
    (∀ s ∈ S, Even (orderOf s)) → (∀ u v, G.Adj u v ↔ (f u)⁻¹ * f v ∈ S) →
    G.lineGraph.Colorable k

/-- The remaining dense regular graphs: no such Cayley presentation. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → 16 ≤ n → n ≤ 2*k → Even n →
    (∀ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
    ¬ ∀ u v, G.Adj u v ↔ f u + f v ∈ S) →
    (∀ (Γ : Type) [Group Γ] (f : Fin n ≃ Γ) (S : Finset Γ),
    (∀ s ∈ S, Even (orderOf s)) → ¬ ∀ u v, G.Adj u v ↔ (f u)⁻¹ * f v ∈ S) →
    G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2_H1_R1.H2 := by
  intro h1 h2 n k G inst hreg hn hden he hnb
  by_cases h : ∃ (Γ : Type) (_ : Group Γ) (f : Fin n ≃ Γ) (S : Finset Γ),
      (∀ s ∈ S, Even (orderOf s)) ∧ ∀ u v, G.Adj u v ↔ (f u)⁻¹ * f v ∈ S
  · obtain ⟨Γ, _, f, S, hev, hs⟩ := h
    exact h1 n k G hreg hn hden he hnb Γ f S hev hs
  · apply h2 n k G hreg hn hden he hnb
    intro Γ _ f S hev hs
    exact h ⟨Γ, inferInstance, f, S, hev, hs⟩

end OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1
