import Mathlib

/-!
# MathOverflow 480878

Source: https://mathoverflow.net/questions/480878

For two simple cubic graphs on the same number of vertices, equality of their
zero-field Ising partition functions is equivalent to equality of the
numbers of two-spin assignments with each possible cut size. The question
asks whether this forces equality of their matching numbers modulo four.
-/

namespace OMA.S_mo_480878

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact G.edgeFinset

def incidentCount {n : ℕ} (F : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (F.filter fun e => v ∈ e).card

def crosses {n : ℕ} (σ : Fin n → Bool) : Sym2 (Fin n) → Prop :=
  Sym2.lift ⟨fun u v => σ u ≠ σ v, fun _ _ => propext ne_comm⟩

noncomputable def cutCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Fin n → Bool =>
    ((edges G).filter (crosses σ)).card = k).card

noncomputable def matchingCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact ((edges G).powerset.filter fun F => F.card = k ∧
    ∀ v, incidentCount F v ≤ 1).card

theorem main : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    (∀ v, incidentCount (edges G) v = 3) →
    (∀ v, incidentCount (edges H) v = 3) →
    (∀ k, cutCount G k = cutCount H k) →
    ∀ k, matchingCount G k % 4 = matchingCount H k % 4 := by
  sorry

end OMA.S_mo_480878
