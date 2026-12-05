import Mathlib

namespace OMA.S_arxiv_2107_05744

abbrev GroupPoints (p : ℕ) := ZMod p × ZMod p

def IsSidon {p : ℕ} (S : Finset (GroupPoints p)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def missingDifferences {p : ℕ} (S : Finset (GroupPoints p)) : Set (GroupPoints p) :=
  {t | t = 0 ∨ ¬ ∃ x ∈ S, ∃ y ∈ S, t = x - y}

/-- Conjecture 5.3 of https://arxiv.org/abs/2107.05744. -/
theorem main :
    ∀ p : ℕ, p.Prime →
      ∀ S : Finset (GroupPoints p), S.card = p → IsSidon S →
        ∃ H : AddSubgroup (GroupPoints p),
          (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p := by
  sorry

end OMA.S_arxiv_2107_05744
