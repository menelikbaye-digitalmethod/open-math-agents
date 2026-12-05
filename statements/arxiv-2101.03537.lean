import Mathlib

namespace OMA.S_arxiv_2101_03537

abbrev Bigraph (a b : ℕ) := Fin a → Fin b → Bool

/-- The two ordered parts are kept distinct by the sum type. -/
def underlyingGraph {a b : ℕ} (H : Bigraph a b) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inr j => H i j = true
    | _, _ => False

def bicomplement {a b : ℕ} (H : Bigraph a b) : Bigraph a b :=
  fun i j => !(H i j)

/-- An induced copy that preserves the order in each part. -/
def Contains {a b m n : ℕ} (G : Bigraph m n) (H : Bigraph a b) : Prop :=
  ∃ (f : Fin a → Fin m) (g : Fin b → Fin n),
    StrictMono f ∧ StrictMono g ∧ ∀ i j, G (f i) (g j) = H i j

/-- Conjecture 1.7 in Scott, Seymour, and Spirkl, attributed there to
Korándi, Pach, and Tomon. This formulation uses their ordered-forest version.
Source: https://arxiv.org/html/2101.03537 -/
theorem main :
    ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (m n N : ℕ) (G : Bigraph m n),
          N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
          ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
            ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
            ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  sorry

end OMA.S_arxiv_2101_03537
