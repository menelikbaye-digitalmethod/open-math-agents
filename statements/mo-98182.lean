import Mathlib

/-!
# Computing directed graph simulation with subset labels

Source: https://mathoverflow.net/questions/98182

The label test is inclusion rather than equality. Starting with all pairs
of vertices, delete the pairs failing inclusion or lacking a matching
outgoing edge in the current relation. After at most m*n rounds for graphs
with m and n vertices, the remaining relation is the greatest simulation.
Label inclusion is supplied as a precomputed Boolean test.
-/

namespace OMA.S_mo_98182

def IsSimulation {m n : ℕ} (left : Fin m → Fin m → Bool)
    (right : Fin n → Fin n → Bool) (compatible : Fin m → Fin n → Bool)
    (pairs : Finset (Fin m × Fin n)) : Prop :=
  ∀ a b, (a, b) ∈ pairs → compatible a b = true ∧
    ∀ c, left a c = true → ∃ d, right b d = true ∧ (c, d) ∈ pairs

def prune {m n : ℕ} (left : Fin m → Fin m → Bool)
    (right : Fin n → Fin n → Bool) (compatible : Fin m → Fin n → Bool)
    (pairs : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  pairs.filter fun (a, b) => compatible a b = true ∧
    ∀ c, left a c = true → ∃ d, right b d = true ∧ (c, d) ∈ pairs

def rounds {m n : ℕ} (left : Fin m → Fin m → Bool) (right : Fin n → Fin n → Bool)
    (compatible : Fin m → Fin n → Bool) : ℕ → Finset (Fin m × Fin n)
  | 0 => Finset.univ
  | i + 1 => prune left right compatible (rounds left right compatible i)

theorem main : ∀ {m n : ℕ} (left : Fin m → Fin m → Bool)
    (right : Fin n → Fin n → Bool) (compatible : Fin m → Fin n → Bool),
    let R := rounds left right compatible (m * n)
    IsSimulation left right compatible R ∧
    ∀ S, IsSimulation left right compatible S → S ⊆ R := by
  sorry

end OMA.S_mo_98182
