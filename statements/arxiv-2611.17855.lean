import Mathlib

namespace OMA.S_arxiv_2611_17855

open scoped BigOperators

def antipodalPairCount (s : ℕ) : ℕ :=
  (s ^ 2 + s + 2) / 2

/-- The balanced weighing matrix model of a regular antipodal plane
of order s, with the coordinates indexed by antipodal pairs. -/
def HasAntipodalPlane (s : ℕ) : Prop :=
  let v := Fin (antipodalPairCount s)
  ∃ W : Matrix v v ℤ,
    (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    (∀ i j, (∑ k, W i k * W j k) = if i = j then (s : ℤ) + 1 else 0) ∧
    (∀ i j, (∑ k, (W i k) ^ 2 * (W j k) ^ 2) = if i = j then (s : ℤ) + 1 else 2)

/-- Any distinct permutations in the family agree in exactly one position. -/
def IsIndexOneArray {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ A, ∀ τ ∈ A, σ ≠ τ →
    ((Finset.univ : Finset (Fin n)).filter (fun i => σ i = τ i)).card = 1

/-- Payne's regular antipodal plane conjecture, using the equivalent balanced
weighing matrix of Theorem 2.2, and the related bound in Conjecture 2.15. -/
theorem main :
    (∀ s : ℕ, 2 ≤ s → (HasAntipodalPlane s ↔ s = 2 ∨ s = 3)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
      IsIndexOneArray A → 4 * A.card ≤ n ^ 2 + 8) := by
  sorry

end OMA.S_arxiv_2611_17855
