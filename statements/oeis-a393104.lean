import Mathlib

namespace OMA.S_oeis_a393104

abbrev Triple := ℕ × ℕ × ℕ

/-- A cuboid is placed by an axis permutation and the coordinates of
its lower corner. Its side lengths are listed in increasing order. -/
structure Cuboid where
  shape : Triple
  rotation : Equiv.Perm (Fin 3)
  lower : Triple

def lengths (s : Triple) : Fin 3 → ℕ := ![s.1, s.2.1, s.2.2]

def cells (c : Cuboid) : Finset Triple :=
  let d := lengths c.shape ∘ c.rotation
  (Finset.Ico c.lower.1 (c.lower.1 + d 0)) ×ˢ
    ((Finset.Ico c.lower.2.1 (c.lower.2.1 + d 1)) ×ˢ
      (Finset.Ico c.lower.2.2 (c.lower.2.2 + d 2)))

def volume (s : Triple) : ℕ := s.1 * s.2.1 * s.2.2

def surface (s : Triple) : ℕ := 2 * (s.1 * s.2.1 + s.2.1 * s.2.2 + s.2.2 * s.1)

def validShape (n : ℕ) (s : Triple) : Prop :=
  0 < s.1 ∧ s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.2.2 ≤ n

def cubeCells (n : ℕ) : Finset Triple :=
  Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)

def attainable (n a : ℕ) : Prop :=
  ∃ tiles : Fin 5 → Cuboid,
    (∀ i, validShape n (tiles i).shape) ∧ Function.Injective (fun i => (tiles i).shape) ∧
      (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun i => cells (tiles i)) ∧
      Finset.univ.biUnion (fun i => cells (tiles i)) = cubeCells n ∧
      a = ∑ i, surface (tiles i).shape

noncomputable def a (n : ℕ) : ℕ := sInf {v | attainable n v}

def spiral (k : ℕ) : ℕ := 4 * k ^ 2 + 4 - 7 * k

/-- OEIS A393104 starts at n = 3. The conjecture gives its least total
surface area in terms of the Ulam spiral sequence A054567. -/
theorem main : ∀ n : ℕ, 3 ≤ n → a n = 2 * (spiral (n + 1) + 1) := by
  sorry

end OMA.S_oeis_a393104
