import Mathlib

/-!
# A matrix exponential of labeled cycles

Source: https://mathoverflow.net/questions/363421

The exponential formula for permutations has a realization as a matrix exponential.
Use matrices indexed by families of labeled cycles, retaining one-cycles as separate
labels. Each cycle gives a square-zero creation matrix. The exponential of the sum
of those matrices sends the empty family to the sum of all families of disjoint
cycles. Reading its coefficients at the distinct full families of the permutations
gives the sum of all symmetric group basis elements.
-/

namespace OMA.S_mo_363421

open scoped BigOperators Classical

/-- A fixed point, or a candidate nontrivial cycle on the ambient label set. -/
abbrev MarkedCycle (n : ℕ) := Fin n ⊕ Equiv.Perm (Fin n)

def labels {n : ℕ} : MarkedCycle n → Finset (Fin n)
  | .inl i => {i}
  | .inr p => p.support

def IsMarkedCycle {n : ℕ} : MarkedCycle n → Prop
  | .inl _ => True
  | .inr p => p.IsCycle

/-- A possible family of cycles of a partial permutation. -/
def Compatible {n : ℕ} (u : Finset (MarkedCycle n)) : Prop :=
  (∀ c ∈ u, IsMarkedCycle c) ∧
    ∀ c ∈ u, ∀ d ∈ u, c ≠ d → Disjoint (labels c) (labels d)

/-- The marked cycle collection of a permutation includes all its fixed points. -/
noncomputable def markedCycles {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Finset (MarkedCycle n) :=
  p.cycleFactorsFinset.map Function.Embedding.inr ∪
    (Finset.univ \ p.support).map Function.Embedding.inl

abbrev CycleMatrix (n : ℕ) :=
  Matrix (Finset (MarkedCycle n)) (Finset (MarkedCycle n)) ℝ

/-- Left multiplication on column vectors adds the designated cycle to a family, if possible. -/
noncomputable def create {n : ℕ} (c : MarkedCycle n) : CycleMatrix n :=
  fun u v => if Compatible u ∧ c ∈ u ∧ u.erase c = v then 1 else 0

noncomputable def cycleExp (n : ℕ) : CycleMatrix n :=
  NormedSpace.exp (∑ c : MarkedCycle n, create c)

/-- The actual matrix exponential enumerates all disjoint cycle families, and its
coefficients along the distinct full cycle families enumerate the permutations. -/
theorem main : ∀ n : ℕ,
    IsNilpotent (∑ c : MarkedCycle n, create c) ∧
    (∀ u : Finset (MarkedCycle n), cycleExp n u ∅ = if Compatible u then 1 else 0) ∧
    Function.Injective (markedCycles (n := n)) ∧
    (∀ u : Finset (MarkedCycle n), Compatible u → u.biUnion labels = Finset.univ →
      ∃ p : Equiv.Perm (Fin n), markedCycles p = u) ∧
    (∀ p : Equiv.Perm (Fin n),
      (markedCycles p).biUnion labels = Finset.univ ∧ cycleExp n (markedCycles p) ∅ = 1) := by
  sorry

end OMA.S_mo_363421
