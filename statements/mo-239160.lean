import Mathlib

/-!
# Finding a closest main-class representative of a Latin square

Source: Rebecca J. Stones, https://mathoverflow.net/questions/239160 (CC BY-SA 3.0).
Given Latin squares L and M of order 9, generate a main-class representative of M
agreeing in as many cells as possible with L. We give an exact Boolean solver
reduction, with an output decoder. Run the six coordinate permutations and test
thresholds 81 down to 0; decode a satisfying assignment at the first feasible
threshold. No enumeration of the triples of permutations is required.

Represent a square by its (row,column,symbol) triples. The decision variables for
one coordinate permutation are 243 bits (three permutation matrices) and a flag for
each of M's 81 triples. The displayed clauses forbid any flagged triple from
mapping to a nonentry of L. Cardinality constraints and exactly-one constraints
are ordinary pseudo-Boolean constraints. An interrupted search that finds a
feasible assignment already produces a representative meeting its threshold.
-/
namespace OMA.S_mo_239160

abbrev Ax := Fin 3
abbrev V := Fin 9
abbrev T := Ax → V
abbrev Sq := Finset T
abbrev Bits := Ax → V → V → Bool

def Latin (S : Sq) : Prop := ∀ (i : Ax) (t : T), ∃! a : V, Function.update t i a ∈ S

def MainClass (M U : Sq) : Prop := ∃ (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V),
  U = M.image (fun t i => p i (t (s i)))

def PermBits (b : Bits) : Prop :=
  (∀ i x, ∃! y, b i x y = true) ∧ (∀ i y, ∃! x, b i x y = true)

def decode (M : Sq) (s : Equiv.Perm Ax) (b : Bits) : Sq :=
  Finset.univ.filter fun u => ∃ t ∈ M, ∀ i, b i (t (s i)) (u i) = true

def Feasible (L M : Sq) (k : ℕ) (s : Equiv.Perm Ax) (b : Bits) (marked : Sq) : Prop :=
  PermBits b ∧ marked ⊆ M ∧ k ≤ marked.card ∧
    ∀ t ∈ marked, ∀ u : T, u ∉ L → ∃ i, b i (t (s i)) (u i) = false

/-- Exact decision and output recovery: U is attainable with at least k matching
cells iff the Boolean problem has a feasible assignment decoding to U. -/
theorem main : ∀ (L M : Sq), Latin L → Latin M → ∀ (U : Sq) (k : ℕ),
    (MainClass M U ∧ k ≤ (U ∩ L).card) ↔
    ∃ (s : Equiv.Perm Ax) (b : Bits) (marked : Sq), Feasible L M k s b marked ∧ decode M s b = U := by
  sorry

end OMA.S_mo_239160
