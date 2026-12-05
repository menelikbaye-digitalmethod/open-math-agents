import Mathlib

/-!
# Recognizing cycle permutation graphs

Source: https://mathoverflow.net/questions/156324
Credit: @leyanpan

Mohammad Al-Turkistany asks whether it is NP-complete to recognize the
connected cubic graphs whose vertices partition into two equal-order induced
cycles. The two copies of the cycle have at least three vertices each.
In a cubic graph such a partition forces the edges between the two copies
to form a perfect matching, so the predicate describes cycle permutation graphs.

The input is an explicit row-major binary adjacency matrix. Its square length
determines the order. The language accepts only correctly encoded graphs with
the required properties. NP-completeness uses polynomial-time many-one
reductions on binary inputs and a polynomial-time witness verifier.
-/

namespace OMA.S_mo_156324

/-- The two induced cycles are labeled independently using one vertex bijection. -/
def HasCyclePartition {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ e : Fin 2 × Fin m ≃ Fin n,
    ∀ b : Fin 2, ∀ i j : Fin m,
      G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j

/-- Include every entry of the adjacency matrix, including its diagonal. -/
noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => decide (G.Adj u v)

/-- The language of cycle permutation graphs. -/
def Recognition (input : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    encodeGraph G = input ∧ G.Connected ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ HasCyclePartition G

/-- Polynomial-time computation using only finite stack alphabets. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ s, Finite (machine.tm.Γ s)

/-- Prefix the input with a unary length so the following witness can be decoded. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ [false] ++ p.1 ++ p.2

/-- A language has polynomial-length witnesses and a polynomial-time verifier. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Every NP language has a polynomial-time many-one reduction to this language. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ P : List Bool → Prop, InNP P →
    ∃ reduce : List Bool → List Bool, PolyTime id id reduce ∧
      ∀ input, P input ↔ L (reduce input)

/-- The affirmative answer to the NP-completeness question. -/
theorem main : InNP Recognition ∧ NPHard Recognition := by
  sorry

end OMA.S_mo_156324
