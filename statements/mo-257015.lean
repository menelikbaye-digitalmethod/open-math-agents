import Mathlib

/-!
# A decidable open problem: the missing Moore graph

Source: https://mathoverflow.net/questions/257015/decidable-open-problems
Credit: Noam Elkies suggested this example in the discussion.

The question asks for a known terminating program whose output would settle
a significant open problem. A degree-57 diameter-two Moore graph is precisely
a strongly regular graph with parameters (3250, 57, 0, 1). This statement
certifies a particular executable search for that example. It leaves its
actual output at those parameters undetermined.
-/

namespace OMA.S_mo_257015

abbrev Mask (n : ℕ) := Fin n → Fin n → Bool

/-- Symmetrize the table and remove its diagonal. Every simple graph has a table. -/
abbrev graph {n : ℕ} (m : Mask n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => m i j = true)

/-- The degree and common-neighbor tests used by the algorithm. -/
def Good {n : ℕ} (d : ℕ) (m : Mask n) : Prop :=
  (∀ i, (graph m).degree i = d) ∧
  (∀ i j, (graph m).Adj i j → Fintype.card ((graph m).commonNeighbors i j) = 0) ∧
  (∀ i j, i ≠ j → ¬ (graph m).Adj i j → Fintype.card ((graph m).commonNeighbors i j) = 1)

instance {n d : ℕ} (m : Mask n) : Decidable (Good d m) := by
  unfold Good
  infer_instance

/-- Exhaustive finite search over Boolean adjacency tables. -/
def search (n d : ℕ) : Bool := decide (∃ m : Mask n, Good d m)

theorem main :
    search 3250 57 = true ↔
      ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj), G.IsSRGWith 3250 57 0 1 := by
  sorry

end OMA.S_mo_257015
