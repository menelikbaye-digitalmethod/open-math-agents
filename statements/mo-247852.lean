import Mathlib
/-! # Minimizing the cost of clustering a hypergraph
https://mathoverflow.net/questions/247852 -/
namespace OMA.S_mo_247852
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev State (n m : ℕ) := Finset (Block n) × Finset (Fin m)
def start (n m : ℕ) : State n m := (Finset.univ.image (fun v => {v}), Finset.univ)
def done {n m} (s : State n m) : Prop := s.1.card = 1 ∧ s.2 = ∅
def mass {n m} (s : State n m) := s.1.card + s.2.card
def merged {n} (C : Finset (Block n)) := C.biUnion id
def next {n m} (g : Fin m → Block n) (s : State n m) (C : Finset (Block n)) : State n m :=
  (insert (merged C) (s.1 \ C), s.2.filter (fun e => ¬((g e).Nonempty ∧ g e ⊆ merged C)))
def cost {n m} (g : Fin m → Block n) (s : State n m) (C : Finset (Block n)) := (s.2.filter (fun e => ¬ Disjoint (g e) (merged C))).card
inductive Red {n m} (g : Fin m → Block n) (k : ℕ) : State n m → Prop where
  | stop {s} : done s → Red g k s
  | step {s C} : C.Nonempty → C ⊆ s.1 → cost g s C ≤ k → Red g k (next g s C) → Red g k s
instance {n m} (s : State n m) : Decidable (done s) := by unfold done; infer_instance
def dp {n m} (g : Fin m → Block n) (k : ℕ) : ℕ → State n m → Bool
  | 0, s => decide (done s)
  | t+1, s => decide (done s) || decide (∃ C ∈ s.1.powerset, C.Nonempty ∧ cost g s C ≤ k ∧ dp g k t (next g s C) = true)
theorem main : ∀ {n m} (hn : 0 < n) (g : Fin m → Block n) (k : ℕ), dp g k (mass (start n m)) (start n m) = true ↔ Red g k (start n m) := by sorry
end OMA.S_mo_247852
