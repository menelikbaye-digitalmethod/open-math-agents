import Mathlib

/-! Source: https://mathoverflow.net/questions/424303 -/

namespace OMA.S_mo_424303

abbrev Assignment (n : ℕ) := Fin n → Bool

abbrev Clause (n : ℕ) := List (Fin n × Bool)

/-- Evaluate a clause as a disjunction of literals. -/
def satisfiesClause {n : ℕ} (a : Assignment n) (c : Clause n) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

/-- Compile the complement of a projected truth table by blocking each feasible output. -/
def impossibleOutputs {n m : ℕ} (f : Assignment n → Assignment m → Bool) :
    List (Clause m) :=
  (List.ofFn fun (i : Fin (2 ^ m)) => (finFunctionFinEquiv (m := 2) (n := m)).symm i)
    |>.map (fun b j => b j != 0)
    |>.filter (fun b => decide (∃ a : Assignment n, f a b = true))
    |>.map (fun b => List.ofFn fun j => (j, !b j))

/-- A CNF selecting precisely the outputs whose fibers are unsatisfiable. -/
theorem main : ∀ (n m : ℕ) (f : Assignment n → Assignment m → Bool) (b : Assignment m),
    (∀ c ∈ impossibleOutputs f, satisfiesClause b c) ↔ ¬ ∃ a, f a b = true := by sorry

end OMA.S_mo_424303
