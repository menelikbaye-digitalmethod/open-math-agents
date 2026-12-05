import Mathlib
/-! # Complexity of the graph of a function
https://mathoverflow.net/questions/489362

Consider indicators of Souslin schemes of closed rational intervals (reversed
endpoints allow the empty interval). Codes are oracles. We express analytic
completeness in tree normal form: an existential path test with arithmetic
matrix, and a uniform oracle-local reduction from ill-foundedness.
-/
namespace OMA.S_mo_489362
abbrev Code := List ℕ → ℚ × ℚ
def seg (a : ℕ → ℕ) (n : ℕ) := List.ofFn (fun i : Fin n => a i)
def member (c : Code) (x : ℝ) : Prop := ∃ a : ℕ → ℕ, ∀ n, ((c (seg a n)).1 : ℝ) ≤ x ∧ x ≤ ((c (seg a n)).2 : ℝ)
noncomputable def indicator (c : Code) (x : ℝ) : ℝ := by
  classical
  exact if member c x then 1 else 0

theorem main : (∀ (c : Code) (q : ℚ), (∃ x, indicator c x > (q : ℝ)) ↔ q < 0 ∨ (q < 1 ∧ ∃ a : ℕ → ℕ, ∀ i j, (c (seg a i)).1 ≤ (c (seg a j)).2)) ∧
  (∃ transform : Bool → ℚ × ℚ, ∀ T : List ℕ → Bool, (∃ a : ℕ → ℕ, ∀ n, T (seg a n) = true) ↔ ∃ x, indicator (fun s => transform (T s)) x > 0) := by sorry
end OMA.S_mo_489362
