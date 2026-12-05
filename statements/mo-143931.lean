import Mathlib
/-! # Weak randomness relative to finite-state machines
https://mathoverflow.net/questions/143931 -/
namespace OMA.S_mo_143931
abbrev Machine := Σ k : ℕ, Fin k × (Fin k → Bool → Fin k × Bool)
def state (m : Machine) (x : ℕ → Bool) : ℕ → Fin m.1
  | 0 => m.2.1
  | n+1 => (m.2.2 (state m x n) (x n)).1
def guess (m : Machine) (x : ℕ → Bool) (n : ℕ) := (m.2.2 (state m x n) (x n)).2
theorem main : ∃ x : ℕ → Bool, ∀ m : Machine, Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, if guess m x n = x (n+1) then (1:ℝ) else 0) / N) Filter.atTop (nhds (1/2)) := by sorry
end OMA.S_mo_143931
