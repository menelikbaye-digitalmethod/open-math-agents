import Mathlib

namespace OMA.S_oeis_a290642

/-- A shared bit and one local bit for each thread. -/
abbrev State (n : ℕ) := Bool × (Fin n → Bool)

/-- Each thread has an arbitrary transition relation on its shared and local bits. -/
abbrev Program (n : ℕ) := Fin n → (Bool × Bool) → (Bool × Bool) → Prop

/-- A single step runs one thread, leaving all other local bits fixed. -/
def Step {n : ℕ} (P : Program n) (s t : State n) : Prop :=
  ∃ i : Fin n, P i (s.1, s.2 i) (t.1, t.2 i) ∧
    ∀ j : Fin n, j ≠ i → s.2 j = t.2 j

/-- Reachability in exactly the indicated number of steps. -/
def PathLength {n : ℕ} (P : Program n) : ℕ → State n → State n → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, Step P s u ∧ PathLength P k u t

/-- All finite shortest-path lengths attainable by binary programs on `n` threads. -/
def AttainableLengths (n : ℕ) : Set ℕ :=
  {k | ∃ (P : Program n) (s t : State n),
    IsLeast {j | PathLength P j s t} k}

/-- The maximum finite directed distance is `3 * n` for each `n ≥ 5`.
Source: https://oeis.org/A290642 -/
theorem main :
    ∀ n : ℕ, 5 ≤ n → IsGreatest (AttainableLengths n) (3 * n) := by
  sorry

end OMA.S_oeis_a290642
