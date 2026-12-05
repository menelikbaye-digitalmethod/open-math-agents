import Mathlib

/-!
# OEIS A349325: Infinitely many trajectories with each prescribed crossing count

Source: https://oeis.org/A349325

The source uses the half-accelerated Collatz map. The initial term
counts as one crossing. After that, each crossing has endpoints
strictly on opposite sides of the initial height. The trajectory
stays at 1 once it reaches 1.
-/

namespace OMA.S_oeis_a349325

def step (x : ℕ) : ℕ :=
  if x = 1 then 1 else if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def Crosses (n j : ℕ) : Prop :=
  let x := (step^[j]) n
  let y := (step^[j + 1]) n
  (x < n ∧ n < y) ∨ (y < n ∧ n < x)

theorem main :
    ∀ k : ℕ, 0 < k →
      {n : ℕ | 0 < n ∧ {j : ℕ | Crosses n j}.encard + 1 = (k : ENat)}.Infinite := by
  sorry

end OMA.S_oeis_a349325
