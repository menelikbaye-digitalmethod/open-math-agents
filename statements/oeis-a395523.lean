import Mathlib.Data.Int.Fib.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate

/-!
# The period in iteration time of the Fibonacci function

In OEIS A395523, a(n) is the least positive time shift which preserves
the functions F^[m] modulo n simultaneously at every integer input, for
all sufficiently large m. Song's two conjectures concern this same period.
The Pisano period is the least positive index at which the pair of consecutive
Fibonacci numbers returns to its initial value modulo n.

Source: https://oeis.org/A395523
-/

namespace OMA.S_oeis_a395523

def eventualPeriod (n t : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℤ,
    (Int.fib^[m+t]) x ≡ (Int.fib^[m]) x [ZMOD (n : ℤ)]

def leastPeriod (n t : ℕ) : Prop :=
  0 < t ∧ eventualPeriod n t ∧ ∀ u : ℕ, 0 < u → eventualPeriod n u → t ≤ u

noncomputable def pisano (n : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n}

def conjectureOne : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 → ∃ t : ℕ, leastPeriod n t ∧ leastPeriod (pisano n) t

def conjectureTwo : Prop :=
  ∀ d e : ℕ, d ∣ 24 → 1 ≤ e → leastPeriod (d * 5^e) (4 * 5^(e-1))

theorem main : conjectureOne ∧ conjectureTwo := by
  sorry

end OMA.S_oeis_a395523
