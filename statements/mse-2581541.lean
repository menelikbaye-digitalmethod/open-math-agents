import Mathlib

/-!
# On super-logarithmic Collatz numbers

Source: https://math.stackexchange.com/questions/2581541/on-super-logarithmic-collatz-numbers
Credit: @marcusbuffett

The asker writes collatz(n) for the number of steps the Collatz map (n -> n / 2 for even n,
n -> 3n + 1 for odd n) takes to reach 1 from n, notes that collatz(n) >= log_2 n, and asks how
much larger it can be. Of the three questions in the post, this file states the second one,
which the asker calls the weakest bound, which is probably true, and which their comment under
the question restates as the one they want answered (construct a sequence a_n with
collatz(a_n) = log_2 a_n + omega(1)):

  Is there a sequence a_n such that collatz(a_n) = log_2 a_n + omega(1)?

The first question (collatz(a_n) = omega(log a_n)) and the third (some n with
collatz(n) >= 50 log_2 n) are not stated here.

Conventions used in this translation:
* `collatzStep` is the map above, as in FormalConjectures' Collatz conjecture file;
* the delay collatz(n) is only defined when the orbit of n reaches 1, so the sequence is required
  to consist of positive integers whose orbits reach 1, and `delay n` is then the least k with
  `collatzStep^[k] n = 1` (the value 0 used for other n never matters);
* f = g + omega(1) is read as f - g tending to +infinity (the difference is never negative here,
  since collatz(n) >= log_2 n, as the asker notes); the sequence is indexed by the naturals.
-/

open Filter

namespace OMA.S_mse_2581541

/-- One step of the Collatz map. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

open Classical in
/-- The delay of `n`: the least number of Collatz steps taking `n` to `1`
(and `0` when the orbit of `n` never reaches `1`). -/
noncomputable def delay (n : ℕ) : ℕ :=
  if h : ∃ k, collatzStep^[k] n = 1 then Nat.find h else 0

/-- There is a sequence of positive integers, all reaching `1`, whose delays exceed
`log_2` of the terms by an amount tending to infinity. -/
theorem main :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n ∧ ∃ k, collatzStep^[k] (a n) = 1) ∧
      Tendsto (fun n => (delay (a n) : ℝ) - Real.logb 2 (a n)) atTop atTop := by
  sorry

end OMA.S_mse_2581541
