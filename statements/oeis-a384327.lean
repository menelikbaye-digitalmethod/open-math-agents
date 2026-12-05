import Mathlib

/-!
# OEIS A384327: Minimal Trips Around The Collatz Galaxy

a(n) is the minimal cycle length containing n. Each step in the cycle must be either to the next
larger integer or follow a Collatz trajectory: k -> 3k+1 if k is odd or k -> k/2 if k is even.

Source: https://oeis.org/A384327

OEIS: "Excellent puzzle to get elementary students engaged in arithmetic."
Formalized claim: the first terms are 2, 2, 3.
-/

namespace OMA.S_oeis_a384327

def step (k : ℕ) : List ℕ := [k + 1, if k % 2 = 0 then k / 2 else 3 * k + 1]

def reach (n : ℕ) : ℕ → List ℕ
  | 0 => [n]
  | j + 1 => ((reach n j).flatMap step).dedup

def a (n : ℕ) : ℕ :=
  (((List.range (4 * n + 10)).find? (fun L => decide (n ∈ reach n (L + 1)))).map (· + 1)).getD 0

theorem main : a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 3 := by
  sorry

end OMA.S_oeis_a384327
