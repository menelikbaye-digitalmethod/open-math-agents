import Mathlib

/-!
# The first three finite twin-prime rows

Source: https://math.stackexchange.com/questions/2903100
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the counts up to 10 and 100 in the displayed table.
A pair is included when both primes are at most the cutoff. To obtain
the least factor gap of a positive number we consider the smaller
factor in each factor pair, which is at most the square root.
-/

namespace OMA.S_mse_2903100

def gap (n : ℕ) : ℕ :=
  ((List.range (Nat.sqrt n + 1)).filterMap fun a =>
    if 0 < a ∧ a ∣ n then some (n/a-a) else none).foldl min n

def twins (b : ℕ) : List ℕ :=
  (List.range (b+1)).filter fun p => decide (p+2 ≤ b ∧ p.Prime ∧ (p+2).Prime)

def selected (b : ℕ) : List ℕ :=
  (twins b).filter fun p => decide (gap (p-1) < gap (p+1) ∨ gap (p+3) < gap (p+1))

theorem main :
    (twins 10).length = 2 ∧ (selected 10).length = 1 ∧
    (twins 100).length = 8 ∧ selected 100 = [5,17] := by
  sorry

end OMA.S_mse_2903100