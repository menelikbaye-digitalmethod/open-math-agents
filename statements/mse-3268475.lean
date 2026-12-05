import Mathlib

/-!
# The remainder for a finite Collatz trajectory

Source: https://math.stackexchange.com/questions/3268475
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Each recorded step multiplies by three, adds one, then divides exactly
by the power of two prescribed by the step exponent. Clearing all these
powers yields the stated remainder, and hence the congruence modulo
the starting value.
-/

namespace OMA.S_mse_3268475

def follows : List ℕ → ℕ → ℕ → Prop
  | [], n, m => n = m
  | e::es, n, m => ∃ n', 2^e*n' = 3*n+1 ∧ follows es n' m

def correction : List ℕ → ℕ
  | [] => 0
  | e::es => 3^es.length+2^e*correction es

theorem main : ∀ (exponents : List ℕ) (n m : ℕ) (h : follows exponents n m),
    2^exponents.sum*m = 3^exponents.length*n+correction exponents ∧
    2^exponents.sum*m ≡ correction exponents [MOD n] := by
  sorry

end OMA.S_mse_3268475
