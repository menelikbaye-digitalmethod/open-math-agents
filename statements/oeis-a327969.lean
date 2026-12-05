import Mathlib

/-!
# OEIS A327969: Shortest path to zero using the arithmetic derivative and A276086

Source: https://oeis.org/A327969
Credit: Sudharsan Rajendiran

A327969(n) is the length of a shortest path from n to zero when using the transitions
x -> A003415(x) (arithmetic derivative) and x -> A276086(x) (primorial base exp-function), or -1
if no zero can ever be reached from n.

Antti Karttunen (Feb 20 2022) first conjectured that zero is always reachable, but then writes:
I now conjecture that there are natural numbers from which it is not possible to reach zero with
any combination of steps (for example 128 or 5^5 = 3125). We state this current conjecture: there
is a positive integer n from which 0 is not reachable by any finite sequence of the two moves
(i.e. A327969(n) = -1 for some n). The examples 128 and 3125 are given only as candidates and are
not part of the statement.

Conventions: A003415 is defined by n' = Sum over primes p | n of (n/p) * v_p(n) (so 0' = 1' = 0);
A276086(n) = Product p_(i+1)^(d_i) where n = Sum d_i * (p_1 ... p_i) in primorial base, computed
digit by digit (n mod p_k, then n div p_k) with fuel n + 1, which is enough since each step at
least halves n. Reachability is the reflexive-transitive closure of the move relation.
-/

namespace OMA.S_oeis_a327969

/-- A003415: the arithmetic derivative. -/
def ad (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- Primorial base digits of n from the k-th prime on, mapped to prime exponents (fuel-bounded). -/
noncomputable def expAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, k, n => Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) *
      expAux fuel (k + 1) (n / Nat.nth Nat.Prime k)

/-- A276086: the primorial base exp-function. -/
noncomputable def expf (n : ℕ) : ℕ := expAux (n + 1) 0 n

/-- One move: x -> A003415(x) or x -> A276086(x). -/
def Move (x y : ℕ) : Prop := y = ad x ∨ y = expf x

theorem main : ∃ n : ℕ, 1 ≤ n ∧ ¬ Relation.ReflTransGen Move n 0 := by
  sorry

end OMA.S_oeis_a327969
