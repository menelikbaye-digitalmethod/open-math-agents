import Mathlib

/-!
# A392534: a(n) is the least number k such that j * n! + 1 is prime for all j from k to k + n - 1.

Source: https://oeis.org/A392534
Credit: @sobrien032

"Dickson's conjecture implies that a(n) exists for all n."

Definition (Robert Israel, 2026; OEIS offset 1,4): the sequence starts at `n = 1`.
The second offset component records the position of the first term greater than 1.
The starting index `k` is positive, as in the Maple and PARI searches. The Mathematica
search also tests `k = 0`, where `0 * n! + 1 = 1` fails primality for every `n ≥ 1`.
The inclusive range `k ≤ j ≤ k + n - 1` is written `j = k + i` with `i : Fin n`.
`a n k` means that `k` is the least such start, so existence of `a(n)` is `∃ k, a n k`.

Dickson's conjecture concerns arbitrary finite families of integer linear forms
`Aᵢ x + Bᵢ` with positive slopes. For every prime `p`, admissibility requires an
integer `x` at which none of the forms is divisible by `p`, equivalently their
product is not divisible by `p`. It then asserts infinitely many positive integer
inputs with all values positive primes. An integer value is a positive prime
exactly when its `Int.toNat` is prime.
-/

namespace OMA.S_oeis_a392534

/-- Dickson's conjecture for finite families of integer linear forms. -/
def Dickson : Prop :=
  ∀ (m : ℕ) (A B : Fin m → ℤ), (∀ i, 0 < A i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ (p : ℤ) ∣ (A i * x + B i)) →
    Set.Infinite {k : ℕ | 0 < k ∧ ∀ i, (A i * (k : ℤ) + B i).toNat.Prime}

/-- A positive start of a run of `n` primes of the required form. -/
def ValidStart (n k : ℕ) : Prop :=
  0 < k ∧ ∀ i : Fin n, ((k + (i : ℕ)) * n.factorial + 1).Prime

/-- The graph of A392534. -/
def a (n k : ℕ) : Prop :=
  IsLeast {l : ℕ | ValidStart n l} k

/-- If Dickson's conjecture holds, A392534 has a value at every index `n ≥ 1`. -/
theorem main : Dickson → ∀ n : ℕ, 1 ≤ n → ∃ k, a n k := by
  sorry

end OMA.S_oeis_a392534
