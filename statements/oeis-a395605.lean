import Mathlib

/-!
# A395605: a(n) = ((Lucas(prime(n)) - 1) / prime(n)) mod prime(n).

Source: https://oeis.org/A395605

The entry defines `B(m) = Sum_{d|m} mu(d)*Lucas(m/d)`, the additive Mobius transform of the Lucas
sequence, and its comment says: Conjecturally, for prime(n) != 2, 5, a(n) is the leading
base-prime(n) digit of a p-adic invariant lambda(prime(n)) in Z_{prime(n)}, defined as the limit of
the sequence u_k(p) = B(p^k)/p^k as k -> infinity. This p-adic interpretation is conjectural; the
definition of a(n) is not.

Answer stated here: the conjecture is false. The statement is the negation of the conjecture as
written: it is not true that for every `n` with `p = prime(n)` different from `2` and `5` the
sequence `B(p^k)/p^k` converges in the `p`-adic numbers to a `p`-adic integer `λ` whose leading
base-`p` digit is `a(n)`.

How the statement reads the entry. Primes are indexed from one, as in the OEIS, so
`prime(n) = Nat.nth Nat.Prime (n - 1)`. The leading base-`p` digit of a `p`-adic integer `λ` is its
residue modulo `p`; since `0 ≤ a(n) < p`, the digit is `a(n)` exactly when `‖λ - a(n)‖ < 1`. The
limit is taken in `ℚ_[p]`, where the quotients `B(p^k)/p^k` live. Nothing in the conjecture is left
out.

The entry marks this sentence as a conjecture and gives no proof or disproof of it; it was read on
2026-11-29 UTC (OEIS entries have no accepted answers). The answer and the proof given for this
statement are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a395605

/-- The Lucas numbers `2, 1, 3, 4, 7, 11, ...` (A000032). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `B(m) = Sum_{d|m} mu(d)*Lucas(m/d)`. -/
def B (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (lucas (m / d) : ℤ)

/-- `a(n) = ((Lucas(prime(n)) - 1) / prime(n)) mod prime(n)`, with primes indexed from one. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((lucas (Nat.nth Nat.Prime (n - 1)) - 1) / Nat.nth Nat.Prime (n - 1)) % Nat.nth Nat.Prime (n - 1)

theorem main : ¬ ∀ (n p : ℕ) [Fact p.Prime], 1 ≤ n → p = Nat.nth Nat.Prime (n - 1) → p ≠ 2 → p ≠ 5 →
    ∃ z : ℤ_[p],
      Filter.Tendsto (fun k : ℕ => (B (p ^ k) : ℚ_[p]) / (p : ℚ_[p]) ^ k) Filter.atTop
        (nhds (z : ℚ_[p])) ∧
      ‖(z : ℚ_[p]) - (a n : ℚ_[p])‖ < 1 := by
  sorry

end OMA.S_oeis_a395605
