import Mathlib

/-!
# OEIS A257716 and A257717: union is the odd primes

Source: https://oeis.org/A257716

Credit: @max-otc

Claim: the union of A257716 and A257717 is A065091 (the odd primes).
Conventions: offset 1. A257716 starts 3, 7 and uses primes of even index (pi(p) even). A257717 starts 5, 11 and uses primes of odd index (pi(p) odd). Each later term is the smallest unused prime of the right index parity such that the sum of the last three terms is prime. The union is read as the union of the sets of terms.
-/

namespace OMA.S_oeis_a257716

/-- Build the list of terms (latest first) with prime-index parity `r`, starting values `a`, `b`.
After `n` steps the list has length `n + 2`. -/
noncomputable def build (r a b : ℕ) : ℕ → List ℕ
  | 0 => [b, a]
  | n + 1 =>
    match build r a b n with
    | x :: y :: t =>
      sInf {p : ℕ | p.Prime ∧ Nat.primeCounting p % 2 = r ∧
        p ∉ (x :: y :: t) ∧ (p + x + y).Prime} :: x :: y :: t
    | l => l

/-- The `n`-th term (offset 1) of the sequence with parity `r` and start values `a`, `b`. -/
noncomputable def term (r a b n : ℕ) : ℕ := ((build r a b n).reverse).getD (n - 1) 0

/-- A257716: even-indexed primes, starting 3, 7. -/
noncomputable def A (n : ℕ) : ℕ := term 0 3 7 n

/-- A257717: odd-indexed primes, starting 5, 11. -/
noncomputable def B (n : ℕ) : ℕ := term 1 5 11 n

theorem main :
    {p : ℕ | ∃ n, 1 ≤ n ∧ A n = p} ∪ {p : ℕ | ∃ n, 1 ≤ n ∧ B n = p}
      = {p : ℕ | p.Prime ∧ p ≠ 2} := by
  sorry

end OMA.S_oeis_a257716
