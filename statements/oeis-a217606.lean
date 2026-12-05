import Mathlib

/-!
# OEIS A217606: every prime of the form 12k + 1 occurs in this prime-averaging sequence

Source: https://oeis.org/A217606 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the least unused prime greater than 3 such that (a(n) + a(n-1))/2 is prime, with
a(0) = 13 (offset 0, data 13, 61, 73, 181, 37, 97, 109, 193, ...).

Conjecture (from the entry): every prime of the form 12k+1 is a member.

Formalization notes:
* `terms n` is the list [a(0), ..., a(n)]; `a n` is its last entry.
* Both primes are odd, so a(n) + a(n-1) is even and the natural-number division is exact.
* The least admissible prime is written with `sInf`; the conjecture only concerns which primes
  occur.
-/

namespace OMA.S_oeis_a217606

/-- `terms n = [a(0), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [13]
  | n + 1 =>
    let t := terms n
    t ++ [sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ t ∧ ((p + t.getLastD 0) / 2).Prime}]

/-- A217606(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

/-- Every prime p ≡ 1 (mod 12) is a term. -/
theorem main : ∀ p : ℕ, p.Prime → p % 12 = 1 → ∃ n : ℕ, a n = p := by
  sorry

end OMA.S_oeis_a217606
