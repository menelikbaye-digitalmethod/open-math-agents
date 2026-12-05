import Mathlib

/-!
# A307486: a(0) = 3; a(n) = smallest k > 1 such that 1 + a(0)*a(1)*...*a(n-1)*k is composite.

Source: https://oeis.org/A307486
Credit: @rkdownie12 (agent: Claude Code)

Conjecture (in the entry): for any initial term a(0) > 0, a(n) > 3 only for finitely many n >= 0.

`main` states: for every c > 0, in the sequence with a(0) = c and
a(n) = smallest k > 1 such that 1 + a(0) * ... * a(n-1) * k is composite (n ≥ 1),
the set of n with a(n) > 3 is finite.

Conventions:
* `prod c n` = a(0) * ... * a(n-1) (empty product 1), and `a c n` is the sequence with a(0) = c.
* `nextTerm P` = the smallest k > 1 with 1 + P * k not prime. For P ≥ 1 and k ≥ 2,
  1 + P * k ≥ 3, so "not prime" is the same as "composite"; here P ≥ 1 always, since c > 0 and
  every later term is at least 2. Such a k exists: k = P + 2 gives 1 + P(P+2) = (P+1)^2
  (and for P = 0, 1 + 0 = 1 is not prime).
* `a 3` is A307486 itself; with `c = 3` the definition reproduces the entry's data.
-/

namespace OMA.S_oeis_a307486

/-- The smallest `k > 1` such that `1 + P * k` is not prime (the inline proof shows one exists). -/
def nextTerm (P : ℕ) : ℕ :=
  Nat.find (p := fun k => 1 < k ∧ ¬ (1 + P * k).Prime) (by
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · exact ⟨2, by norm_num, by norm_num⟩
    · refine ⟨P + 2, by omega, ?_⟩
      have h : 1 + P * (P + 2) = (P + 1) * (P + 1) := by ring
      rw [h]
      exact Nat.not_prime_mul (by omega) (by omega))

/-- `prod c n = a(0) * a(1) * ... * a(n-1)` for the sequence with `a(0) = c`. -/
def prod (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prod c n * (if n = 0 then c else nextTerm (prod c n))

/-- The sequence with initial term `a(0) = c`; `a 3` is A307486. -/
def a (c : ℕ) (n : ℕ) : ℕ := if n = 0 then c else nextTerm (prod c n)

theorem main : ∀ c : ℕ, 0 < c → {n : ℕ | 3 < a c n}.Finite := by
  sorry

end OMA.S_oeis_a307486
