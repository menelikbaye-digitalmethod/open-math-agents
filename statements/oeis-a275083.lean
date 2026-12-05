import Mathlib

/-!
# OEIS A275083: n ≡ 0, 1 (mod 4) not of the form x^3 + y^2 + z^2

Source: https://oeis.org/A275083
Credit: Sudharsan Rajendiran

A275083 lists the positive integers congruent to `0` or `1` modulo `4` that cannot be written as
`x^3 + y^2 + z^2` with `x, y, z` nonnegative integers. Zhi-Wei Sun conjectured:
(i) the sequence has exactly the 18 listed terms
`120, 312, 813, 2136, 2680, 3224, 4404, 5340, 6420, 10060, 11320, 11824, 14008, 15856, 26544,
28804, 34392, 47984`;
(ii) for each `r = 2, 3` there are infinitely many positive integers `n ≡ r (mod 4)` not of the
form `x^3 + y^2 + z^2`. We state both parts as a conjunction.

Conventions: `Rep n` says `n = x^3 + y^2 + z^2` for some natural numbers `x, y, z`.
-/

namespace OMA.S_oeis_a275083

/-- `n` is of the form `x^3 + y^2 + z^2` with nonnegative integers `x, y, z`. -/
def Rep (n : ℕ) : Prop := ∃ x y z : ℕ, n = x ^ 3 + y ^ 2 + z ^ 2

/-- The 18 conjectured terms of A275083. -/
def known : Finset ℕ :=
  {120, 312, 813, 2136, 2680, 3224, 4404, 5340, 6420, 10060, 11320, 11824, 14008, 15856, 26544,
    28804, 34392, 47984}

theorem main :
    (∀ n : ℕ, 0 < n → (n % 4 = 0 ∨ n % 4 = 1) → (¬ Rep n ↔ n ∈ known)) ∧
    (∀ r : ℕ, (r = 2 ∨ r = 3) → Set.Infinite {n : ℕ | 0 < n ∧ n % 4 = r ∧ ¬ Rep n}) := by
  sorry

end OMA.S_oeis_a275083
