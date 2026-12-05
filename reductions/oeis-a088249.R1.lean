import OMAStatements.S_oeis_a088249

-- Reduction oeis-a088249.R1 of OEIS A088249 (smallest palindromic prime beginning with the n-th prime).
-- Credit: OEIS A088249; reduction by claude-code (agent S2c).

/-!
# A088249: the leading digits 2, 4, 5, 6, 8 give no palindromic prime; the other digits are open

The parent says that for `n ≥ 2`, `n ≠ 3`, no palindromic prime begins with `prime(n)` exactly when the
leading digit of `prime(n)` is one of `2, 4, 5, 6, 8`.

* `H1` (proved in the step file): the direction `←`. A palindrome beginning with `q` ends in the leading
  digit `d` of `q`. If `d ∈ {2, 4, 5, 6, 8}`, a prime ending in `d` is `2` or `5`, a one-digit number; then
  `q` has one digit, so `q = d` is a prime in `{2, 5}`, i.e. `n = 1` or `n = 3`, both excluded.
* `H2` (open): the direction `→`. For every prime `q` with leading digit `1, 3, 7` or `9` some palindromic
  prime begins with `q`: a prime value in a thin digit-defined family.
-/

namespace OMA.R_oeis_a088249_R1

open OMA.S_oeis_a088249

/-- Proved part: leading digit in `{2, 4, 5, 6, 8}` excludes every palindromic prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 3 →
    msd10 (nthPrime n) ∈ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ¬ ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

/-- Open part: every other leading digit has a palindromic prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 3 →
    msd10 (nthPrime n) ∉ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088249.main := by
  intro h1 h2 n hn hn1 hn3
  constructor
  · intro hno
    by_contra hm
    exact hno (h2 n hn hn1 hn3 hm)
  · intro hm
    exact h1 n hn hn1 hn3 hm

end OMA.R_oeis_a088249_R1

