import Mathlib

/-!
# A003258(n) = A078489(n) + n - 1 (OEIS A003258)

Source: https://oeis.org/A003258
Credit: @kristianstoyl

A003258 (offset 1; 2, 3, 5, 7, 8, 10, 12, 13, 15, ...): "The number m such that
c'(m) = A005206(A003231(n)), where c'(m) = A249115(m) is the m-th positive integer not in
A003231."

The conjecture (formula section of A003258):
"Conjecture: a(n) = A078489(n) + n - 1. - Ralf Stephan, Feb 24 2004"
(the entry A078489 carries the same conjecture, written `a(n) = A003258(n) - n + 1`).

Conventions.
* `A003231 n = ⌊n (5 + √5)/2⌋` is the name of that entry.
* `A249115 m = ⌊m (5 - √5)/2⌋`: A003231 and A249115 are the complementary Beatty sequences of
  `(5 + √5)/2` and `(5 - √5)/2` (stated in both entries), so this is the `m`-th positive integer
  not in A003231.
* `A005206 k = ⌊(k + 1)/φ⌋`, `φ = (1 + √5)/2`, is the closed form of Hofstadter's G-sequence
  (`G(0) = 0`, `G(k) = k - G(G(k-1))`) given in A005206.
* A078489, "a(n)=j such that binomial(n,j)<binomial(n-1,j-2)", is read as in its PARI program
  `j=0; while (binomial(n,j)>binomial(n-1,j-2),j++)` and its data: the least `j` with
  `binomial(n,j) ≤ binomial(n-1,j-2)` (the loop stops on equality; `a(2) = 2` because
  `binomial(2,2) = binomial(1,0)`). A binomial with negative lower index is 0, so `j = 0, 1`
  never qualify and the threshold set is written with `2 ≤ j`.
* "The number m such that ..." is formalised with its uniqueness: for the least threshold index
  `j = A078489(n)`, the numbers `m` with `A249115 m = A005206 (A003231 n)` are exactly
  `m = j + n - 1`. Here `n ≥ 1` (offset 1), so `j + n - 1` is not a truncated subtraction.

Checked in exact integer arithmetic (floors computed with integer square roots): the closed form
of A005206 against the recurrence for `k < 3000`; A003231 against its DATA (23 terms); A249115
against the complement of A003231 (100 terms); the unique `m` against the DATA of A003258
(24 terms); the least threshold index against the DATA of A078489 (27 terms).
-/

namespace OMA.S_oeis_a003258

/-- A003231: `⌊n (5 + √5)/2⌋`. -/
noncomputable def A003231 (n : ℕ) : ℕ :=
  ⌊(n:ℝ)*((5+Real.sqrt 5)/2)⌋₊

/-- A249115: `⌊m (5 - √5)/2⌋`, the `m`-th positive integer not in A003231. -/
noncomputable def A249115 (m : ℕ) : ℕ :=
  ⌊(m:ℝ)*((5-Real.sqrt 5)/2)⌋₊

/-- A005206 (Hofstadter's G-sequence): `⌊(k + 1)/φ⌋`. -/
noncomputable def A005206 (k : ℕ) : ℕ :=
  ⌊((k:ℝ)+1)/((1+Real.sqrt 5)/2)⌋₊

/-- The indices `j` at which the loop of A078489 may stop; A078489(n) is the least of them. -/
def threshold (n : ℕ) : Set ℕ :=
  {j | 2≤j ∧ Nat.choose n j ≤ Nat.choose (n-1) (j-2)}

/-- The conjecture: with `j = A078489(n)`, the number `m` such that
`A249115(m) = A005206(A003231(n))` is `j + n - 1`. -/
theorem main :
    ∀ n : ℕ, 0<n → ∃ j : ℕ, IsLeast (threshold n) j ∧
      ∀ m : ℕ, A249115 m = A005206 (A003231 n) ↔ m = j+n-1 := by
  sorry

end OMA.S_oeis_a003258
