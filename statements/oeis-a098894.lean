import Mathlib

/-!
# A098894: Palindromic prefix lengths of a substitution fixed point

Source: https://oeis.org/A098894
-- Credit: @julianibarz

Statement:
Conjecture: partial sums of A152113.
Thus, for every n ≥ 1, A098894(n) is the sum of A152113(j) for 1 ≤ j ≤ n.

Conventions:
- Both OEIS sequences have offset 1. The unused index 0 is excluded from main.
- The source specifies 0 → 1 and 1 → 110, starting with 1. This corrects the
  truncated 1 → 1 rule in the catalogue title supplied with the task.
- true represents 1 and false represents 0. Prefixes have positive length;
  A098894 enumerates all palindromic prefix lengths in increasing order.
- Truncating every substitution iterate to k letters preserves the first k
  letters. After k iterations from 1 these letters have stabilized.
- A152113 has initial values 1, 1, 3, 3, and satisfies
  a(n) = 2*a(n-2) + a(n-4) for n ≥ 5, as in its OEIS entry.
- Nat.nth is indexed from 0, so a098894 n uses n - 1 for n ≥ 1.
-/

namespace OMA.S_oeis_a098894

/-- The morphism on binary words, with true representing 1. -/
def substitute (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [true, true, false] else [true]

/-- Substitution iterates, retaining only the requested number of letters. -/
def prefixApprox (k : ℕ) : ℕ → List Bool
  | 0 => [true].take k
  | m + 1 => (substitute (prefixApprox k m)).take k

/-- The first k letters of the fixed point obtained by starting with 1.
The first k letters have stabilized after k substitutions. -/
def fixedPointPrefix (k : ℕ) : List Bool := prefixApprox k k

/-- Positive lengths whose fixed point prefix is a palindrome. -/
def palindromicLength (k : ℕ) : Prop :=
  0 < k ∧ (fixedPointPrefix k).reverse = fixedPointPrefix k

instance (k : ℕ) : Decidable (palindromicLength k) :=
  inferInstanceAs (Decidable (0 < k ∧
    (fixedPointPrefix k).reverse = fixedPointPrefix k))

/-- The positive palindromic prefix lengths in increasing order, indexed from 1. -/
noncomputable def a098894 (n : ℕ) : ℕ := Nat.nth palindromicLength (n - 1)

/-- A152113, with offset 1: initial values 1, 1, 3, 3 and the OEIS recurrence.
The value at 0 is an unused extension. -/
def a152113 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 3
  | n + 5 => 2 * a152113 (n + 3) + a152113 (n + 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    a098894 n = ∑ j ∈ Finset.Icc 1 n, a152113 j := by
  sorry

end OMA.S_oeis_a098894
