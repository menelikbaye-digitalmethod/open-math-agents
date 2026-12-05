import Mathlib

/-!
# A277141: a(336*n + 1666) = A277142(56*n + 17) + 4

Source: https://oeis.org/A277141
Credit: @max-otc

Conjecture: if a is the lexicographically least sequence of nonnegative integers avoiding all a/b-powers
with a/b >= 4/3 (A277141), and c is the lexicographically least sequence avoiding 4/3-powers (A277142),
then a(336*n + 1666) = c(56*n + 17) + 4 for all n >= 0.
Conventions: offset 0. An x-power is a factor of length L with period p and L/p = x.
Avoiding all exponents >= 4/3 means no factor with period p and length p + r where 3r >= p, r >= 1.
Avoiding 4/3-powers means no factor with period 3r and length 4r, r >= 1.
Lex-least is expressed by characterisation: avoids the property and no avoiding sequence is lex smaller.
The claim is quantified over all such sequences (they are unique when they exist).
-/

namespace OMA.S_oeis_a277141

/-- f avoids all repetitions of exponent at least 4/3. -/
def AvoidsGe (f : ℕ → ℕ) : Prop :=
  ¬ ∃ i p r : ℕ, 0 < p ∧ 0 < r ∧ p ≤ 3 * r ∧ ∀ j < r, f (i + j) = f (i + j + p)

/-- f avoids 4/3-powers (length 4r, period 3r). -/
def Avoids43 (f : ℕ → ℕ) : Prop :=
  ¬ ∃ i r : ℕ, 0 < r ∧ ∀ j < r, f (i + j) = f (i + j + 3 * r)

/-- f satisfies P and is lexicographically least among sequences satisfying P. -/
def LexLeast (P : (ℕ → ℕ) → Prop) (f : ℕ → ℕ) : Prop :=
  P f ∧ ∀ h, P h → ¬ ∃ n, (∀ m < n, h m = f m) ∧ h n < f n

theorem main : ∀ f g : ℕ → ℕ, LexLeast AvoidsGe f → LexLeast Avoids43 g →
    ∀ n : ℕ, f (336 * n + 1666) = g (56 * n + 17) + 4 := by
  sorry

end OMA.S_oeis_a277141
