import Mathlib

/-!
# A330165: Odd terms in A003171: negated odd discriminants of orders of imaginary quadratic fields with 1 class per genus.

Source: https://oeis.org/A330165
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry lists 36 terms, `3, 7, 11, 15, 19, 27, ..., 1995, 3003, 3315` (keyword fini), and says
(Jianing Song, Dec 04 2019): It is conjectured that this is the full list. Otherwise, there could be
at most one more term d such that -d is a fundamental discriminant.

We state the conjecture: a positive integer `d` with `-d` an odd discriminant has one class per genus
exactly when `d` is one of the 36 listed terms.

Conventions.
* An odd discriminant is a discriminant `D ≡ 1 (mod 4)`. With `D = -d` and `d > 0` this means
  `d ≡ 3 (mod 4)`, which is the hypothesis `d % 4 = 3`.
* The form class group of discriminant `-d` (isomorphic to the class group of the order of that
  discriminant) is given by the primitive reduced forms `a x^2 + b x y + c y^2` with
  `b^2 - 4 a c = -d`: `0 < a`, `-a < b ≤ a ≤ c`, `0 ≤ b` when `a = c`, and `gcd(a, b, c) = 1`.
  Each class contains exactly one such form (Gauss; see Cox, Primes of the form x^2 + n y^2, Thm 2.8).
* One class per genus means that every genus consists of a single class, equivalently the class group
  has exponent at most 2, equivalently every class is ambiguous (Cox, Thm 3.15 and Thm 6.1). A reduced
  form lies in a class of order at most 2 exactly when `b = 0`, `b = a` or `a = c` (Cox, Lemma 3.10).
  This is the definition `OneClassPerGenus` below. (For odd discriminant `b` is odd, so `b = 0` never
  occurs; it is kept so that the definition is the general one.)
* Only the conjecture (the list is complete) is stated. The second sentence of the comment, that at
  most one further term could exist, is a known theorem and not part of the open claim.

The definition reproduces exactly the 36 listed terms among all `d < 400000` with `d ≡ 3 (mod 4)`
(checked numerically).
-/

namespace OMA.S_oeis_a330165

/-- `(a, b, c)` is a primitive reduced positive definite binary quadratic form. -/
def IsReducedPrimitive (a b c : ℤ) : Prop :=
  0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b) ∧ Int.gcd a (Int.gcd b c) = 1

/-- Discriminant `-d` has one class per genus: every primitive reduced form of discriminant `-d`
is ambiguous, that is, its class has order at most 2. -/
def OneClassPerGenus (d : ℕ) : Prop :=
  ∀ a b c : ℤ, IsReducedPrimitive a b c → b ^ 2 - 4 * a * c = -(d : ℤ) →
    b = 0 ∨ b = a ∨ a = c

/-- The 36 listed terms are all the odd negated discriminants with one class per genus. -/
theorem main : ∀ d : ℕ, d % 4 = 3 →
    (OneClassPerGenus d ↔
      d ∈ ({3, 7, 11, 15, 19, 27, 35, 43, 51, 67, 75, 91, 99, 115, 123, 147, 163, 187, 195, 235,
        267, 315, 403, 427, 435, 483, 555, 595, 627, 715, 795, 1155, 1435, 1995, 3003,
        3315} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a330165
