import Mathlib

/-!
# A002149: Largest prime p==3 (mod 8) such that Q(sqrt(-p)) has class number 2n+1.

Source: https://oeis.org/A002149
Credit: @AdamOl135

The sequence (offset 0) lists a(n) for n = 0..20:
163, 907, 2683, 5923, 10627, 15667, 20563, 34483, 37123, 38707, 61483, 90787,
93307, 103387, 166147, 133387, 222643, 210907, 158923, 253507, 296587.
The entry comments: "Most of these values are only conjectured to be correct." Arno, Robinson and
Wheeler prove a(0)..a(11); the later terms rest on Broadhurst's computation of class numbers of prime
discriminants |D| < 10^9. The statement below asserts that every listed term is correct, i.e. that a(n)
is the greatest prime p with p % 8 = 3 whose imaginary quadratic field Q(sqrt(-p)) has class number 2n+1.

Modelling choices:
* Q(sqrt(-p)) is represented by any number field K with [K : Q] = 2 containing a square root of -p. Since
  -p is not a rational square, every such K is isomorphic to Q(sqrt(-p)), and the class number is an
  isomorphism invariant, so quantifying over all such K is faithful.
* The class number is Mathlib's `NumberField.classNumber K` (cardinality of the ideal class group of the
  ring of integers of K).
-/

namespace OMA.S_oeis_a002149

/-- `p` is a natural number such that the imaginary quadratic field `Q(sqrt(-p))` has class number `h`:
every quadratic number field containing a square root of `-p` has class number `h`. -/
def HasClassNumber (p h : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → (∃ x : K, x ^ 2 = -(p : K)) → NumberField.classNumber K = h

/-- `a` is the largest prime `p ≡ 3 (mod 8)` such that `Q(sqrt(-p))` has class number `2n+1`. -/
def IsA002149 (n a : ℕ) : Prop :=
  IsGreatest {p : ℕ | p.Prime ∧ p % 8 = 3 ∧ HasClassNumber p (2 * n + 1)} a

theorem main : ∀ n a : ℕ,
    (n, a) ∈ ([(0, 163), (1, 907), (2, 2683), (3, 5923), (4, 10627), (5, 15667), (6, 20563),
      (7, 34483), (8, 37123), (9, 38707), (10, 61483), (11, 90787), (12, 93307), (13, 103387),
      (14, 166147), (15, 133387), (16, 222643), (17, 210907), (18, 158923), (19, 253507),
      (20, 296587)] : List (ℕ × ℕ)) →
    IsA002149 n a := by
  sorry

end OMA.S_oeis_a002149
