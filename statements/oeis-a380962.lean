import Mathlib

/-!
# A380962: Mathar's conjectured recurrence for edge-magic labelings of a square

Source: https://oeis.org/A380962
Credit: @sirrenderstudios

A380962 (offset 12): number of ways to place eight distinct positive integers on a square, four on
the corners and four on the sides, such that the sum of the three values on each side is n.
Solutions differing only by a rotation or reflection are not counted separately.
Data 3, 9, 23, 48, 84, 132, 226, 304, 456, 629, 849, 1079, 1501, 1794, ...

Conjecture (R. J. Mathar, Mar 04 2025): a(n) = -2*a(n-1) - 3*a(n-2) - 2*a(n-3) + 3*a(n-5) + 6*a(n-6)
+ 8*a(n-7) + 9*a(n-8) + 7*a(n-9) + 3*a(n-10) - 4*a(n-11) - 10*a(n-12) - 15*a(n-13) - 16*a(n-14)
- 14*a(n-15) - 8*a(n-16) + 8*a(n-18) + 14*a(n-19) + 16*a(n-20) + 15*a(n-21) + 10*a(n-22) + 4*a(n-23)
- 3*a(n-24) - 7*a(n-25) - 9*a(n-26) - 8*a(n-27) - 6*a(n-28) - 3*a(n-29) + 2*a(n-31) + 3*a(n-32)
+ 2*a(n-33) + a(n-34).
(The entry also records that this was later claimed proved by Hoang Xuan Thanh, May 30 2026, via an
explicit quasi-polynomial; no proof is formalized.)

Formalization.
* A placement is a function `f : Fin 8 → ℕ`: positions 0, 1, 2, 3 are the corners in cyclic order
  and position 4 + i is the side between corner i and corner i + 1 (mod 4). It is admissible for n
  when all values are positive, pairwise distinct, and each side sums to n:
  `f i + f (i + 4) + f (i + 1 mod 4) = n` for i = 0, 1, 2, 3.
* The symmetry group of the square (order 8) acts on placements. Since the eight values are
  distinct, only the identity fixes a placement, so every class of placements up to rotation and
  reflection has exactly 8 elements. The number of classes is therefore the number of admissible
  placements divided by 8, which is the definition `a` used here. (Checked by direct enumeration:
  this reproduces the listed data a(12), ..., a(60), and a(n) = 0 for n < 12.)
* All values are at most n, so the set of admissible placements is finite.
* The recurrence relates terms of the sequence, so it is stated for n ≥ 46, where every index
  n - 34, ..., n is at least the offset 12. It is stated over ℤ.
-/

namespace OMA.S_oeis_a380962

/-- `f` places eight distinct positive integers on the square (corners `0..3` in cyclic order,
side `4 + i` between corners `i` and `i + 1 mod 4`) so that every side sums to `n`. -/
def IsPlacement (n : ℕ) (f : Fin 8 → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧
    f 0 + f 4 + f 1 = n ∧ f 1 + f 5 + f 2 = n ∧ f 2 + f 6 + f 3 = n ∧ f 3 + f 7 + f 0 = n

/-- a(n): admissible placements counted up to the 8 symmetries of the square, which act freely. -/
noncomputable def a (n : ℕ) : ℤ := (({f : Fin 8 → ℕ | IsPlacement n f}.ncard / 8 : ℕ) : ℤ)

/-- Mathar's conjectured order-34 linear recurrence for A380962. -/
theorem main : ∀ n : ℕ, 46 ≤ n →
    a n = -2 * a (n - 1) - 3 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 5) + 6 * a (n - 6)
      + 8 * a (n - 7) + 9 * a (n - 8) + 7 * a (n - 9) + 3 * a (n - 10) - 4 * a (n - 11)
      - 10 * a (n - 12) - 15 * a (n - 13) - 16 * a (n - 14) - 14 * a (n - 15) - 8 * a (n - 16)
      + 8 * a (n - 18) + 14 * a (n - 19) + 16 * a (n - 20) + 15 * a (n - 21) + 10 * a (n - 22)
      + 4 * a (n - 23) - 3 * a (n - 24) - 7 * a (n - 25) - 9 * a (n - 26) - 8 * a (n - 27)
      - 6 * a (n - 28) - 3 * a (n - 29) + 2 * a (n - 31) + 3 * a (n - 32) + 2 * a (n - 33)
      + a (n - 34) := by
  sorry

end OMA.S_oeis_a380962
