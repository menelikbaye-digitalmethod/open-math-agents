import Mathlib

/-!
# OEIS A221022: Barker's conjectures for equals-one maps of n X 4 arrays (horizontal, vertical and antidiagonal neighbors)

Source: https://oeis.org/A221022 (R. H. Hardin, Dec 28 2012), OEIS Foundation, CC BY-SA 4.0.
Conjectures from Colin Barker, Aug 03 2018, as listed in the entry's formula section.
Credit: @kaceymon

Entry A221022, offset 1: Equals one maps: number of n X 4 binary arrays indicating the locations of
corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..3 n X 4 array.
Data: 8, 168, 3474, 62944, 1038208, 16735744, 268269568, 4294303744, ...

Formalization notes:
* An array is a function from the cells `Fin n × Fin 4` to the four values `Fin 4`.
* Two cells are neighbors when they differ by one of the offsets (0, ±1), (±1, 0), (1, -1) and (-1, 1) (row, column),
  staying inside the array. The antidiagonal offsets are (1, -1) and (-1, 1): the brute-force check a(2) = 168 fixes this orientation (the other diagonal gives the same count by symmetry).
* The equals-one map of an array marks a cell exactly when one of its neighbors carries the same
  value. a(n) is the number of distinct maps, i.e. the size of the range of the map over all 4^(4n)
  arrays. Checked by brute force against a(1) = 8 and a(2) = 168.
* The g.f. is A(x) = Sum_{n >= 1} a(n) x^n (the entry's offset), stated as A(x) D(x) = N(x) in the
  formal power series ring over the rationals, with N and D the entry's numerator and denominator:
  G.f.: 2*x*(4 + 4*x + 313*x^2 + 2108*x^3 + 832*x^4) / ((1 - 4*x)*(1 - 16*x)).
  D has constant term 1, so this is the entry's quotient. The listed terms a(1..16) agree with it.
* The closed form is stated in the integers for n > 3, as in the entry.
* main is the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a221022

open PowerSeries

/-- Neighbor relation between cells of an n X 4 array: same row and adjacent columns, same column
and adjacent rows, or one row down and one column left (or the reverse). -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
  (p.1.val + 1 = q.1.val ∧ q.2.val + 1 = p.2.val) ∨
  (q.1.val + 1 = p.1.val ∧ p.2.val + 1 = q.2.val)

/-- The equals-one map of an array: a cell is marked exactly when one of its neighbors carries the
same value. -/
def eqOneMap {n : ℕ} (A : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) : Prop :=
  {q | IsNbr p q ∧ A q = A p}.ncard = 1

/-- a(n): the number of distinct equals-one maps of n X 4 arrays over 0..3. -/
noncomputable def a (n : ℕ) : ℕ := (Set.range (eqOneMap (n := n))).ncard

/-- The sequence from the entry's offset 1. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 1 ≤ n then (a n : ℚ) else 0

/-- Barker's conjectured g.f. and closed form. -/
theorem main :
    A * ((1 - 4 * X) * (1 - 16 * X)) =
      2 * X * (4 + 4 * X + 313 * X ^ 2 + 2108 * X ^ 3 + 832 * X ^ 4) ∧
    ∀ n : ℕ, 3 < n → (a n : ℤ) = 16 ^ n - 81 * 2 ^ (2 * n - 3) := by
  sorry

end OMA.S_oeis_a221022
