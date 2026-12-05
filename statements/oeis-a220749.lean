import Mathlib

/-!
# OEIS A220749: Barker's conjectures for equals-one maps of n X 4 arrays (horizontal and vertical neighbors)

Source: https://oeis.org/A220749 (R. H. Hardin, Dec 18 2012), OEIS Foundation, CC BY-SA 4.0.
Conjectures from Colin Barker, Aug 03 2018, as listed in the entry's formula section.
Credit: @kaceymon

Entry A220749, offset 1: Equals one maps: number of n X 4 binary arrays indicating the locations of
corresponding elements equal to exactly one of their horizontal and vertical neighbors in a random 0..3 n X 4 array.
Data: 8, 176, 3778, 65084, 1048014, 16776688, 268434892, 4294966696, ...

Formalization notes:
* An array is a function from the cells `Fin n × Fin 4` to the four values `Fin 4`.
* Two cells are neighbors when they differ by one of the offsets (0, ±1) and (±1, 0) (row, column),
  staying inside the array. 
* The equals-one map of an array marks a cell exactly when one of its neighbors carries the same
  value. a(n) is the number of distinct maps, i.e. the size of the range of the map over all 4^(4n)
  arrays. Checked by brute force against a(1) = 8 and a(2) = 176.
* The g.f. is A(x) = Sum_{n >= 1} a(n) x^n (the entry's offset), stated as A(x) D(x) = N(x) in the
  formal power series ring over the rationals, with N and D the entry's numerator and denominator:
  G.f.: 2*x*(4 + 16*x + 437*x^2 + 1380*x^3 - 820*x^4 - 120*x^5 - 1187*x^6 + 560*x^7) / ((1 - x)^2*(1 - 16*x)).
  D has constant term 1, so this is the entry's quotient. The listed terms a(1..16) agree with it.
* The closed form is stated in the integers for n > 5, as in the entry.
* main is the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a220749

open PowerSeries

/-- Neighbor relation between cells of an n X 4 array: same row and adjacent columns, or same column and adjacent rows. -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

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
    A * ((1 - X) ^ 2 * (1 - 16 * X)) =
      2 * X * (4 + 16 * X + 437 * X ^ 2 + 1380 * X ^ 3 - 820 * X ^ 4 - 120 * X ^ 5 -
        1187 * X ^ 6 + 560 * X ^ 7) ∧
    ∀ n : ℕ, 5 < n → (a n : ℤ) = 16 ^ n - 36 * n - 312 := by
  sorry

end OMA.S_oeis_a220749
