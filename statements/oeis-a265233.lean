import Mathlib

/-!
# A265233: Number of 3 X n arrays containing n copies of 0..2 with no equal vertical neighbors and new values introduced sequentially from 0.

Source: https://oeis.org/A265233
Credit: @ivillar

Status: false as stated (counterexample n = 3: with a(0) = 1, a(1) = 1, a(2) = 7, a(3) = 56 the
left side is 9*56 - 120*7 + 384*1 - 288*1 = -240), kept as the target of a disproof.

Conjecture (R. J. Mathar, Dec 08 2015), in the formula section of A265233:
n^2*a(n) +(-19*n^2+19*n-6)*a(n-1) +96*(n-1)^2*a(n-2) -144*(n-1)*(n-2)*a(n-3)=0.

A265233 (offset 0, R. H. Hardin, Dec 06 2015; row 3 of A265232): data 1, 1, 7, 56, 495, 4686,
46456, 475392, 4976271, ...

Formalization notes:
* A 3 X n array is a map `A : Fin 3 → Fin n → Fin 3` (row, column ↦ entry). It is counted when
  each of 0, 1, 2 occurs exactly n times, no two vertically adjacent entries are equal, and new
  values are introduced sequentially from 0 in the reading order (row by row, left to right):
  every entry is at most 1 + the largest earlier entry (so the first entry is 0). The cell
  (r, j) has reading position r*n + j. (The count does not depend on the reading order: the
  last condition picks one array out of each class of 3! relabelings.) A brute-force count with
  this definition gives 1, 1, 7, 56, 495 for n = 0..4, as in the data; a(0) = 1 counts the empty
  array.
* No range is given; the recurrence is stated in `ℤ` for every n ≥ 3, the values of n for which
  all its terms are defined (offset 0). On the data it holds for every listed n ≥ 4 and fails at
  n = 3.
-/

namespace OMA.S_oeis_a265233

/-- The conditions on a 3 X n array: n copies of each value, no equal vertical neighbors, and
new values introduced sequentially from 0 in reading order. -/
def Valid (n : ℕ) (A : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
  (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
  (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
    (Finset.univ.filter fun p : Fin 3 × Fin n =>
      (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)

instance (n : ℕ) : DecidablePred (Valid n) := fun A =>
  inferInstanceAs (Decidable
    ((∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
    (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
    (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
      (Finset.univ.filter fun p : Fin 3 × Fin n =>
        (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)))

/-- A265233(n): the number of such 3 X n arrays. -/
def a (n : ℕ) : ℕ := Fintype.card {A : Fin 3 → Fin n → Fin 3 // Valid n A}

/-- Mathar's recurrence, as printed (no range given): for every n ≥ 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (n : ℤ) ^ 2 * a n + (-19 * (n : ℤ) ^ 2 + 19 * n - 6) * a (n - 1) +
      96 * ((n : ℤ) - 1) ^ 2 * a (n - 2) - 144 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a265233
