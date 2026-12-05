import Mathlib

/-!
# Mean convergence time of alternating lexicographic row and column sorting

Source: https://mathoverflow.net/questions/513971
Credit: @zarnab222-dev

This states the case n = 3 of the worst-case claim in the question: for an n x n
binary matrix A, alternately sort the rows (step 1) and the columns (step 2), and so on, into
increasing lexicographic order, and let T(A) be the least t >= 1 with A^(t) fixed by both sorts.
The question asserts: The exact deterministic worst case is max T(A) = 2n - 3 for n >= 3.
Stated here, for n = 3 (so 2n - 3 = 3): every A is fixed by both sorts after 2n - 3 steps (equivalently
T(A) <= 2n - 3, since a matrix fixed by both sorts stays fixed), and some A is not fixed by both
sorts after any t steps with 1 <= t < 2n - 3 (so T(A) = 2n - 3). Conventions: entries are Bool
with false < true, rows and columns are compared lexicographically from their first entry, the
matrix is handled as its list of rows.
-/

namespace OMA.S_mo_513971

/-- Lexicographic comparison of 0/1 words of equal length, with `false < true`. -/
def lexLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLe as bs else (!a && b)

/-- Sort the rows into increasing lexicographic order. -/
def rowSort (M : List (List Bool)) : List (List Bool) :=
  M.insertionSort (fun r s => lexLe r s = true)

/-- Sort the columns into increasing lexicographic order (each column read top to bottom). -/
def colSort (M : List (List Bool)) : List (List Bool) :=
  (rowSort M.transpose).transpose

/-- `iter t M` is `A^(t)`: step 1 sorts rows, step 2 sorts columns, and so on. -/
def iter : ℕ → List (List Bool) → List (List Bool)
  | 0, M => M
  | t + 1, M => if t % 2 = 0 then rowSort (iter t M) else colSort (iter t M)

/-- Fixed by both the row sort and the column sort. -/
def Stable (M : List (List Bool)) : Prop :=
  rowSort M = M ∧ colSort M = M

instance (M : List (List Bool)) : Decidable (Stable M) := by
  unfold Stable; exact inferInstance

/-- The list of rows of a matrix. -/
def toRows {n : ℕ} (A : Fin n → Fin n → Bool) : List (List Bool) :=
  List.ofFn (fun i => List.ofFn (A i))

theorem main :
    (∀ A : Fin 3 → Fin 3 → Bool, Stable (iter (2 * 3 - 3) (toRows A))) ∧
    ∃ A : Fin 3 → Fin 3 → Bool, ∀ t, 1 ≤ t → t < 2 * 3 - 3 → ¬ Stable (iter t (toRows A)) := by
  sorry

end OMA.S_mo_513971
