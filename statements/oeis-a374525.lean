import Mathlib

/-!
# OEIS A374525: 0-1 matrices reaching a fixed point after k alternating row and column sorts

Source: https://oeis.org/A374525
Credit: Sudharsan Rajendiran

T(n,k) is the number of distinct n X n {0,1}-matrices that reach a fixed point after k
alternately applied sorts by rows and columns (an irregular triangle, k ≥ 0). The entry
conjectures that for n ≥ 3 the last positive term in row n is T(n, 2n-3), i.e. T(n, 2n-3) > 0
and T(n, k) = 0 for all k > 2n-3. We state exactly this.

Conventions (chosen reading, matching the examples and reproducing rows 1 to 4 of the data,
checked numerically): a matrix is the list of its rows, each row a list of 0/1 entries.
Sorting by rows reorders the rows increasingly in lexicographic order (for 0/1 rows of equal
length this is the numeric order of the rows read as binary numbers, most significant entry
first); sorting by columns is the same operation applied to the transpose. Starting from the
matrix, a row sort and a column sort are applied alternately (row sort first; by transposition
symmetry starting with columns gives the same counts), and k is the number of these sorts that
actually change the matrix before a fixed point of both sorts is reached. Matrices that never
reach such a fixed point (if any) are counted in no T(n,k).
-/

namespace OMA.S_oeis_a374525

/-- The value of a 0/1 row read as a binary number, first entry most significant. -/
def key (r : List ℕ) : ℕ := Nat.ofDigits 2 r.reverse

/-- Sort the rows of a matrix (list of rows) increasingly in lexicographic order. -/
def sortRows (M : List (List ℕ)) : List (List ℕ) := M.insertionSort (fun r s => key r ≤ key s)

/-- Sort the columns of a matrix increasingly in lexicographic order. -/
def sortCols (M : List (List ℕ)) : List (List ℕ) := (sortRows M.transpose).transpose

/-- A matrix fixed by both sorts. -/
def Stable (M : List (List ℕ)) : Prop := sortRows M = M ∧ sortCols M = M

/-- The matrix after `j` alternately applied sorts, row sort first. -/
def iter (M : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => M
  | j + 1 => if j % 2 = 0 then sortRows (iter M j) else sortCols (iter M j)

/-- An `n × n` 0/1 matrix as the list of its rows. -/
def toRows {n : ℕ} (A : Fin n → Fin n → Fin 2) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => ((A i j : Fin 2) : ℕ)

/-- `M` reaches a fixed point after exactly `k` sorts that change the matrix. -/
def Reaches (M : List (List ℕ)) (k : ℕ) : Prop :=
  ∃ j : ℕ, Stable (iter M j) ∧ ((Finset.range j).filter fun i => iter M (i + 1) ≠ iter M i).card = k

/-- A374525: T(n,k), the number of `n × n` 0/1 matrices reaching a fixed point after `k` sorts. -/
noncomputable def T (n k : ℕ) : ℕ := Nat.card {A : Fin n → Fin n → Fin 2 // Reaches (toRows A) k}

theorem main : ∀ n : ℕ, 3 ≤ n → 0 < T n (2 * n - 3) ∧ ∀ k : ℕ, 2 * n - 3 < k → T n k = 0 := by
  sorry

end OMA.S_oeis_a374525
