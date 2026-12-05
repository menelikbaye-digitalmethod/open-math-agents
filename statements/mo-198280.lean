import Mathlib

/-!
# Adding a row to a uniformly random standard Young tableau

Source: https://mathoverflow.net/questions/198280
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Alex R. asks for a uniform sampling correspondence when a new first row is
attached and whether the larger tableau set always splits as the product of
the smaller set and a finite auxiliary set. A partition is listed in decreasing
order, with positive parts. A row has at least the width of its predecessor.
Tableau labels are zero indexed. A uniform correspondence is given as a
bijection with auxiliary uniform seeds on both sides. The relatively prime
seed sizes are the smallest ones allowed by the two tableau counts. The
second clause gives a negative answer to the proposed Cartesian factorization.
The question also mentions a specific classical sorting algorithm. Its use is
one way to construct a sampling correspondence.

For shape (2,1) and a new first row of width 2 the cardinalities are 2 and 5.
The classical tableau algorithms are due to Novelli, Pak and Stoyanovskii and
to Franzblau and Zeilberger. The numerical obstruction uses only the definitions.
-/

namespace OMA.S_mo_198280

/-- An enumeration of the cells of a fixed Young diagram, in (row,column) coordinates. -/
abbrev CellLayout (n : ℕ) := Fin n → ℕ × ℕ

/-- The labels 1 through n, zero-indexed in Lean, strictly increasing within rows and columns. -/
def standard {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ((c i).1 = (c j).1 ∧ (c i).2 < (c j).2) ∨
         ((c i).2 = (c j).2 ∧ (c i).1 < (c j).1) → p i < p j

instance {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Decidable (standard c p) :=
  by unfold standard; infer_instance

def fillings {n : ℕ} (c : CellLayout n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (standard c)

/-- Cells are listed by row, from left to right in each row. -/
def cells (rows : List ℕ) : List (ℕ × ℕ) :=
  rows.zipIdx.flatMap fun (width,i) => (List.range width).map fun j => (i,j)

def tableaux (rows : List ℕ) := ↥(fillings (cells rows).get)

instance (rows : List ℕ) : Fintype (tableaux rows) := inferInstanceAs (Fintype (↥(fillings _)))

theorem main :
    (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      let m := Fintype.card (tableaux rows)
      let n := Fintype.card (tableaux (width :: rows))
      Nonempty ((tableaux rows × Fin (n / m.gcd n)) ≃
        (tableaux (width :: rows) × Fin (m / m.gcd n)))) ∧
    ¬ (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      ∃ k : ℕ, Nonempty (tableaux (width :: rows) ≃ tableaux rows × Fin k)) := by
  sorry

end OMA.S_mo_198280
