import Mathlib

/-!
# A matroid intersection formulation for generalized Sudoku

Source: https://mathoverflow.net/questions/133747

The question asks how matroid independence can model Sudoku candidate assignments,
including generalized puzzles. A completed puzzle corresponds to a common
independent set of four matroids on the allowed assignments, with one assignment
for each cell.

Formalization notes:
* Rows, columns, symbols, and regions are each indexed by `Fin n`. The region map
  may describe standard boxes or any other division into regions of size `n`.
* The allowed assignments encode given clues and any other candidate restrictions.
  A completion uses allowed assignments and never repeats a symbol in a row, column,
  or region. For the usual regions of size `n`, each symbol therefore occurs once.
* The four matroids prevent repetitions at a cell, at a row and symbol, at a column
  and symbol, and at a region and symbol, respectively. The surjectivity condition
  requires an assignment at every cell.
-/

namespace OMA.S_mo_133747

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Entry (n : ℕ) := Cell n × Fin n

def IsCompletion {n : ℕ} (region : Cell n → Fin n) (allowed : Set (Entry n))
    (g : Cell n → Fin n) : Prop :=
  (∀ c, (c, g c) ∈ allowed) ∧
  Function.Injective (fun c => (c.1, g c)) ∧
  Function.Injective (fun c => (c.2, g c)) ∧
  Function.Injective (fun c => (region c, g c))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (region : Cell n → Fin n) (allowed : Set (Entry n)),
    ∃ M : Fin 4 → Matroid (Entry n),
      (∀ j, (M j).E = allowed) ∧
      ∀ I : Set (Entry n),
        (Set.SurjOn Prod.fst I Set.univ ∧ ∀ j, (M j).Indep I) ↔
        ∃ g : Cell n → Fin n, IsCompletion region allowed g ∧
          I = Set.range (fun c => (c, g c)) := by
  sorry

end OMA.S_mo_133747
