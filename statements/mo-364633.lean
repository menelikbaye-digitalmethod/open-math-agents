import Mathlib

/-!
# Normalized trace of the square of the unsigned rectangular Young product

Source: https://mathoverflow.net/questions/364633.

The normalized trace counts `(s,c,r,d⁻¹)` with `s c r d⁻¹ = 1`, where
`s,r` preserve rows and `c,d` preserve columns. Grouping the column data
by their row-to-row multiplicities gives a product of factorials for each
pair of column data with equal multiplicities, and zero for other pairs.
-/
namespace OMA.S_mo_364633
open Equiv

abbrev Rows (p q : ℕ) := Fin p → Perm (Fin q)
abbrev Cols (p q : ℕ) := Fin q → Perm (Fin p)

def row {p q} (r : Rows p q) (x : Fin p × Fin q) : Fin p × Fin q := (x.1, r x.1 x.2)

def col {p q} (c : Cols p q) (x : Fin p × Fin q) : Fin p × Fin q := (c x.2 x.1, x.2)

def multiplicity {p q} (c : Cols p q) (i j : Fin p) : ℕ :=
  Fintype.card {k : Fin q // c k i = j}

noncomputable def term {p q} (c d : Cols p q) : ℕ := by
  classical
  exact if ∀ i j, multiplicity c i j = multiplicity d i j then
    ∏ i : Fin p, ∏ j : Fin p, (multiplicity c i j).factorial else 0

theorem main : ∀ p q : ℕ,
    Nat.card {w : Cols p q × Cols p q × Rows p q × Rows p q //
      ∀ x, row w.2.2.2 (col w.1 (row w.2.2.1 x)) = col w.2.1 x} =
      ∑ c : Cols p q, ∑ d : Cols p q, term c d := by
  sorry

end OMA.S_mo_364633
