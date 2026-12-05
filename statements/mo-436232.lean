import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Distinguishing a full cycle in the ordinary character table
Source: https://mathoverflow.net/questions/436232
Credit: @kieranhiett-maker

For the ordinary complex character table of S_n, subtract the column for
(n) from all other columns. Direct sums add these difference vectors.
A representation distinguishes (n) exactly when none of its differences
is zero. Trivial summands do not affect separation and may be discarded.
-/
namespace OMA.S_mo_436232
abbrev Row (k : ℕ) := ℕ × (Fin k → ℤ)

/-- A multiplicity for each row, with no bound imposed on an individual
multiplicity except the total dimension budget. -/
def feasible {k : ℕ} : List (Row k) → ℕ → (Fin k → ℤ) → Prop
  | [], _, v => ∀ j, v j ≠ 0
  | (d,w)::rs, b, v => ∃ m : ℕ, m*d ≤ b ∧
      feasible rs (b-m*d) (fun j => v j + (m : ℤ)*w j)

/-- Finite exact search with the remaining dimension budget. -/
def search {k : ℕ} : List (Row k) → ℕ → (Fin k → ℤ) → Bool
  | [], _, v => decide (∀ j, v j ≠ 0)
  | (d,w)::rs, b, v => (List.range (b/d+1)).any fun m =>
      search rs (b-m*d) (fun j => v j + (m : ℤ)*w j)

/-- S₇ rows indexed by the nontrivial partitions in descending
lexicographic order. Columns use the same order, omitting (7). -/
def seven : List (Row 14) :=
  [(6, ![1,0,2,0,1,3,1,0,2,4,1,3,5,7]),
   (14, ![-1,1,-1,0,0,0,-1,2,0,2,2,2,6,14]),
   (15, ![-1,-1,-1,0,-2,0,-1,-2,-2,2,-4,-2,4,14]),
   (14, ![0,-1,-1,1,0,-2,2,-1,1,-1,0,2,4,14]),
   (35, ![1,0,0,-1,1,-1,-1,-1,-1,-1,1,-1,5,35]),
   (20, ![1,1,1,1,1,1,3,3,1,3,1,-3,1,21]),
   (21, ![0,1,1,-1,-1,-1,0,1,1,-3,-3,1,1,21]),
   (21, ![0,-1,1,1,-1,1,0,1,-1,-3,3,1,-1,21]),
   (35, ![-1,0,0,1,1,1,-1,-1,1,-1,-1,-1,-5,35]),
   (15, ![-1,-1,-1,-2,-2,-2,-1,-2,0,2,2,-2,-6,14]),
   (14, ![0,1,-1,-1,0,2,2,-1,-1,-1,0,2,-4,14]),
   (14, ![1,-1,-1,0,0,0,-1,2,0,2,-2,2,-6,14]),
   (6, ![1,2,2,2,1,-1,1,0,0,4,1,3,-3,7]),
   (1, ![-2,-2,0,-2,0,-2,0,0,-2,0,-2,0,-2,0])]

theorem main :
    (∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
      (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v)) ∧
    (¬ feasible seven 15 0 ∧ feasible seven 16 0) := by
  sorry

end OMA.S_mo_436232
