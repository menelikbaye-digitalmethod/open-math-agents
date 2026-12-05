import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.MinMax
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# A \(k \times n\) matrix with a lot of invertible \(k \times k\) submatrices over \(\mathbb F_2\)

Source: https://mathoverflow.net/questions/221103

All integer pairs \(k \le n\) are covered, including the endpoints \(k=0\) and
\(k=n\). In particular this covers \(k=cn\) for every fixed \(c \in [0,1]\)
at every length for which \(cn\) is an integer. Submatrices are counted by their
sets of \(k\) column indices. A square submatrix is invertible exactly when its
columns are linearly independent.

The explicit construction assigns columns in order. For each candidate next
column, it sums over the \(k\)-element column sets the fraction of completions
that would give independent columns. These fractions are computed from the
already assigned columns. A fixed enumeration breaks ties. The construction
is deterministic and uses exponential time. The requested reciprocal
polynomial bound is expressed by cross multiplication with a positive
polynomial, fixed uniformly across the dimensions.
-/

namespace OMA.S_mo_221103

open Finset
open scoped BigOperators

abbrev Column (k : ℕ) := Fin k → ZMod 2

abbrev Columns (k n : ℕ) := Fin n → Column k

/-- The finite test that only the zero combination of the selected columns vanishes. -/
def independentColumns {k n : ℕ} (a : Columns k n) (s : Finset (Fin n)) : Prop :=
  ∀ c : s → ZMod 2, (∑ j : s, c j • a j.val) = 0 → c = 0

instance {k n : ℕ} (a : Columns k n) (s : Finset (Fin n)) :
    Decidable (independentColumns a s) := by
  unfold independentColumns
  infer_instance

/-- The fraction of independent completions when \(r\) columns are still missing. -/
def completionWeight : ℕ → ℚ
  | 0 => 1
  | r + 1 => completionWeight r * (1 - (1 / 2 : ℚ) ^ (r + 1))

/-- The chosen indices strictly before column \(t\). -/
def assigned {n : ℕ} (s : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  s.filter (fun j => j.val < t)

def subsetScore {k n : ℕ} (a : Columns k n) (t : ℕ) (s : Finset (Fin n)) : ℚ :=
  if independentColumns a (assigned s t) then completionWeight (k - (assigned s t).card) else 0

def score {k n : ℕ} (a : Columns k n) (t : ℕ) : ℚ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, subsetScore a t s

/-- A fixed ordering of all candidate column vectors. -/
def allColumns : (k : ℕ) → List (Column k)
  | 0 => [Fin.elim0]
  | k + 1 => (allColumns k).flatMap (fun v => [Fin.cons 0 v, Fin.cons 1 v])

/-- Choose the next column by maximizing the score among individual columns. -/
def greedyColumns (k n : ℕ) : ℕ → Columns k n
  | 0 => 0
  | t + 1 =>
    if ht : t < n then
      let a := greedyColumns k n t
      let j : Fin n := ⟨t, ht⟩
      let value := fun v => score (Function.update a j v) (t + 1)
      Function.update a j (((allColumns k).argmax value).getD 0)
    else
      greedyColumns k n t

def construct (k n : ℕ) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  fun i j => greedyColumns k n n j i

def invertibleCount {k n : ℕ} (a : Matrix (Fin k) (Fin n) (ZMod 2)) : ℕ :=
  ((univ : Finset (Fin n)).powersetCard k |>.filter
    (independentColumns (fun j i => a i j))).card

theorem main :
    ∃ P : Polynomial ℕ, (∀ n, 0 < P.eval n) ∧
      ∀ n k, k ≤ n → n.choose k ≤ P.eval n * invertibleCount (construct k n) := by sorry

end OMA.S_mo_221103
