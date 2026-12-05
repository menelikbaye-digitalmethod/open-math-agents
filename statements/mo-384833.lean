import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Distinguishing promised zero-one matrices by sums of products of minors

Source: https://mathoverflow.net/questions/384833
Credit: @davidNbreslauer

The source asks how the term count, maximum minor order and number of factors
are related, and proposes polynomial term counts at certain growing orders.
The following finite lower bounds address that question for sums of products
over the two-element field. They allow overlapping minors, repeated factors,
different orders at most m, and different numbers of factors in each term.
The permanent, the determinant and the entry restrictions in the input promise
are tested over the integers.
-/

namespace OMA.S_mo_384833

abbrev IntMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def Promised {n : ℕ} (A : IntMatrix n) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.permanent = A.det ∧ (A.det = 0 ∨ A.det = 1)

/-- Row and column embeddings index a square submatrix. Their enumerations may
be chosen independently because signs disappear in characteristic two. -/
structure Gate (n m : ℕ) where
  order : ℕ
  le_bound : order ≤ m
  rows : Fin order ↪ Fin n
  cols : Fin order ↪ Fin n

def modTwo {n : ℕ} (A : IntMatrix n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  A.map (fun a => (a : ZMod 2))

noncomputable def Gate.eval {n m : ℕ} (g : Gate n m) (A : IntMatrix n) : ZMod 2 :=
  ((modTwo A).submatrix g.rows g.cols).det

abbrev Formula (n m s : ℕ) := Fin s → List (Gate n m)

noncomputable def Formula.eval {n m s : ℕ} (F : Formula n m s) (A : IntMatrix n) : ZMod 2 :=
  ∑ t : Fin s, ((F t).map (fun g => g.eval A)).prod

def Correct {n m s : ℕ} (F : Formula n m s) : Prop :=
  ∀ A : IntMatrix n, Promised A → F.eval A = (A.det : ZMod 2)

/-- A formula needs enough terms to cover all even permutation matrices. It
also needs at least one term whose number of factors times m reaches n. -/
theorem main :
    ∀ (n m s : ℕ), 2 ≤ n → 1 ≤ m → m ≤ n → ∀ F : Formula n m s, Correct F →
      n.factorial ≤ 2 * s * (m.factorial ^ (n / m)) * (n % m).factorial ∧
      ∀ d : ℕ, (∀ t : Fin s, (F t).length ≤ d) → n ≤ m * d := by
  sorry

end OMA.S_mo_384833
