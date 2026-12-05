import Mathlib

/-!
# Linear transformation of a polyhedral cone

Source: https://mathoverflow.net/questions/179089

The question gives a cone by the inequalities \(Ax\leq 0\) and the generators
\(Ry\) for \(y\geq 0\). It asks for both descriptions of its image under \(T\),
with the new inequalities expressed directly in terms of \(A\) and \(T\).

Formalization notes

* Matrices act on real coordinate vectors. A finite set of row vectors represents
  the rows of the inequality matrix. This allows for redundant rows and for an
  empty list of inequalities.
* The input rows encode \(Ax\leq 0\) and \(Tx=z\), with each equality written
  as two inequalities. Fourier–Motzkin elimination removes the coordinates of
  \(x\), leaving only rows in \(z\). At each step, rows with zero leading
  coefficient are retained. Each negative-leading row and positive-leading
  row are combined with nonnegative multipliers that cancel the leading term.
* The two conclusions identify the image with the inequalities from those rows
  and with the nonnegative linear combinations of the columns of \(TR\).
-/

namespace OMA.S_mo_179089

open Matrix

noncomputable section

/-- The coefficients of a row in the variables to eliminate and the variables to retain. -/
abbrev Row (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def tail {m n : ℕ} (r : Row (m + 1) n) : Row m n :=
  (fun i => r.1 i.succ, r.2)

def eliminate {m n : ℕ} (rows : Finset (Row (m + 1) n)) : Finset (Row m n) := by
  classical
  exact ((rows.filter fun r => r.1 0 = 0).image tail) ∪
    (((rows.filter fun r => r.1 0 < 0) ×ˢ (rows.filter fun r => 0 < r.1 0)).image
      fun (r, s) => s.1 0 • tail r + (-r.1 0) • tail s)

def eliminateAll {n : ℕ} : (m : ℕ) → Finset (Row m n) → Finset (Row 0 n)
  | 0, rows => rows
  | m + 1, rows => eliminateAll m (eliminate rows)

def inputRows {m n p : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (T : Matrix (Fin n) (Fin m) ℝ) : Finset (Row m n) := by
  classical
  exact ((Finset.univ : Finset (Fin p)).image fun i => (A i, 0)) ∪
    ((Finset.univ : Finset (Fin n)).image fun i => (T i, Pi.single i (-1))) ∪
    ((Finset.univ : Finset (Fin n)).image fun i => (-T i, Pi.single i 1))

def imageRows {m n p : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (T : Matrix (Fin n) (Fin m) ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact (eliminateAll m (inputRows A T)).image Prod.snd

theorem main :
    ∀ (m n p q : ℕ), n ≤ m →
    ∀ (A : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin q) ℝ)
      (T : Matrix (Fin n) (Fin m) ℝ),
      (∀ x : Fin m → ℝ, A.mulVec x ≤ 0 ↔ ∃ y : Fin q → ℝ, 0 ≤ y ∧ R.mulVec y = x) →
      ∀ z : Fin n → ℝ,
        ((∃ x : Fin m → ℝ, A.mulVec x ≤ 0 ∧ T.mulVec x = z) ↔
          ∀ r ∈ imageRows A T, dotProduct r z ≤ 0) ∧
        ((∃ x : Fin m → ℝ, A.mulVec x ≤ 0 ∧ T.mulVec x = z) ↔
          ∃ y : Fin q → ℝ, 0 ≤ y ∧ (T * R).mulVec y = z) := by
  sorry

end

end OMA.S_mo_179089
