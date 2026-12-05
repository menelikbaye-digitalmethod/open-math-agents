import Mathlib

/-!
# The two witnesses in the random matrix question

Source: https://mathoverflow.net/questions/287987
Credit: @laurilehtinen

The question adds an integer-shell requirement on the left witness. Part one
exhibits an invertible positive-probability outcome where no integer left
witness has the required length and residual. In dimension two use A=1,
B=4 and independent uniform entries in {0,...,127}. The general statement uses
arbitrary finite row laws and real exponents.
Part two chooses the other witness from the exposed rows alone. The
squared shell bounds use 0.9 and 1.1 exactly, and the residual threshold is 2n².
-/

namespace OMA.S_mo_287987

open Finset

abbrev Vec (n : ℕ) := Fin n → ℤ

def sqLength {n : ℕ} (x : Vec n) : ℤ := ∑ j, (x j)^2

def dot {n : ℕ} (x y : Vec n) : ℤ := ∑ j, x j * y j

def applyRows {m n : ℕ} (r : Fin m → Vec n) (x : Vec n) : Vec m := fun i => dot (r i) x

/-- A finitely supported distribution on integer rows. Outcomes may give the same row. -/
structure RowLaw (n : ℕ) where
  Outcome : Type
  [finite : Fintype Outcome]
  row : Outcome → Vec n
  mass : Outcome → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

noncomputable def atom {n : ℕ} (X : RowLaw n) (w : Vec n) (a : ℤ) : ℝ := by
  letI : Fintype X.Outcome := X.finite
  exact ∑ x ∈ univ.filter (fun x => dot (X.row x) w = a), X.mass x

def shell {n : ℕ} (s : ℝ) (w : Vec n) : Prop :=
  81 * s^2 ≤ 100 * (sqLength w : ℝ) ∧ 100 * (sqLength w : ℝ) ≤ 121 * s^2

def poor {n : ℕ} (X : Fin n → RowLaw n) (A B : ℝ) (w : Vec n) : Prop :=
  shell ((n : ℝ) ^ (B+2)) w ∧ ∀ i a, atom (X i) w a * (n : ℝ)^(A+4) ≤ 1

theorem main :
    (∃ (n : ℕ) (A B C : ℝ) (X : Fin n → RowLaw n) (M : Matrix (Fin n) (Fin n) ℤ) (w : Vec n),
      2 ≤ n ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
      (∀ i x j, |((X i).row x j : ℝ)| ≤ (n : ℝ)^C) ∧
      (∀ i, ∃ x, 0 < (X i).mass x ∧ (X i).row x = M i) ∧
      M.det ≠ 0 ∧ poor X A B w ∧ sqLength (M.mulVec w) ≤ (2*(n:ℤ)^2)^2 ∧
      ∀ v : Vec n, sqLength v = sqLength w → (2*(n:ℤ)^2)^2 < sqLength (M.vecMul v)) ∧
    (∀ (n : ℕ) (A B : ℝ) (X : Fin (n+1) → RowLaw (n+1)),
      ∃ choose : (Fin n → Vec (n+1)) → Vec (n+1),
        ∀ (M : Fin (n+1) → Vec (n+1)) (w : Vec (n+1)),
          poor X A B w → sqLength (applyRows M w) ≤ (2*((n+1:ℕ):ℤ)^2)^2 →
          let rows := fun j : Fin n => M j.castSucc
          poor X A B (choose rows) ∧ sqLength (applyRows rows (choose rows)) ≤ (2*((n+1:ℕ):ℤ)^2)^2 ∧
          4 * sqLength (choose rows) ≤ 9 * sqLength w) := by
  sorry

end OMA.S_mo_287987
