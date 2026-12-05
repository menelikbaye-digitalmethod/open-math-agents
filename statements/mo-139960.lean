import Mathlib

/-!
# Row subset selection to optimize the Euclidean condition number

Source: https://mathoverflow.net/questions/139960 (divB, CC BY-SA 3.0).
License: https://creativecommons.org/licenses/by-sa/3.0/
Formalization: @thomasharvey94

For a tall matrix of full column rank, the condition number is the largest
singular value divided by the smallest column singular value. For its wide
transpose use the row singular values. These are the same optimization problem.
The second assertion supplies an explicit reduction from PARTITION to the
decision whether the optimal condition number is exactly one. It already uses
two columns, 4n integer rows and a requirement to select exactly 3n rows.
-/

namespace OMA.S_mo_139960

open Matrix Finset
open scoped ComplexOrder

/-- The positive spectral window giving condition number at most K. -/
def window {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ t : ℝ, 0 < t ∧
    (G-(t:ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef ∧
    (((t*K^2:ℝ):ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)-G).PosSemidef

abbrev Rows (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)

def radix {n : ℕ} (a : Fin n → ℕ) := 4*(n+(∑ i, a i)+1)
def large {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℤ := (radix a : ℤ)^(n+i.val+1)
def small {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℤ := (a i:ℤ)*(radix a : ℤ)^(n-(i.val+1))

def encoded {n : ℕ} (a : Fin n → ℕ) : Matrix (Rows n) (Fin 2) ℤ :=
  Matrix.of (Sum.elim
    (Sum.elim (fun i => ![large a i + small a i, 0]) (fun i => ![large a i - small a i, 0]))
    (Sum.elim (fun i => ![0, large a i]) (fun i => ![0, small a i])))

/-- Unweighted row Gram matrix, with the sum restricted to selected rows. -/
def selectedGram {ι : Type*} (A : Matrix ι (Fin 2) ℤ) (S : Finset ι) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => ∑ t ∈ S, A t i*A t j

def selectedComplexGram {ι : Type*} (A : Matrix ι (Fin 2) ℤ) (S : Finset ι) : Matrix (Fin 2) (Fin 2) ℂ :=
  let X := (A.map (Int.castRingHom ℂ)).submatrix (fun t : S => t.val) id
  X.conjTranspose*X

theorem main :
    (∀ {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℂ) (K : ℝ),
      window (A.conjTranspose*A) K ↔ window (A.transpose*A.transpose.conjTranspose) K) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℕ),
      (∃ P : Finset (Fin n), 2*(∑ i ∈ P, a i) = ∑ i, a i) ↔
      ∃ S : Finset (Rows n), S.card = 3*n ∧ window (selectedComplexGram (encoded a) S) 1) ∧
    (∀ {n : ℕ} (a : Fin n → ℕ) (i : Rows n) (j : Fin 2),
      |encoded a i j| ≤ 2*(radix a:ℤ)^(2*n)) := by
  sorry

end OMA.S_mo_139960
