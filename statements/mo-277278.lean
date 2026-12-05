import Mathlib

/-!
# Cardinality bounds giving an integral binary optimization relaxation

Source: https://mathoverflow.net/questions/277278

Keep the rows Ax ≤ b fixed and vary the bound t on the sum of the variables in
the unit cube. The theorem characterizes all good t by a finite test over row
subsets. For each subset with nonsingular Gram matrix, its candidate is an
explicit affine function of t. Check its coordinates only when it satisfies
all inequalities and attains equality on the selected rows.
-/

namespace OMA.S_mo_277278

abbrev Rows (m n : ℕ) := Unit ⊕ (Fin m ⊕ (Fin n ⊕ Fin n))

def rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Rows m n) (Fin n) ℝ
  | .inl _, _ => 1
  | .inr (.inl i), j => A i j
  | .inr (.inr (.inl i)), j => if i = j then 1 else 0
  | .inr (.inr (.inr i)), j => if i = j then -1 else 0

def rhs {m n : ℕ} (b : Fin m → ℝ) (t : ℝ) : Rows m n → ℝ
  | .inl _ => t
  | .inr (.inl i) => b i
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

def poly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : ℝ) :
    Set (Fin n → ℝ) := {x | (rows A).mulVec x ≤ rhs b t}

def subRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s : Finset (Rows m n)) :
    Matrix s (Fin n) ℝ := fun i j => rows A i.val j

noncomputable def candidate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (s : Finset (Rows m n)) (t : ℝ) : Fin n → ℝ :=
  let M := subRows A s
  (M.transpose * M)⁻¹.mulVec (M.transpose.mulVec (fun i : s => rhs b t i.val))

def binary {n : ℕ} (x : Fin n → ℝ) := ∀ j, x j = 0 ∨ x j = 1

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : ℝ),
    (∀ x ∈ (poly A b t).extremePoints ℝ, binary x) ↔
      ∀ s : Finset (Rows m n), ((subRows A s).transpose * subRows A s).det ≠ 0 →
        let x := candidate A b s t
        x ∈ poly A b t → (subRows A s).mulVec x = (fun i : s => rhs b t i.val) →
        binary x := by
  sorry

end OMA.S_mo_277278
