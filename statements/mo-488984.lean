import Mathlib

/-! # Alternating sign in a formula for the Euler class
https://mathoverflow.net/questions/488984

In the permutation expansion, `rowEuler` uses the array whose first
index specifies the input basis vector. For ordinary (column) matrix
components that array is the transpose. The coefficient algebra may
also be an algebra of even forms, where products commute.
-/
namespace OMA.S_mo_488984

variable {R : Type*} [CommRing R] [Algebra ℝ R]

def first {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def second {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by omega⟩

noncomputable def pairedSum {n : ℕ} (A : Matrix (Fin (2*n)) (Fin (2*n)) R) : R :=
  ∑ p : Equiv.Perm (Fin (2*n)), ((p.sign : ℤ) : R) *
    ∏ i : Fin n, A (p (first i)) (p (second i))

noncomputable def rowEuler {n : ℕ} (A : Matrix (Fin (2*n)) (Fin (2*n)) R) : R :=
  (((4 * Real.pi)⁻¹ ^ n / n.factorial : ℝ)) • pairedSum A

theorem main : ∀ {R : Type*} [CommRing R] [Algebra ℝ R] (n : ℕ) (_ : 0 < n)
    (Ω : Matrix (Fin (2*n)) (Fin (2*n)) R), Ω.transpose = -Ω →
    pairedSum Ω.transpose = (-1 : R)^n * pairedSum Ω ∧
    rowEuler Ω.transpose = (((-4 * Real.pi)⁻¹ ^ n / n.factorial : ℝ)) • pairedSum Ω := by sorry

end OMA.S_mo_488984
