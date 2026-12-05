import Mathlib
/-! # Geometric meaning of Ricci-flatness
Source: https://mathoverflow.net/questions/126508

A pointwise, orthonormal-coordinate formulation. `R a i b j` denotes
⟨R(e_a,e_i)e_j,e_b⟩. The hypotheses are the algebraic curvature
symmetries, including the first Bianchi identity. The matrix `Jac R v` is the
Jacobi operator w ↦ R(w,v)v. Thus its trace is the sum of the sectional
curvatures of planes containing a unit v (the v term is zero).
The last identity gives scalar curvature as twice the sum over coordinate
2-planes. No global flatness or local isometry conclusion is asserted.
-/
namespace OMA.S_mo_126508

def Ric {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ a, R a i a j

def Jac {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => ∑ i, ∑ j, v i * v j * R a i b j

theorem main : ∀ (n : ℕ), 0 < n →
  ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ),
  (∀ a b c d, R a b c d = -R b a c d) →
  (∀ a b c d, R a b c d = -R a b d c) →
  (∀ a b c d, R a b c d = R c d a b) →
  (∀ a b c d, R a b c d + R b c a d + R c a b d = 0) →
  ((∀ i j, Ric R i j = 0) ↔ (∀ v, Matrix.trace (Jac R v) = 0)) ∧
  (∀ v, Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j) ∧
  (∀ i, Ric R i i = ∑ a, R a i a i) ∧
  (∑ i, Ric R i i) = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j i j := by
  sorry
end OMA.S_mo_126508
