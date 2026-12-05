import Mathlib

/-!
# SO(3) bundles on K3

Source: https://mathoverflow.net/questions/59650
Credit: @bry789123-star

The post recalls that the intersection form of K3 is 2(-E8) ⊕ 3H and quotes Vafa-Witten's
remark that modulo 2 this form is equivalent to 11 copies of H = [[0,1],[1,0]], asking why.
We state exactly that remark: the integer Gram matrix 2(-E8) ⊕ 3H (orthogonal direct sum,
E8 the Cartan matrix of type E8), reduced mod 2, is congruent over ZMod 2 to the orthogonal
sum of 11 copies of H, i.e. Pᵀ A P = 11H for some invertible P. Equivalence of forms is taken
in the standard sense (change of basis). The post's questions about diffeomorphisms of K3 and
w_2 are not stated here.
-/

namespace OMA.S_mo_59650

/-- The hyperbolic plane `H`. -/
def H : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Orthogonal direct sum of two Gram matrices (block diagonal matrix). -/
def orthSum {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- The K3 intersection form `2(-E8) ⊕ 3H`. -/
def K3form : Matrix (Fin 22) (Fin 22) ℤ :=
  orthSum (orthSum (-CartanMatrix.E₈) (-CartanMatrix.E₈)) (orthSum H (orthSum H H))

/-- The orthogonal sum of 11 copies of `H` (Kronecker product of the 11 by 11 identity with `H`). -/
def elevenH : Matrix (Fin 22) (Fin 22) ℤ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kronecker (1 : Matrix (Fin 11) (Fin 11) ℤ) H)

theorem main : ∃ P : Matrix (Fin 22) (Fin 22) (ZMod 2), IsUnit P.det ∧
    P.transpose * K3form.map (Int.cast : ℤ → ZMod 2) * P = elevenH.map (Int.cast : ℤ → ZMod 2) := by
  sorry

end OMA.S_mo_59650
