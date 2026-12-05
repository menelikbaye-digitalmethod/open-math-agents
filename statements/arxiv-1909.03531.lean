import Mathlib

/-!
# The total derivative of a hook determinant

François Bergeron, *(GL_k × S_n)-modules and nabla of hook-indexed Schur functions*,
Section 1, the differentiation identity following equation (1.2).
https://arxiv.org/abs/1909.03531

The hook determinant has an inert first column followed by the power columns,
with the exponent a omitted. Differentiating after translating each x variable
by the same parameter and evaluating at zero gives the sum of the partial
derivatives. The resulting determinant omits a+1 and has coefficient a+1,
or is zero if the omitted power was already the last one.
-/

namespace OMA.S_arxiv_1909_03531

def exponent (a j : ℕ) : ℕ := if j ≤ a then j - 1 else j

def hookMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val = 0 then θ i else x i ^ exponent a j.val

theorem main : ∀ (n : ℕ) (a : Fin n)
    (x θ : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ),
    let M := hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
      (fun i => Polynomial.C (θ i)) a.val
    (Polynomial.derivative M.det).eval 0 =
      if a.val + 1 < n then
        ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
          (hookMatrix x θ (a.val + 1)).det
      else 0 := by
  sorry

end OMA.S_arxiv_1909_03531
