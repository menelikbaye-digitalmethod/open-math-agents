import Mathlib

/-!
# Non-linearly isomorphic non-equivalent $G-$representations?

Source: https://mathoverflow.net/questions/179208
Credit: @pankajarm

What is stated: the answer is no. Let k be a field, G a group, and rho, rho' matrix
representations of G on k^n and k^m. A scheme isomorphism of affine spaces A^n -> A^m over k is
given by its comorphism, a k-algebra isomorphism phi from k[y_1..y_m] to k[x_1..x_n]. The
hypothesis says that this isomorphism is G-equivariant: for every g, composing with the linear
automorphism rho g of A^n (comorphism `linAct (rho g)`, which sends x_i to sum_j (rho g)_ij x_j)
agrees with composing with the linear automorphism rho' g of A^m. The conclusion is that the
two representations are equivalent: there are mutually inverse matrices P, Q (so n = m) with
P * rho g = rho' g * P for all g.
Reading choices: the group acts through its k-points, i.e. G is an abstract group and the
representations are homomorphisms to square matrices; equivariance is required for every group
element. For an algebraic group over an algebraically closed field (in particular the case
k = complex numbers, G reductive, that the asker singles out) this is the same as scheme-theoretic
equivariance and equivalence, since the k-points are dense. The isomorphism is not assumed to
fix the origin or to be linear.
Asks left out: non-reduced group schemes or group schemes over non-closed fields whose k-points
are not dense are not covered by the abstract-group formulation.
How it is settled: proved in the proof file; the image of the origin is a fixed point and the
differential of the isomorphism at the origin is a linear equivariant isomorphism (done on
cotangent spaces with first-order jets, then transposed).
-/

namespace OMA.S_mo_179208

/-- The comorphism of the linear map `x ↦ A x` of affine `n`-space: `x_i ↦ ∑ j, A i j * x_j`. -/
noncomputable def linAct {k : Type*} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

theorem main : ∀ (k : Type*) [Field k] (G : Type*) [Group G] (n m : ℕ)
    (ρ : G →* Matrix (Fin n) (Fin n) k) (ρ' : G →* Matrix (Fin m) (Fin m) k)
    (φ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin n) k),
    (∀ (g : G) (q : MvPolynomial (Fin m) k),
      linAct (ρ g) (φ q) = φ (linAct (ρ' g) q)) →
    ∃ (P : Matrix (Fin m) (Fin n) k) (Q : Matrix (Fin n) (Fin m) k),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g : G, P * ρ g = ρ' g * P := by sorry

end OMA.S_mo_179208
