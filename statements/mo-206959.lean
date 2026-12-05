import Mathlib

/-!
Identifying a smooth symmetric function and its permutation from a sampled grid

Source: https://mathoverflow.net/questions/206959

The question asks for a class of smooth symmetric functions on the unit square
that can be identified from the matrix of samples at $(\pi(i)/n,\pi(j)/n)$.
The class below consists of polynomial functions of degree less than $n$ in each
variable whose diagonal samples are strictly increasing in the grid order.

Formalization notes:
* The grid uses zero-based Lean indices, so its points are $(i+1)/n$, including
  $1$ and omitting $0$, as in the source.
* A polynomial in the first variable has univariate polynomials in the second
  variable as coefficients. These polynomials restrict to smooth functions.
  Symmetry and the range in $[0,1]$ are both required on the unit square.
* The observation map takes a function and a sampling permutation. Its
  injectivity gives joint recovery of the function and permutation.
-/

open Polynomial Set

namespace OMA.S_mo_206959

noncomputable def grid {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ) + 1) / (n : ℝ)

noncomputable def evaluate (p : Polynomial (Polynomial ℝ)) (x y : ℝ) : ℝ :=
  (p.map (evalRingHom y)).eval x

def Admissible (n : ℕ) (p : Polynomial (Polynomial ℝ)) : Prop :=
  p.natDegree < n ∧ (∀ k, (p.coeff k).natDegree < n) ∧
  StrictMono (fun i : Fin n => evaluate p (grid i) (grid i)) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    evaluate p x y = evaluate p y x ∧ evaluate p x y ∈ Icc (0 : ℝ) 1

noncomputable def observed {n : ℕ} (p : Polynomial (Polynomial ℝ))
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => evaluate p (grid (π i)) (grid (π j)))

theorem main : ∀ n : ℕ, 0 < n →
    Function.Injective (fun z : {p // Admissible n p} × Equiv.Perm (Fin n) =>
      observed z.1.val z.2) := by
  sorry

end OMA.S_mo_206959
