import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Matrix.Basis

/-!
# The use of concavity of log det (u_{j k-bar})

Source: https://mathoverflow.net/questions/315063
Credit: @xor2k

The post (TeX as in the dump) defines F(a_{1 1-bar}, ..., a_{n n-bar}) := log det (a_{i j-bar}) on
complex n x n matrices, recalls that F is concave on positive Hermitian matrices, i.e.
'for any positive Hermitian matrix A, we have
sum_{i,j,k,l=1}^{n} (d^2 F / d a_{i j-bar} d a_{k l-bar})(A) m_{i j-bar} m_{k l-bar} <= 0, (1)
where (m_{i j-bar}) is any Hermitian matrix', and then asks:
'In many papers and literature, e.g here I often see that authors used the following inequality
sum_{i,j,k,l=1}^{n} (d^2 F / d a_{i j-bar} d a_{k l-bar})(A) u_{i j-bar gamma} u_{k l-bar gamma-bar} <= 0, (2)
for a fixed gamma. Here u in C^3 be a real-valued function and u_{i j-bar gamma} denotes
d^3 u / d z_i d z_j-bar d z_gamma. My question: I cannot see where the conclusion (2) comes from.
Note that (u_{i j-bar gamma}) is not a Hermitian matrix, for a fixed gamma.'

The claim formalized is inequality (2) itself, with the post's own objects.

Reading choices.
* F is log det on complex n x n matrices, the coordinates a_{i j-bar} being the n^2 matrix
  entries (a_{i j-bar} is entry (i, j)); log is the principal branch Complex.log. Near a
  positive definite A the determinant is close to the positive real det A, so the branch is
  irrelevant for the derivatives at A.
* d^2 F / d a_{i j-bar} d a_{k l-bar} (A) is the mixed second partial derivative in the usual
  sense: first the complex derivative in the entry (k, l), then in the entry (i, j), at A.
  It is written with one-variable complex derivatives along the matrix units
  E_{ij} = Matrix.single i j 1, so no matrix norm is chosen.
* 'positive Hermitian matrix' = positive definite Hermitian (Matrix.PosDef).
* For a fixed point and a fixed gamma put P i j := u_{i j-bar gamma}. Since u is real valued,
  u_{k l-bar gamma-bar} is the complex conjugate of u_{l k-bar gamma}, i.e. star (P l k).
  For one fixed gamma the matrix P is an arbitrary complex matrix (a real cubic polynomial u
  realizes any prescribed P), so (2) is stated for every complex matrix P.
* 'sum <= 0' for a complex number is read in the order of ComplexOrder: the sum is real and
  at most 0 (this is the meaning needed when (2) is used, and it implies real part <= 0).

The dump ends in April 2024; no answer there was accepted, and later answers were not available.
-/

namespace OMA.S_mo_315063

open scoped ComplexOrder

/-- The function F = log det on complex n x n matrices. -/
noncomputable def F {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.log X.det

/-- The mixed second partial derivative d^2 F / d a_{i j-bar} d a_{k l-bar} at A: the complex
derivative in the entry (k, l) at A + s E_{ij}, then the complex derivative of that in s at 0. -/
noncomputable def hess {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n) : ℂ :=
  deriv (fun s : ℂ =>
    deriv (fun t : ℂ => F (A + s • Matrix.single i j 1 + t • Matrix.single k l 1)) 0) 0

/-- Inequality (2): for positive definite A and P i j = u_{i j-bar gamma} (so that
u_{k l-bar gamma-bar} = star (P l k)), the sum is a real number at most 0. -/
theorem main :
    ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℂ), A.PosDef →
      ∑ i, ∑ j, ∑ k, ∑ l, hess A i j k l * P i j * star (P l k) ≤ 0 := by
  sorry

end OMA.S_mo_315063
