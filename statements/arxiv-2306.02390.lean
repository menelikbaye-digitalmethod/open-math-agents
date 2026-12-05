import Mathlib

/-!
# The explicit (2,3)-generators of Ω_9(q): orders, isometry, trace

Source: https://arxiv.org/abs/2306.02390 (M. A. Pellegrini, M. C. Tamburini Bellani, On the
(2,3)-generation of the finite simple orthogonal groups (odd-dimensional case), Section 4,
the case n ∈ {9, 11, 13, 17}, Figure 1 and the computations following it)

> In this section we take J = diag(I_{n−3}, (0 0 1; 0 1 0; 1 0 0)) of determinant −1.
> For any a ∈ F_q^* we define four matrices x_1, x_2, y_1, y_2 ∈ SL_n(q) with x_i^2 = y_i^3 = I_n
> as follows. (x_1) x_1 acts on {e_1,...,e_n} as the identity if n = 9; ...
> (x_2) x_2 = diag(I_{n−9}, x̄), where x̄ = x̄(a) is as in Figure 1. (y_1) y_1 acts as the identity if
> n ∈ {9, 11}; ... (y_2) y_2 = diag(I_{n−9}, ȳ), where ȳ is as in Figure 1. [...]
> Clearly, y_1 and y_2 have determinant 1. Moreover, [...] y_2^T J y_2 = J. [...]
> By direct computation, we see that the characteristic polynomial of xy is
> χ_{xy}(t) = (t + a)(t + a^{−1})(t^{n−2} − 1) [...]. In particular, tr(xy) = −(a + a^{−1}).

What is stated: the special case n = 9 (where x = x_2 = x̄(a) and y = y_2 = ȳ are exactly the two 9 × 9
matrices of Figure 1) of the following explicit claims of the paper: x^2 = I, y^3 = I, det y = 1,
x and y are isometries of the form with Gram matrix J (x^T J x = J and y^T J y = J), and
tr(xy) = −(a + a^{−1}). The full characteristic polynomial of xy, det x = 1, the membership in
Ω_9(q) (spinor norms), and the cases n = 11, 13, 17 are not stated here. The paper works over the finite
field F_q with q odd; the statement here is for every field in which 2 ≠ 0 and every a ≠ 0, which
contains that case.

Conventions: matrices are `Matrix (Fin 9) (Fin 9) F` with 0-based indices, entered row by row exactly
as printed in Figure 1; `xbar F a` is x̄(a), `ybar F` is ȳ, `J F` is the Gram matrix J for n = 9.
-/

namespace OMA.S_arxiv_2306_02390

/-- The Gram matrix J = diag(I_6, antidiag(1,1,1)) for n = 9. -/
def J (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- The matrix x̄(a) of Figure 1. -/
def xbar (F : Type) [Field F] (a : F) : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2 / a;
     0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, a / 2, 0, 0]

/-- The matrix ȳ of Figure 1. -/
def ybar (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, -2, 1, 0, -2;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1 / 2, 0, 0]

theorem main : ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ a : F, a ≠ 0 →
    xbar F a ^ 2 = 1 ∧ ybar F ^ 3 = 1 ∧ (ybar F).det = 1 ∧
    (xbar F a).transpose * J F * xbar F a = J F ∧
    (ybar F).transpose * J F * ybar F = J F ∧
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  sorry

end OMA.S_arxiv_2306_02390
