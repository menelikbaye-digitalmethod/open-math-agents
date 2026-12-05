import Mathlib

/-!
# Is this parametrized semidefinite program convex?

Source: https://mathoverflow.net/questions/300154
Credit: @xor2k

The question (MathOverflow 300154) reads:
  I am considering an optimization problem of the form:
  f(s) = min_X tr(C(s)X), X >= 0, tr(A_i X) = a_i, 1 <= i <= M,
  where the minimization is over n x n Hermitian matrices X. Further, A_i for 1 <= i <= M denote
  some n x n Hermitian matrices which together with a_i in R determine linear constraints on X.
  Finally, the matrix-valued function C(s) is of the block form: C(s) = ( C_1(s) 0 ; 0 0 ),
  where the upper left block C_1(s) is of size (n_1 + 1) x (n_1 + 1) for some n_1 < n, and is
  given by:
  C_1(s) = ( I  -ic II  .  . ;  ic II  .  -i s/2 II  . ;  .  i s/2 II  .  . ;  .  .  .  s^2 ).
  Here, c in R, I_{n_1 x n_1} is the n_1 x n_1 matrix of ones and II_{n_1 x n_1} denotes the
  n_1 x n_1 identity matrix (whereas all entries indicated by . vanish).
  Can it be shown that f(s) is convex?

What is stated: the claim that f is convex for every choice of the data. The follow-up question
(which further requirements guarantee convexity) is open-ended and not stated.

Reading choices:
* The displayed C_1(s) has three block rows and columns of size n_1 and one scalar row and
  column, so its size is (3 n_1 + 1) x (3 n_1 + 1), not (n_1 + 1) x (n_1 + 1) as the text says;
  the displayed matrix is used, with 1 <= n_1 and 3 n_1 + 1 <= n. In 0-based indices: rows and
  columns 0 .. n_1 - 1 form the first block, n_1 .. 2 n_1 - 1 the second, 2 n_1 .. 3 n_1 - 1 the
  third, and 3 n_1 is the scalar entry s^2; all other entries of C(s) vanish.
* X >= 0 is `Matrix.PosSemidef` (Hermitian and positive semidefinite); the constraint
  tr(A_i X) = a_i is an equation of complex numbers with a_i real; the A_i are Hermitian.
* tr(C(s) X) is real for Hermitian C(s) and X; its real part is taken.
* f(s) is the minimum: the hypothesis says that for every real s the minimum is attained and
  equals f s (`IsLeast`). Convex means convex on the whole real line. A counterexample in which
  f is defined everywhere refutes also the reading in which f is convex where it is defined.
-/

namespace OMA.S_mo_300154

open scoped ComplexOrder

/-- The matrix C(s) of the question (with the displayed block structure), of size n x n. -/
noncomputable def Cmat (n n₁ : ℕ) (c s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i.val < n₁ ∧ j.val < n₁ then 1
    else if i.val < n₁ ∧ j.val = i.val + n₁ then -Complex.I * c
    else if j.val < n₁ ∧ i.val = j.val + n₁ then Complex.I * c
    else if n₁ ≤ i.val ∧ i.val < 2 * n₁ ∧ j.val = i.val + n₁ then -Complex.I * (s / 2)
    else if n₁ ≤ j.val ∧ j.val < 2 * n₁ ∧ i.val = j.val + n₁ then Complex.I * (s / 2)
    else if i.val = 3 * n₁ ∧ j.val = 3 * n₁ then ((s ^ 2 : ℝ) : ℂ)
    else 0

/-- The feasible set: positive semidefinite Hermitian X with tr(A_i X) = a_i for all i. -/
def Feasible {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℂ) (a : Fin M → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.PosSemidef ∧ ∀ k, (A k * X).trace = (a k : ℂ)

/-- The claim: whenever the minimum f(s) exists for every s, the function f is convex. -/
theorem main : ∀ (n₁ n M : ℕ), 1 ≤ n₁ → 3 * n₁ + 1 ≤ n →
    ∀ (c : ℝ) (A : Fin M → Matrix (Fin n) (Fin n) ℂ) (a : Fin M → ℝ),
    (∀ k, (A k).IsHermitian) →
    ∀ f : ℝ → ℝ,
    (∀ s : ℝ, IsLeast {r : ℝ | ∃ X, Feasible A a X ∧ (Cmat n n₁ c s * X).trace.re = r} (f s)) →
    ConvexOn ℝ Set.univ f := by
  sorry

end OMA.S_mo_300154
