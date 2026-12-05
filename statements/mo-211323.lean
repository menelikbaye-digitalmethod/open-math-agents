import Mathlib

/-!
# Is a parametric integer linear program eventually quasi-polynomial?

Source: https://mathoverflow.net/questions/211323
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Bobby Shen). Let `A` be an `m × n` matrix and `b` an `m`-vector whose entries are
univariate polynomials with integer coefficients, and let `P_i, Q_i` (`i = 1, ..., n`) be univariate
integer polynomials with positive leading coefficients. For a positive integer `t`, let `f(t)` be the
maximum of `∑ Q_i(t) x_i` over integer vectors `x` with `0 ≤ x_i ≤ P_i(t)` and `A(t) x ≤ b(t)`, or `0`
if no integer vector satisfies the constraints. Is `f` eventually a quasi-polynomial: are there
positive integers `m, N` and real polynomials `R_0, ..., R_{m-1}` with `f(t) = R_{t mod m}(t)` for all
integers `t > N`? An answer points to Woods, Goodrick and Bogart (parametric Presburger arithmetic,
Discrete Analysis 2017), which implies that the answer is yes.

Conventions.
* Polynomials are `Polynomial ℤ`, evaluated at the integer `t`.
* The feasible set is finite (each `x_i` lies in `[0, P_i(t)]`), so the maximum is the `sSup` of the
  finite set of objective values in `ℤ`; Mathlib's `sSup ∅ = 0` on `ℤ` gives the value `0` when no
  point is feasible, as in the question.
* `t` ranges over positive integers; eventual quasi-polynomiality only concerns large `t`.
* The period is called `p` below, to keep `m` for the number of constraints. The polynomials
  `R_0, ..., R_{p-1}` are given as a function `R : ℕ → ℝ[X]` of which only the values at the
  residues `0, ..., p - 1` are used, which is equivalent.
-/

namespace OMA.S_mo_211323

open Polynomial

/-- The value `f(t)` of the parametric integer linear program at the parameter `t`. -/
noncomputable def f {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m → ℤ[X])
    (P Q : Fin n → ℤ[X]) (t : ℤ) : ℤ :=
  sSup {v : ℤ | ∃ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ (P i).eval t) ∧
    (∀ j, ∑ i, (A j i).eval t * x i ≤ (b j).eval t) ∧ v = ∑ i, (Q i).eval t * x i}

/-- `g` is eventually a quasi-polynomial on the positive integers. -/
def EventuallyQuasiPolynomial (g : ℤ → ℤ) : Prop :=
  ∃ (p : ℕ) (_ : 0 < p) (N : ℤ) (R : ℕ → ℝ[X]), ∀ t : ℤ, N < t → 0 < t →
    (g t : ℝ) = (R (t % p).toNat).eval (t : ℝ)

/-- The optimal value of a parametric integer linear program (with positive leading coefficients
for the bounds `P_i` and the objective coefficients `Q_i`) is eventually a quasi-polynomial. -/
theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m → ℤ[X])
    (P Q : Fin n → ℤ[X]), (∀ i, 0 < (P i).leadingCoeff) → (∀ i, 0 < (Q i).leadingCoeff) →
    EventuallyQuasiPolynomial (f A b P Q) := by
  sorry

end OMA.S_mo_211323
