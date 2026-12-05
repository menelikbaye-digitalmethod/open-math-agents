import Mathlib

/-!
# Number of breakpoints in parametric maximum flow problems with bounded degree

Source: https://mathoverflow.net/questions/76075
-- Credit: @max-otc

The parametric maximum flow problem is
  f(λ) = min_{x ∈ {0,1}^n} ( ∑_i (a_i + b_i λ) x_i + ∑_{i,j} c_{ij} x_i x_j ),
where the c_{ij} are negative. f is piecewise affine, and in general the number of its
breakpoints can be exponential in n. The question asks: if for every i the number of
c_{ij} ≠ 0 is at most K, can one prove that the number of breakpoints of f is polynomially
bounded, e.g. less than p(n) 2^K?

Claim stated here (the affirmative answer, in the form given in the question): there is a
polynomial p such that for all n, K and all such coefficients a, b, c, the number of
breakpoints of f is less than p(n) 2^K.

Conventions:
* a, b, c are real. Since sparsity forces some c_{ij} to vanish, the sign condition
  "c_{ij} < 0" applies to the nonzero coefficients, i.e. c_{ij} ≤ 0 for all i, j.
* The sum over i, j runs over all ordered pairs.
* The sparsity condition limits the connections between variables: for every i, there are at
  most K indices j with c_{ij} ≠ 0 or c_{ji} ≠ 0. For symmetric c this is exactly
  "the number of j with c_{ij} ≠ 0 is at most K".
* The breakpoints of the piecewise affine function f : ℝ → ℝ are the points at which f is
  not differentiable. They are counted with `Set.encard`.
* p has natural number coefficients. It is chosen independently of n, K, a, b and c.
-/

namespace OMA.S_mo_76075

/-- The objective ∑_i (a_i + b_i t) x_i + ∑_{i,j} c_{ij} x_i x_j at a 0/1 vector x,
where `true` stands for 1 and `false` for 0. -/
noncomputable def objective {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (x : Fin n → Bool) (t : ℝ) : ℝ :=
  (∑ i, (a i + b i * t) * (if x i then 1 else 0)) +
    ∑ i, ∑ j, c i j * (if x i then 1 else 0) * (if x j then 1 else 0)

/-- f(t): the minimum of the objective over all x ∈ {0,1}^n. -/
noncomputable def f {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun x : Fin n → Bool => objective a b c x t)

/-- The breakpoints of f: the points where f is not differentiable. -/
def breakpoints {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ) : Set ℝ :=
  {t : ℝ | ¬ DifferentiableAt ℝ (f a b c) t}

theorem main :
    ∃ p : Polynomial ℕ, ∀ (n K : ℕ) (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ),
      (∀ i j, c i j ≤ 0) →
      (∀ i, {j : Fin n | c i j ≠ 0 ∨ c j i ≠ 0}.ncard ≤ K) →
      (breakpoints a b c).encard < ((p.eval n * 2 ^ K : ℕ) : ℕ∞) := by
  sorry

end OMA.S_mo_76075
