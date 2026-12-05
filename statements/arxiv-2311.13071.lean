import Mathlib

/-!
# The scaled Hermite polynomials solve the backward heat equation and ∂ₓhₙ = n hₙ₋₁

Source: https://arxiv.org/abs/2311.13071 (Martin Albert Gbúr, Tail Asymptotics of the Signature of
various stochastic processes and its connection to the Quadratic Variation, Section 2 (Main result):
equations (3), (4), (5) (TeX labels eq:3, eq:4, eq:5) and the Definition of scaled Hermite
polynomials (TeX label hermite))

> We would like to identify a sequence of polynomials h_n such that
> (∂_t + 1/2 ∂_x^2) h_n(⟨X⟩_t, X_t) = 0 (3), ∂_x h_n(⟨X⟩_t, X_t) = n h_{n−1} (4), h_n(0, 0) = 0 (5)
> [...] If we further assume that h_0(t,x) = 1, then we need h_1(t,x) = x [...]
> As it turns out, there exists a sequence of polynomials satisfying the equations (3), (4), (5):
> Definition. Scaled Hermite polynomials are defined by
> exp(α x − α^2 t/2) = ∑_{n=0}^∞ (α^n / n!) h_n(t,x).

What is stated: the scaled Hermite polynomials h_n(t, x) (given by their explicit coefficients, see
below) (a) have the generating function of the Definition, for all real α, t, x; (b) satisfy
h_0 = 1 and h_1 = x; (c) satisfy (3), (∂_t + 1/2 ∂_x^2) h_n = 0, for every n ≥ 0 at every point
(t, x) ∈ ℝ²; (d) satisfy (4), ∂_x h_n = n h_{n−1}, for every n ≥ 1 at every point; (e) satisfy (5),
h_n(0, 0) = 0, for every n ≥ 1 (for n = 0 it fails since h_0 = 1, and (4) needs n ≥ 1 for h_{n−1}
to exist). The identities are stated as identities of functions of two real variables (t, x),
which is how the paper uses them (evaluated at (⟨X⟩_t, X_t)). The paper's alternative closed form
(t/2)^{n/2} h̃_n(x/√t) is not used: it does not agree with the generating function (for n = 1 it
gives x/√2 instead of x); the generating function, conjunct (a), is what defines h_n here.

Conventions: h_n(t, x) = ∑_{0 ≤ 2k ≤ n} n!/(k! (n−2k)!) (−t/2)^k x^(n−2k), i.e. n! times the
coefficient of α^n in exp(α x) exp(−α^2 t/2) (`h`). It is written as a sum over k ∈ {0, ..., n}
with n!/(n−2k)! = `n.descFactorial (2 * k)`, which is 0 for 2k > n, so the terms with 2k > n
vanish. ∂_t and ∂_x are `deriv` of the partial functions s ↦ h n s x and z ↦ h n t z;
the second derivative ∂_x^2 is `deriv` of y ↦ `deriv` (z ↦ h n t z) y. `HasSum` is unconditional
convergence of the real series.
-/

namespace OMA.S_arxiv_2311_13071

/-- The scaled Hermite polynomial h_n(t, x) = ∑_{0 ≤ 2k ≤ n} n!/(k! (n−2k)!) (−t/2)^k x^(n−2k),
with n!/(n−2k)! written as `n.descFactorial (2 * k)` (zero when 2k > n). -/
noncomputable def h (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k * x ^ (n - 2 * k)

theorem main :
    (∀ α t x : ℝ, HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2))) ∧
    (∀ t x : ℝ, h 0 t x = 1 ∧ h 1 t x = x) ∧
    (∀ (n : ℕ) (t x : ℝ),
      deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0) ∧
    (∀ (n : ℕ) (t x : ℝ), 1 ≤ n → deriv (fun y => h n t y) x = n * h (n - 1) t x) ∧
    (∀ n : ℕ, 1 ≤ n → h n 0 0 = 0) := by
  sorry

end OMA.S_arxiv_2311_13071
