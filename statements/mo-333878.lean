import Mathlib

/-!
# Orthogonality relation in L^2 implying periodicity

Source: https://mathoverflow.net/questions/333878
Credit: @xor2k

The question (MathOverflow 333878, 'Orthogonality relation in $L^2$ implying periodicity')
poses the claim:
  Let $\theta(t)$ and $\phi(t)$ be two real $C^1$ functions $[0,2\pi]\rightarrow \mathbb{R}$.
  Let us assume $\theta$ has the properties
  $$ \int_0^{2\pi} e^{i\theta(t)} dt=0. $$
  [...] I would like to prove the following claim
  If the integral
  $$ \int_0^{2\pi} e^{i(\theta(t)+\lambda\phi(t))} dt=0 $$
  for all $\lambda \in \mathbb{R}$ than $\phi$ is periodic of period $2\pi/l$ with
  $1\neq l\in\mathbb{N}$.

What is stated: the claim as posed, for all such theta and phi.

Reading choices:
* theta and phi are real functions on R of which only the values on [0, 2 pi] matter; C^1 on
  [0, 2 pi] is `ContDiffOn ℝ 1 _ (Set.Icc 0 (2 * π))` (one-sided derivatives at the ends).
  The integrals are interval integrals over [0, 2 pi] of complex exponentials.
* The hypothesis on theta (integral of exp(i theta) equal to 0) is kept, although it is the
  case lambda = 0 of the second hypothesis.
* 'periodic of period 2 pi / l' on the domain [0, 2 pi] is read in the weakest way:
  phi (t + 2 pi / l) = phi t whenever t and t + 2 pi / l both lie in [0, 2 pi]; the period
  need not be minimal. Any stronger reading (e.g. phi extends to a 2 pi / l periodic function
  on R, or minimal period) implies this one, so a disproof refutes them all.
* l ranges over the natural numbers different from 1 for which 2 pi / l is a period, i.e.
  l >= 2 (l = 0 gives no period; in Lean 2 pi / 0 = 0 would make the claim trivial, so l = 0
  is excluded explicitly).

No answer is recorded in the dump of the page (the dump ends in April 2024; later answers were
not available); nothing on the page is accepted.
Numerics: see REPORT.txt (the counterexample theta t = 2 t, phi = 0 on [0, pi],
phi = 1 - cos 4 t on [pi, 2 pi] gives max over |lambda| <= 30 of |F(lambda)| about 5e-15).
-/

namespace OMA.S_mo_333878

open Real

theorem main : ∀ θ φ : ℝ → ℝ,
    ContDiffOn ℝ 1 θ (Set.Icc 0 (2 * π)) →
    ContDiffOn ℝ 1 φ (Set.Icc 0 (2 * π)) →
    (∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * (θ t : ℂ))) = 0 →
    (∀ lam : ℝ, (∫ t in (0 : ℝ)..2 * π,
        Complex.exp (Complex.I * ((θ t : ℂ) + (lam : ℂ) * (φ t : ℂ)))) = 0) →
    ∃ l : ℕ, 2 ≤ l ∧ ∀ t : ℝ, t ∈ Set.Icc 0 (2 * π) → t + 2 * π / l ∈ Set.Icc 0 (2 * π) →
      φ (t + 2 * π / l) = φ t := by
  sorry

end OMA.S_mo_333878
