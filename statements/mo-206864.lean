import Mathlib

/-!
# Uniformly continuity over Nemytskii functional in $D^{1,2}(\mathbb{R}^N)$

Source: https://mathoverflow.net/questions/206864
Credit: @pankajarm

What is stated: the answer to the main question is no. For every dimension N at least 3 there is a
Caratheodory function F on R^N x R (continuous in t for every x, Borel measurable in x for every t)
with |F(x,t)| <= |t|^(2*), where 2* = 2N/(N-2), and two sequences u_k, v_k of smooth compactly
supported functions on R^N (elements of D^{1,2}(R^N)) such that: the D^{1,2} norms (the L^2 norms
of the gradients) of all u_k and v_k are bounded by one constant, the D^{1,2} norm of u_k - v_k
tends to 0, and yet |G(u_k) - G(v_k)| stays above a fixed positive epsilon, where
G(u) = integral over R^N of F(x,u(x)) dx. So G is not uniformly continuous on a bounded subset of
D^{1,2}(R^N).
Reading choices: R^N is EuclideanSpace R (Fin N) with Lebesgue measure; N >= 3 because the critical
exponent 2* = 2N/(N-2) needs it; the constant C in the growth bound is 1, exactly as displayed in the
question. The D^{1,2} norm is the L^2 norm of the gradient, written with the operator norm of the
Frechet derivative (equal to the Euclidean length of the gradient), and the statement uses squared
norms: the integral of |grad u|^2. Failure of uniform continuity on a bounded set is stated in
the equivalent sequence form. Test functions are smooth with compact support, which lie in
D^{1,2}, so the failure holds in D^{1,2} itself. Integrability of F(x,u(x)) is asserted
explicitly so that the Bochner integrals are the genuine values of G.
Asks left out: the follow-up (which extra assumptions on F make G uniformly continuous on bounded
sets) and the request for literature.
How it is settled: refuted by an explicit example in the proof file,
F(x,t) = |t|^(2*) min(1, max(0, (|x|+1)(t-1))), u_k a unit bump translated to distance k+1 and
v_k = (1 + 1/(k+1)) u_k.
-/

namespace OMA.S_mo_206864

open MeasureTheory Filter Topology

theorem main : ∀ N : ℕ, 3 ≤ N →
    ∃ F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      (∀ x, Continuous (F x)) ∧ (∀ t, Measurable fun x => F x t) ∧
      (∀ x t, |F x t| ≤ |t| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))) ∧
      ∃ u v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) ∧ HasCompactSupport (u k) ∧
          ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k)) ∧
        (∀ k, Integrable (fun x => F x (u k x)) ∧ Integrable (fun x => F x (v k x))) ∧
        (∃ R : ℝ, ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ≤ R ∧ ∫ x, ‖fderiv ℝ (v k) x‖ ^ 2 ≤ R) ∧
        Tendsto (fun k => ∫ x, ‖fderiv ℝ (fun y => u k y - v k y) x‖ ^ 2) atTop (𝓝 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ |(∫ x, F x (u k x)) - ∫ x, F x (v k x)| := by sorry

end OMA.S_mo_206864
