import Mathlib

/-!
# Does there exist a global solution in L^2 for reaction diffusion equation with focusing nonlinearity?

Source: https://mathoverflow.net/questions/59690
Credit: @pankajarm

What is stated: the post ends with the question whether the asker's conclusion is correct. The
conclusion (the L^2 norm of the solution of u_t - Laplace u = kappa |u|^(4/N) u stays bounded
for every initial datum once kappa is small) is derived from one inequality, quoted as
the Lieb-Thirring inequality: the integral of |u|^(2 + 4/N) over R^N is at most
C times the integral of |grad u|^2, with a constant C not depending on u. The theorem says
that this inequality is false in every dimension N ≥ 1: there is no constant C for which it
holds, not even for all smooth compactly supported u. So the argument given in the post is
not correct as it stands.
Reading choices: R^N is EuclideanSpace ℝ (Fin N), integrals are with respect to Lebesgue
measure, |grad u (x)| is the operator norm of the Frechet derivative fderiv ℝ u x (equal to
the Euclidean norm of the gradient), the exponent 2 + 4/N is a real power (Real.rpow) of
|u x|, and smooth means ContDiff of order infinity (the element top of ℕ∞). N = 0 is
excluded.
Asks left out: whether the L^2 norm itself blows up in finite time for large data (the
dynamical question) is not stated; only the step on which the asker's conclusion rests is
settled. The true inequality (Gagliardo-Nirenberg) has the extra factor (L^2 norm)^(4/N).
How it is settled: refuted by scaling; replacing a fixed bump function u by t u multiplies
the left side by t^(2 + 4/N) and the right side by t^2.
-/

namespace OMA.S_mo_59690

theorem main : ∀ (N : ℕ), 1 ≤ N →
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u →
          ∫ x, |u x| ^ (2 + 4 / (N : ℝ)) ≤ C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by sorry

end OMA.S_mo_59690
