import Mathlib

/-!
# Topology of level sets for meromorphic function

Source: https://mathoverflow.net/questions/450076
Credit: @pankajarm

What is stated: for a meromorphic function F on C the asker considers the level set
E_eps = {z : |F(z)| <= eps} and gradient lines, that is functions y(t), t >= 0, with
y'(t) = F(y(t)); the asker's F is not periodic, not a polynomial and has infinitely many zeros
and poles. The binary question posed at the end is: are there non-periodic non-polynomial
meromorphic functions for which there exists eps > 0 such that F has no unbounded gradient line
lying in E_eps? `main` answers yes, with the extra properties of the asker's own F kept: there
are entire functions g and h without common zeros (so F = g / h is meromorphic on C, with zeros
exactly the zeros of g and poles exactly the zeros of h) such that F has infinitely many zeros
and infinitely many poles, F is not a polynomial, F is not periodic, and for some eps > 0 every
gradient line of F lying in E_eps is bounded.
Reading choices: a meromorphic function on C is presented as a quotient g / h of entire
functions (`Differentiable ℂ`) without common zeros; every meromorphic function on C has this
form, and it lets poles be named without Lean's convention x / 0 = 0 entering. Not a polynomial:
no polynomial p agrees with g / h at all points where h is nonzero. Not periodic: for every
nonzero c there is a point z, with neither z nor z + c a pole, where F(z + c) differs from F(z).
A gradient line is a function y on the reals such that for every t >= 0 the point y(t) is not a
pole and y has derivative F(y(t)) at t within [0, infinity) (one sided at t = 0); it lies in
E_eps if the norm of F(y(t)) is at most eps for all t >= 0, and it is bounded if the norm of
y(t) is bounded for t >= 0.
Asks left out: the asker's broader request, namely general conditions (helpful tools) under
which E_eps has only bounded connected components for small eps, or under which gradient lines
do not percolate for the asker's own unspecified F, is not addressed; only the binary question
is.
How it is settled: proved in the proof file with F(z) = z (e^z - 1) / (e^z + 1). On the boundary
of each square max(|Re z|, |Im z|) = pi/2 + 2 pi k one has |F(z)| >= |z| / 3, so for large k the
boundary misses E_eps and a continuous path inside E_eps cannot leave the square. The argument
works for every eps > 0; the statement asks for one. For this F every E_eps is unbounded (it
contains the zeros 2 pi i k), so the example is not a function whose level sets are bounded.
-/

namespace OMA.S_mo_450076

theorem main :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧ (∀ z : ℂ, ¬ (g z = 0 ∧ h z = 0)) ∧
      {z : ℂ | g z = 0}.Infinite ∧ {z : ℂ | h z = 0}.Infinite ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, h z ≠ 0 → g z / h z = p.eval z) ∧
      (∀ c : ℂ, c ≠ 0 →
        ∃ z : ℂ, h z ≠ 0 ∧ h (z + c) ≠ 0 ∧ g (z + c) / h (z + c) ≠ g z / h z) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ y : ℝ → ℂ,
          (∀ t : ℝ, 0 ≤ t →
            h (y t) ≠ 0 ∧
            HasDerivWithinAt y (g (y t) / h (y t)) (Set.Ici 0) t ∧
            ‖g (y t) / h (y t)‖ ≤ ε) →
          ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ C := by sorry

end OMA.S_mo_450076
