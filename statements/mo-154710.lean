import Mathlib

/-!
# Domain of the adjoint of the Laplacian

Source: https://mathoverflow.net/questions/154710
Credit: @pankajarm

What is stated: the answer to the question (is the set D = {u in L^2(Omega) : Laplace u in
L^2(Omega)} always identical to the Sobolev space H^2(Omega)?) is no. There are a domain Omega
(open and connected) in R^2 and a smooth function u on R^2 such that u is in L^2(Omega), its
Laplacian u_xx + u_yy is in L^2(Omega), and the mixed second derivative u_xy is NOT in
L^2(Omega). So u lies in D but not in H^2(Omega).
Reading choices: n = 2; a domain is an open connected subset; L^2(Omega) is MemLp with exponent 2
for Lebesgue measure restricted to Omega. Because u is smooth on the whole plane, its
distributional derivatives on Omega are its classical ones, so they are written with deriv and
iteratedDeriv in each variable; membership in H^2(Omega) requires every second order
derivative to be in L^2(Omega), so failure for u_xy gives u not in H^2(Omega).
Asks left out: the dependence on boundedness or smoothness of Omega (the witness domain in the
proof is an unbounded cusp of finite area), and the request for references.
How it is settled: refuted by the concrete example Omega = {x > 0, 0 < y < exp(-2x)},
u = y exp(x), in the proof file.
-/

namespace OMA.S_mo_154710

theorem main : ∃ (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ),
    IsOpen Ω ∧ IsConnected Ω ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict Ω) ∧
    MeasureTheory.MemLp (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2) 2 (MeasureTheory.volume.restrict Ω) ∧
    ¬ MeasureTheory.MemLp (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2) 2
        (MeasureTheory.volume.restrict Ω) := by sorry

end OMA.S_mo_154710
