import Mathlib

/-!
# Positively invariant with respect to nonlinear dynamics

Source: https://mathoverflow.net/questions/278734
Credit: @xor2k

The question (MathOverflow 278734) reads, with the formulas in the TeX of the source:
  I have the set of nonlinear differential equations describing a system I modeled for my
  research (spread of epidemics or information for instance):
    \dot{p}(t) = \gamma r(t) - u(t) p(t)
    \dot{q}(t) = u(t) p(t) - \delta q(t)
    \dot{r}(t) = \delta q(t) - \gamma r(t)
  Since \dot{p}+\dot{q}+\dot{r}=0, I only consider the last two equations:
    \dot{q}(t) = u(t)(1-q(t)-r(t)) - \delta q(t)
    \dot{r}(t) = \delta q(t) - \gamma r(t)
  with input u(t) \in \{u : u is Lebesgue integrable, 0 \leq u(t) \leq u_{\max}\} and the set
  \Omega = \{(q,r) \vert 0 \leq q, r \leq 1, q+r \leq 1\}
  My goal is to show that \Omega is positively invariant with respect to the nonlinear dynamical
  system expressed above, i.e., a solution starting from any initial condition (q,r) \in \Omega
  remains confined to \Omega.
  Edit: p(t), q(t), and r(t) represent probabilites that sum up to 1: p(t)+q(t)+r(t)=1.

What is stated: the goal of the post, the positive invariance of Omega. `main` says: if (q, r)
solves the two-equation system on a time interval [0, T] for an input u with
0 <= u(t) <= u_max, and (q(0), r(0)) lies in Omega, then (q(t), r(t)) lies in Omega for every t
in [0, T]. The post asks nothing else. Existence of solutions is not asked and not stated.

Reading choices.
1. Signs of the constants. The post gives no condition on delta and gamma. They are the
   transition rates of the compartment model (from q to r and from r to p), and they are taken
   nonnegative: `0 ≤ δ` and `0 ≤ γ` (zero is allowed, so the theorem covers positive rates). This
   hypothesis is added by the formalizer and it cannot be dropped: for delta < 0 the solution
   from (q, r) = (1/2, 0) has r' = delta / 2 < 0 at time 0 and leaves Omega at once, and for
   gamma < 0 the solution from (q, r) = (1/2, 1/2) has (q + r)' = - gamma / 2 > 0 at time 0 and
   leaves Omega at once (both for every input). No condition on u_max is needed.
2. Solution. The input is only integrable, not continuous, so the equations cannot be required
   at every time. A solution is taken in the usual sense for such inputs (Caratheodory): q and r
   are absolutely continuous on [0, T] (`AbsolutelyContinuousOnInterval`) and each equation holds
   at almost every time t of (0, T) (`∀ᵐ t, t ∈ Set.Ioo 0 T → HasDerivAt ...`, Lebesgue measure).
   A classical solution, differentiable with both equations at every time of [0, T], is of this
   kind: its derivatives are bounded on [0, T], so q and r are Lipschitz there.
3. Input. u is any real function with 0 <= u(t) <= u_max at every t. The integrability of u is
   not assumed, because the conclusion does not need it; all Lebesgue integrable inputs of the
   post, and all measurable ones, are covered. An input that satisfies the bounds only almost
   everywhere is covered as well, after changing it on a null set, which does not change the
   hypotheses on q and r.
4. Time. The solution lives on [0, T] with T arbitrary, and the conclusion is for all t in
   [0, T]. A solution on [0, infinity) or on [0, T') restricts to every [0, T] inside, so those
   cases follow. For T < 0 the conclusion is empty.
5. Omega is copied from the post: 0 <= q <= 1, 0 <= r <= 1, q + r <= 1.
6. The two-equation system is stated, the one the post says it considers; p is 1 - q - r.

Where it stands: the page had no answers in the public data dump of April 2024 (later edits and
answers were not seen). A numerical test (300 random runs with random nonnegative delta, gamma,
random u_max, piecewise constant inputs switching at random times, starting points in Omega
including boundary points) kept p, q, r nonnegative; with delta = -1 or gamma = -1 the runs left
Omega.
-/

namespace OMA.S_mo_278734

/-- The set `Ω = {(q, r) | 0 ≤ q, r ≤ 1, q + r ≤ 1}` of the question. -/
def Omega : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 ∧ x.1 + x.2 ≤ 1}

/-- `Ω` is positively invariant: an absolutely continuous solution `(q, r)` on `[0, T]` of
`q' = u (1 - q - r) - δ q`, `r' = δ q - γ r` (almost everywhere), with `0 ≤ u ≤ umax` and
`δ, γ ≥ 0`, that starts in `Ω` stays in `Ω`. -/
theorem main : ∀ (δ γ umax T : ℝ) (u q r : ℝ → ℝ), 0 ≤ δ → 0 ≤ γ →
    (∀ t, 0 ≤ u t ∧ u t ≤ umax) →
    AbsolutelyContinuousOnInterval q 0 T → AbsolutelyContinuousOnInterval r 0 T →
    (∀ᵐ t, t ∈ Set.Ioo 0 T → HasDerivAt q (u t * (1 - q t - r t) - δ * q t) t) →
    (∀ᵐ t, t ∈ Set.Ioo 0 T → HasDerivAt r (δ * q t - γ * r t) t) →
    (q 0, r 0) ∈ Omega →
    ∀ t ∈ Set.Icc 0 T, (q t, r t) ∈ Omega := by
  sorry

end OMA.S_mo_278734
