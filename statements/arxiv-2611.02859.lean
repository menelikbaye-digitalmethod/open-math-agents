import Mathlib

/-!
# The time-change ODE has only the zero solution when s ≥ 1/2 (Osgood step, arXiv 2611.02859)

Source: https://arxiv.org/abs/2611.02859 (Houssine El Jeddaoui, McKean--Vlasov flights without moments:
well-posedness, ..., the Remark following Proposition prop:counter in the section on law-dependent jumps)

> The proof rests on a classical fact: the equation S' = g(S), S_0 = 0, has a solution other than S ≡ 0
> if and only if int_0^{1/2} du / g(u) < infinity, that is, if g is large enough near 0. [...]
> For s ≥ 1/2 it fails, because g is too small near 0:
> - if s > 1/2, then E|L_1| < infinity and m(v) ≤ v^{1/alpha} E|L_1|, hence g(v) ≤ (E|L_1|)^alpha v;
> - if s = 1/2, the tail bound P(|L_1| > u) ≤ C/u gives m(v) ≤ C' v log(1/v) for small v, and here g = m.
> In both cases the integral diverges, so S ≡ 0 is the only solution and the construction gives nothing.

(In the proof of the proposition the equation is used in its integral form S_t = int_0^t g(S_r) dr.)

What is stated: the deterministic ODE step of this remark, with the two bounds on g obtained in the remark
taken as hypotheses (the stable-process estimates that produce these bounds are not formalized). If g is
continuous on [0, infinity) and either g(v) ≤ M v for all v ≥ 0 (the case s > 1/2), or
g(v) ≤ C v log(1/v) for all sufficiently small v > 0 (the case s = 1/2), then every continuous
S : [0, infinity) -> [0, infinity) with S_t = int_0^t g(S_r) dr for all t ≥ 0 is identically zero.
Only the upper bound on g is needed, so g ≥ 0 and g(0) = 0 (true in the paper) are not assumed.

Conventions: g and S are functions ℝ → ℝ of which only the restrictions to [0, infinity) = `Set.Ici 0`
are used; the integral is the interval integral with respect to Lebesgue measure; `Real.log` is the
natural logarithm; "for small v" is "for 0 < v ≤ v₀" with some v₀ > 0.
-/

namespace OMA.S_arxiv_2611_02859

theorem main : ∀ (g S : ℝ → ℝ),
    ContinuousOn g (Set.Ici 0) →
    ((∃ M : ℝ, ∀ v, 0 ≤ v → g v ≤ M * v) ∨
      (∃ C v₀ : ℝ, 0 < v₀ ∧ ∀ v, 0 < v → v ≤ v₀ → g v ≤ C * v * Real.log (1 / v))) →
    ContinuousOn S (Set.Ici 0) →
    (∀ t, 0 ≤ t → 0 ≤ S t) →
    (∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r)) →
    ∀ t, 0 ≤ t → S t = 0 := by
  sorry

end OMA.S_arxiv_2611_02859
