import Mathlib

/-! # Real-part bounds in the disk used in Lemma 2

Source: https://mathoverflow.net/questions/489980

Write L = log(log(t')) / log(t'). In the application of Lemma 2,
its center s₀ is 1 + d L + i t', its radius parameter is
r = (c₁ + d) L / α, and s' belongs to the closed disk of radius α β r
about s₀. The conclusion is the requested two-sided bound on Re(s').
The parameter conditions from the question are retained; the estimate
itself is geometric and does not require hypotheses about zeta.
-/

namespace OMA.S_mo_489980

 theorem main :
    ∀ (t' c₁ d α β r : ℝ) (s₀ s' : ℂ),
    Real.exp 1 < t' →
    0 < c₁ → 0 < d →
    0 < α → α < 1 / 2 →
    0 < β → β < 1 → d / (c₁ + d) ≤ β →
    r = (c₁ + d) / α * (Real.log (Real.log t') / Real.log t') →
    s₀.re = 1 + d * (Real.log (Real.log t') / Real.log t') →
    s₀.im = t' →
    ‖s' - s₀‖ ≤ α * β * r →
    1 - (β * c₁ - d * (1 - β)) *
        (Real.log (Real.log t') / Real.log t') ≤ s'.re ∧
    s'.re ≤ 1 + (β * c₁ + d * (1 + β)) *
        (Real.log (Real.log t') / Real.log t') := by sorry

end OMA.S_mo_489980
