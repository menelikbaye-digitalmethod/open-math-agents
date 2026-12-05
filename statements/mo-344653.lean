import Mathlib

/-!
# Brownian paths and continuous reducibility of the equivalence relations `t ~ s ↔ W_t = W_s`

Source: https://mathoverflow.net/questions/344653
Credit: @max-otc

Bjørn Kjos-Hanssen's answer considers Brownian motion `{W_t}_{t ≥ 0}` and, for each outcome `ω`,
the equivalence relation `t ~_ω s ↔ W_t(ω) = W_s(ω)` on times. He expects that almost surely these
are not continuously reducible to each other: for almost all `(ω₁, ω₂) ∈ Ω × Ω` there is no
continuous `f` with `t ~_{ω₁} s ↔ f(t) ~_{ω₂} f(s)`.

Conventions: time is `NNReal` (`t ≥ 0`). `IsBrownian P W` says that `W` is a standard Brownian
motion on the probability space `(Ω, P)`: each `W t` is measurable, `W 0 = 0` almost surely, all
paths are continuous, increments `W t - W s` (`s ≤ t`) are `N(0, t - s)`, and the increments over
any monotone finite partition are independent. "Almost all `(ω₁, ω₂)`" is with respect to the
product measure `P.prod P`. A reduction is a continuous `f : NNReal → NNReal`.
-/

namespace OMA.S_mo_344653

open MeasureTheory ProbabilityTheory

/-- `W` is a standard Brownian motion on the probability space `(Ω, P)`, indexed by `t ≥ 0`. -/
def IsBrownian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : NNReal → Ω → ℝ) : Prop :=
  (∀ t, Measurable (W t)) ∧
  (∀ᵐ ω ∂P, W 0 ω = 0) ∧
  (∀ ω, Continuous fun t => W t ω) ∧
  (∀ s t : NNReal, s ≤ t →
    P.map (fun ω => W t ω - W s ω) = gaussianReal 0 (t - s)) ∧
  (∀ (n : ℕ) (u : Fin (n + 1) → NNReal), Monotone u →
    iIndepFun (fun (i : Fin n) (ω : Ω) => W (u i.succ) ω - W (u i.castSucc) ω) P)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : NNReal → Ω → ℝ), IsBrownian P W →
      ∀ᵐ p ∂(P.prod P),
        ¬ ∃ f : NNReal → NNReal, Continuous f ∧
          ∀ t s : NNReal, (W t p.1 = W s p.1 ↔ W (f t) p.2 = W (f s) p.2) := by
  sorry

end OMA.S_mo_344653
