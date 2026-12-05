import Mathlib

/-!
# Change of measure between i.i.d. Bernoulli laws (Lemma CM-Bernoulli of arXiv 2310.09284, corrected)

Source: https://arxiv.org/abs/2310.09284 (Ofer Busani, Timo Seppäläinen, Evan Sorensen, Scaling limit of
multi-type invariant measures via the directed landscape, Lemma CM-Bernoulli in the subsection
"The EJS-Rains identity and exit point bounds")

> Lemma. On the space {0,1}^m, for u in (0,1), let P_u be the measure corresponding to i.i.d. Ber(u)
> random variables {X_i}_{1 ≤ i ≤ m}. For w, u in (0,1), the measures P_u and P_w are mutually absolutely
> continuous, with
>   dP_w / dP_u = exp( (log(w/(1−w)) − log(u/(1−u))) sum_{i=1}^m X_i ).

What is stated: a CORRECTED version of the lemma. As printed, the density omits the normalising factor
((1−w)/(1−u))^m: the printed function integrates under P_u to ((1−u)/(1−w))^m, which is not 1 when
m ≥ 1 and u ≠ w, so the literal formula is false (already for m = 1: at X_1 = 0 it gives density 1
instead of (1−w)/(1−u)). The statement here is the lemma with that factor restored:
  dP_w / dP_u = ((1−w)/(1−u))^m exp( (log(w/(1−w)) − log(u/(1−u))) sum_{i=1}^m X_i ),
expressed as `P m w = (P m u).withDensity (...)`, together with mutual absolute continuity.
(The paper applies the lemma inside a product of such changes of measure; the corrected constant is the
one obtained by the moment generating function verification the paper refers to.)

Conventions: {0,1} is `Bool` with `true` = 1 and `false` = 0, so {0,1}^m is `Fin m → Bool` and
sum_i X_i is the number of `true` coordinates, written as a real sum of indicators. Ber(u) is the
measure `ber u` on `Bool` with mass u at `true` and 1 − u at `false`; P_u is the product measure
`Measure.pi`. The Radon-Nikodym density statement is `MeasureTheory.Measure.withDensity` with the
real density embedded by `ENNReal.ofReal` (it is positive). log is `Real.log`.
-/

namespace OMA.S_arxiv_2310_09284

open MeasureTheory

/-- The Bernoulli(u) law on {0,1} = `Bool`: mass u at `true` (= 1) and 1 − u at `false` (= 0). -/
noncomputable def ber (u : ℝ) : Measure Bool :=
  ENNReal.ofReal u • Measure.dirac true + ENNReal.ofReal (1 - u) • Measure.dirac false

/-- P_u: the law of m i.i.d. Bernoulli(u) variables on {0,1}^m. -/
noncomputable def P (m : ℕ) (u : ℝ) : Measure (Fin m → Bool) := Measure.pi (fun _ => ber u)

/-- The corrected density ((1−w)/(1−u))^m exp((log(w/(1−w)) − log(u/(1−u))) (X_1 + ... + X_m)). -/
noncomputable def dens (m : ℕ) (u w : ℝ) (x : Fin m → Bool) : ℝ :=
  ((1 - w) / (1 - u)) ^ m *
    Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * ∑ i, (if x i then (1 : ℝ) else 0))

theorem main : ∀ (m : ℕ) (u w : ℝ), 0 < u → u < 1 → 0 < w → w < 1 →
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) ∧
    P m w ≪ P m u ∧ P m u ≪ P m w := by
  sorry

end OMA.S_arxiv_2310_09284
