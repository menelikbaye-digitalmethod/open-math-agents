import Mathlib

/-!
# Certain ruin for a discrete risk process with infinite-mean Pareto claims

Source: https://mathoverflow.net/questions/401749 (14 August 2021)
Credit: @tyluh

The setting of the question. `R_n = u + c n − (V_1 + … + V_n)` for `n = 1, 2, …`, where `u ≥ 0` is the
initial reserve, `c > 0` the premium per period, and the claims `V_j` are independent and identically
distributed with density `f(v) = (1 − q) δ(v − v_D) + q θ(v − v_P) (√v_P / 2) v^(−3/2)`: with probability
`1 − q` the claim equals `v_D`, and with probability `q` it is drawn from the Pareto distribution with
scale `v_P` and shape `1/2`, which has infinite mean. Ruin occurs when `R_n < 0`.

The post asks several things. This statement formalizes ONE of its numbered questions, quoted exactly:
"Is it actually true that the infinite-time ruin probability is 1? How would one prove it?"
(the asker writes "I don't have a proof, but I am fairly certain that this probability is ψ(u) = 1 … no
matter what values u and c have"). The other questions of the post (the conjecture about the running
average before ruin, the value of μ_V, the size of the ruin time) are NOT addressed here.
The question has no answer on MathOverflow (checked 29 November 2026).

Prior work (the fact is known; what is new is only the machine-checked statement and proof):
* Denisov, Foss, Korshunov, "Tail asymptotics for the supremum of a random walk when the mean is not
  finite", Queueing Systems 46 (2004) 15-33, arXiv:1303.4715, for a random walk with steps ξ and supremum M:
  "In the present paper, we consider mainly the case where the ξ's have infinite mean. In this case, we
  should assume Eξ− = ∞, otherwise M = ∞." Here the step is `V − c`: its positive part has infinite mean
  and its negative part is bounded by `c`, so that remark gives `M = ∞` almost surely, which is ruin with
  probability 1 for every `u`. (They refer to Feller, vol. 2, ch. XII, and Erickson 1973 for the criterion.)
* Kortschak, Loisel, Ribereau, "Ruin problems with worsening risks or with infinite mean claims",
  Stochastic Models 31 (2015) 119-152, HAL hal-00735843, introduction, for Poisson arrivals: "When α < 1,
  the ruin probability is always 1 if one uses a constant premium income rate." (cited by the asker).
Not opened: the four Google Books previews linked in the post.

Modelling choices:
* The claims are `V 1, V 2, …` (`V 0` is unused and is included in the i.i.d. assumption, which is harmless).
* The common law is written as the measure `(1 − q) δ_{v_D} + q · Pareto(v_P, 1/2)`, using Mathlib's
  `paretoMeasure` (density `r t^r x^(−(r+1))` for `x ≥ t`, here `t = v_P`, `r = 1/2`, which is the density in
  the question).
* The premium `c` is an arbitrary positive number (the question writes `c = (η + 1) μ_V` with `η, μ_V > 0`).
* `0 < q < 1`; the question takes `q` small.
-/

namespace OMA.S_mo_401749

open MeasureTheory ProbabilityTheory

/-- **MathOverflow 401749, question 4.** With infinite-mean Pareto claims, ruin occurs with probability 1,
whatever the initial reserve and the premium. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V : ℕ → Ω → ℝ) (q vD vP u c : ℝ),
      0 < q → q < 1 → 0 < vD → 0 < vP → 0 ≤ u → 0 < c →
      (∀ j, Measurable (V j)) → iIndepFun V P →
      (∀ j, P.map (V j) = ENNReal.ofReal (1 - q) • Measure.dirac vD
          + ENNReal.ofReal q • paretoMeasure vP (1 / 2)) →
      P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} = 1 := by
  sorry

end OMA.S_mo_401749
