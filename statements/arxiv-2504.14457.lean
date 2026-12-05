import Mathlib

/-!
# Time integrals behind the variance of Dobrić–Ojeda and fractional noise

Source: https://arxiv.org/abs/2504.14457 (Ruxiao Qian, Intermittency for the stochastic heat and
wave equations with generalized fractional noise (PhD thesis); Chapter 1, the remark comparing
the variance of the Dobrić–Ojeda noise with that of the standard fractional noise, label
covariancedoesnotmatter)

> E[W(φ)²] = ∫_0^t ∫_0^t ∫_A ∫_A s^{H−1/2} r^{H−1/2} δ_0(s−r) f(y−z) dy dz ds dr
>   = ∫_0^t ds s^{2H−1} ∫_A ∫_A dy dz f(y−z) = C(A) t^{2H}/(2H),
> [...] For the standard fractional noise, we have [...]
> E[W(φ)²] = ∫_0^t ∫_0^t ∫_A ∫_A |s−r|^{2H−2} f(y−z) dy dz ds dr
>   = 2 ∫_0^t ds ∫_s^t (r−s)^{2H−2} dr ∫_A ∫_A f(y−z) dy dz = C(A) t^{2H}/(H(2H−1)).

What is stated: the time integrals of this remark, which give the common order t^{2H} of both
variances. (1) For the Dobrić–Ojeda noise (0 < H < 1): ∫_0^t s^{2H−1} ds = t^{2H}/(2H).
(2) For the standard fractional noise (1/2 < H < 1): for every s ∈ [0, t] the singular kernel
r ↦ |s − r|^{2H−2} is integrable on [0, t], and
∫_0^t ∫_0^t |s − r|^{2H−2} dr ds = 2 ∫_0^t ∫_s^t (r − s)^{2H−2} dr ds = t^{2H}/(H(2H − 1)).
The spatial factor C(A) = ∫_A ∫_A f(y − z) dy dz, which factors out of both computations, and the
identification of E[W(φ)²] with these integrals (via the inner products defining the noises) are
not stated here.

Conventions: t > 0; the integrals ∫_a^b are Mathlib interval integrals `∫ x in a..b` with respect
to Lebesgue measure, iterated as in the source; powers with real exponents are `Real.rpow`;
"integrable on [0, t]" is `IntervalIntegrable … volume 0 t`. The range 0 < H < 1 for the
Dobrić–Ojeda noise and 1/2 < H < 1 for the standard fractional noise is the thesis's.
-/

namespace OMA.S_arxiv_2504_14457

theorem main :
    (∀ H t : ℝ, 0 < H → H < 1 → 0 < t →
      ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) = t ^ (2 * H) / (2 * H)) ∧
    (∀ H t : ℝ, 1 / 2 < H → H < 1 → 0 < t →
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t) ∧
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2)) =
        2 * ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) ∧
      2 * (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2)) =
        t ^ (2 * H) / (H * (2 * H - 1))) := by
  sorry

end OMA.S_arxiv_2504_14457
