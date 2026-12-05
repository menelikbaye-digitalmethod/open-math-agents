import Mathlib

/-!
# Missing mass estimate
Source: https://mathoverflow.net/questions/60418

Setting of the source: `S` is a finite set with a probability distribution `P`. After `i` iid
samples from `S` under `P`, the 'missing mass' `m_i` is the total mass under `P` of all the points
that were not observed among the `i` samples. The source says the uniform distribution should be
extremal, notes that it maximizes the expectation of `m_i`, and then asks the precise question
stated here: 'Perhaps the uniform distribution maximizes `m_i` in the stochastic-dominance sense?'

What is stated: for every finite set `S`, every probability distribution `P` on `S`
(`P s ≥ 0`, total mass `1`), every number of samples `i` and every real threshold `t`,
`Prob_P (m_i > t) ≤ Prob_U (m_i > t)`, where `U` is the uniform distribution on `S`. This is the
standard (first-order) meaning of 'the missing mass under the uniform distribution stochastically
dominates the missing mass under `P`'.

Encoding (everything is a finite sum, no measure theory is needed): a sample is a function
`ω : Fin i → S`; its probability is `∏ j, P (ω j)`; its missing mass is
`∑ s, if ∀ j, ω j ≠ s then P s else 0`; and `Prob_P (m_i > t)` is the sum of the probabilities of
the samples whose missing mass exceeds `t`. For the uniform distribution `P s` is replaced
by `1 / |S|` in all three places. (`S` is automatically nonempty because the total mass is `1`.)

What is left out: the request for a literature pointer, and the unspecified weaker senses in
which the uniform distribution might be 'extremal' or 'worst-case'.

Sanity check: `S = {a, b}`, `P a = 9/10`, `P b = 1/10`, one sample, `t = 1/2`. Under `P` the
sample is `b` with probability `1/10`, and then the missing mass is `9/10 > 1/2`. Under the
uniform distribution the missing mass after one sample is always exactly `1/2`, so the event
has probability `0`. Hence `1/10 ≤ 0` would be required, and the expected answer is no.
(The expectation claim of the source is consistent with this encoding: for one sample the
expected missing mass is `1 - ∑ s, (P s)^2`, which is largest for the uniform distribution.)
-/

namespace OMA.S_mo_60418

theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (P : S → ℝ),
      (∀ s, 0 ≤ P s) → ∑ s, P s = 1 → ∀ (i : ℕ) (t : ℝ),
        (∑ ω : Fin i → S,
          (if t < (∑ s : S, (if ∀ j, ω j ≠ s then P s else 0))
            then (∏ j : Fin i, P (ω j)) else 0)) ≤
        (∑ ω : Fin i → S,
          (if t < (∑ s : S, (if ∀ j, ω j ≠ s then (1 : ℝ) / (Fintype.card S : ℝ) else 0))
            then (∏ _j : Fin i, (1 : ℝ) / (Fintype.card S : ℝ)) else 0)) := by
  sorry

end OMA.S_mo_60418
