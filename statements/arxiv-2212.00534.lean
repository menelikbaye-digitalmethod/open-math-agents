import Mathlib

/-!
# Crossings of `1/2` by a simple random walk bridge (Lemma 6.4)

Source: arXiv:2212.00534, Jacopo Borga, Ewain Gwynne and Minjae Park, "On the geometry of uniform
meandric systems", Lemma 6.4 (`lem-walk-estimate`, Section 6 "Proofs for the UIHPMS").

This file formalizes a PROVEN result of the paper (the two-sided estimate of Lemma 6.4), not the
catalogue's open conjecture. The catalogue sentence is: "Based on physics heuristics and numerical
evidence, we conjecture that the scaling limit of this decorated random planar map is given by an
independent triple consisting of a Liouville quantum gravity (LQG) sphere with parameter γ=√2, a
Schramm-Loewner evolution (SLE) curve with parameter κ=8, and a conformal loop ensemble (CLE) with
parameter κ=6."

Lemma 6.4 (verbatim). "For a simple random walk X on ℤ with X_0 = 0, recall that ℓ^X_n denotes the
number of times that X crosses 1/2 during the time interval [0, n]. For n, k > 0, we have
  2^{2k-1} binom(2n-2k, n) / binom(2n, n) ≤ P[ℓ^X_{2n} ≥ 2k | X_{2n} = 0] ≤ 2^k binom(2n-k, n) / binom(2n, n).
As a particular consequence, for each ε > 0 and each integer n > 0,
  C_1 ≤ P[ℓ^X_{2n} ≥ ε√n | X_{2n} = 0] ≤ C_2 and C_1 ≤ P[ℓ^X_{2n} ≥ ε√n | (X_{2n-1}, X_{2n}) = (1, 0)] ≤ C_2,
for constants C_1, C_2 ∈ (0, 1) only depending on ε."

The definition being recalled (Section 6.1, verbatim): "ℓ^X_n denotes the number of times that X
crosses 1/2 during the time interval [0, n], for all n ≥ 0."

Scope: `main` is the displayed two-sided estimate, for all `n, k > 0` (including `k > n`, where the
binomial coefficients vanish). The "particular consequence" is not formalized: it is a corollary of
the estimate, and read literally it fails for small `n` (for `n = 1` and `ε > 2` the probability is
`0`, so no `C_1 > 0` works).

Translation choices:
* The first `2n` steps of the walk are `s : Fin (2n) → Bool` (`true` = step `+1`, `false` = step
  `-1`); under the simple random walk all `2^{2n}` step sequences are equally likely, and the
  position at time `t ≤ 2n` is `walkPos s t = ∑_{i < t} (±1)`.
* `X` crosses `1/2` between times `t` and `t + 1` iff `{X_t, X_{t+1}} = {0, 1}`; `crossings s` counts
  the `t ∈ {0, ..., 2n-1}` where this happens, i.e. the crossings during `[0, 2n]`.
* Conditioning on `{X_{2n} = 0}` under the uniform law of the steps:
  `P[ℓ_{2n} ≥ 2k | X_{2n} = 0] = #{s : X_{2n} = 0, ℓ_{2n} ≥ 2k} / #{s : X_{2n} = 0}` (and the
  denominator equals `binom(2n, n)`). Both sides are computed in `ℚ`.
-/

namespace OMA.S_arxiv_2212_00534

/-- Position at time `t` of the walk with steps `s` (`true` = `+1`, `false` = `-1`). -/
def walkPos {m : ℕ} (s : Fin m → Bool) (t : ℕ) : ℤ :=
  ∑ i : Fin m, if i.val < t then (if s i then 1 else -1) else 0

/-- Number of times the walk crosses `1/2` during `[0, m]`. -/
def crossings {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ((Finset.range m).filter fun t =>
    (walkPos s t = 0 ∧ walkPos s (t + 1) = 1) ∨ (walkPos s t = 1 ∧ walkPos s (t + 1) = 0)).card

/-- `P[ℓ_{2n} ≥ 2k | X_{2n} = 0]` for simple random walk. -/
def condProb (n k : ℕ) : ℚ :=
  ((Finset.univ.filter fun s : Fin (2 * n) → Bool =>
      walkPos s (2 * n) = 0 ∧ 2 * k ≤ crossings s).card : ℚ) /
    ((Finset.univ.filter fun s : Fin (2 * n) → Bool => walkPos s (2 * n) = 0).card : ℚ)

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    (2 : ℚ) ^ (2 * k - 1) * ((2 * n - 2 * k).choose n : ℚ) / ((2 * n).choose n : ℚ) ≤
        condProb n k ∧
      condProb n k ≤ (2 : ℚ) ^ k * ((2 * n - k).choose n : ℚ) / ((2 * n).choose n : ℚ) := by
  sorry

end OMA.S_arxiv_2212_00534
