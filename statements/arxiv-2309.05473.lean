import Mathlib

/-!
# Asymptotics of the quantum period of weighted projective space

Source: https://arxiv.org/abs/2309.05473, Theorem 8, equivalently Theorem 5 (Tom Coates,
Alexander M. Kasprzyk and Sara Veneziale, Machine learning the dimension of a Fano variety)

Let X = P(a_1, ..., a_N) be a weighted projective space with positive integer weights, so that
dim X = N - 1, and let a = a_1 + ... + a_N. By the closed formula (4) of the paper, the
regularized quantum period of X is the series of (ak)! / ((a_1 k)! ... (a_N k)!) t^(ak) over
k = 0, 1, 2, ..., so its coefficient c_d of t^d is zero unless a divides d, and
c_(ka) = (ka)! / ((a_1 k)! ... (a_N k)!). Theorem 8 says that c_d = 0 unless a divides d, and
that log c_(ka) is asymptotic, as k tends to infinity, to

  ka [log a - (1/a) sum_i a_i log a_i] - (dim X / 2) log(ka) + ((1 + dim X) / 2) log a
    - (dim X / 2) log(2 pi) - (1/2) sum_i log a_i.

Modelling notes.
* The coefficients c_d are defined directly from formula (4) (coefficient extraction of that
  series), not via Gromov-Witten invariants.
* The paper writes the symbol ~ without defining it. Since the right-hand side carries constant
  and logarithmic correction terms, it is read additively: the difference between log c_(ka) and
  the right-hand side tends to 0 as k tends to infinity. This is the reading under which the
  lower-order terms are meaningful, and it implies the ratio of the two sides tends to 1.
* The paper assumes the weights are well formed (any N - 1 of them are coprime); the formula
  does not use this, and it is not assumed here. We require N at least 1 and all weights positive.
-/

namespace OMA.S_arxiv_2309_05473

open Real Filter Topology

/-- The coefficient `c_d` of `t ^ d` in the regularized quantum period (formula (4) of the paper)
of the weighted projective space with weights `w : Fin N → ℕ`: with `a = ∑ i, w i`, it is
`(d)! / ∏ i, (w i * (d / a))!` when `a ∣ d`, and `0` otherwise. -/
noncomputable def c {N : ℕ} (w : Fin N → ℕ) (d : ℕ) : ℝ :=
  if (∑ i, w i) ∣ d then
    (d.factorial : ℝ) / ∏ i, ((w i * (d / ∑ j, w j)).factorial : ℝ)
  else 0

/-- The right-hand side of Theorem 8 of the paper, as a function of `k`, where `a = ∑ i, w i` and
`dim X = N - 1`. -/
noncomputable def rhs {N : ℕ} (w : Fin N → ℕ) (k : ℕ) : ℝ :=
  let a : ℝ := ∑ i, (w i : ℝ)
  let dimX : ℝ := (N : ℝ) - 1
  k * a * (log a - (1 / a) * ∑ i, (w i : ℝ) * log (w i)) - dimX / 2 * log (k * a)
    + (1 + dimX) / 2 * log a - dimX / 2 * log (2 * π) - 1 / 2 * ∑ i, log (w i : ℝ)

/-- Theorem 8 of arXiv:2309.05473: `c_d = 0` unless `a ∣ d`, and
`log c_(ka) - rhs k → 0` as `k → ∞`. -/
theorem main : ∀ (N : ℕ) (w : Fin N → ℕ), 0 < N → (∀ i, 0 < w i) →
    (∀ d : ℕ, ¬ (∑ i, w i) ∣ d → c w d = 0) ∧
    Tendsto (fun k : ℕ => log (c w (k * ∑ i, w i)) - rhs w k) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2309_05473
