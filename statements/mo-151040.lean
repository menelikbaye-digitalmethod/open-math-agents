import Mathlib

/-!
# Online estimation of covariance matrix

Source: https://mathoverflow.net/questions/151040 (asked by Steffen, 2013-12-06, CC BY-SA)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

## The question, as posed

> I am trying to dynamically estimate the (low-dimensional) covariance matrix E[x_t x_tᵀ] of a
> stream of data points x_t ∈ ℝ^N online, without any memory. For the mean μ = E[x_t] this is
> comparably easy, the update equation is simply   τ Δμ = −μ + x_t   where τ is some time-constant
> over which I estimate the mean (it's a dynamic environment in which the mean changes slowly over
> time). Now I am wondering what the best and numerically stable way is to estimate the covariance
> matrix in a similar way? I came across http://www.johndcook.com/standard_deviation.html on how to
> estimate the variance online (though not a dynamic estimator) and maybe there is something similar
> for the full problem of covariance matrices.

## How every notion is read

The source is a request for a method, so the statement below fixes the standard method (the
exponentially weighted, forgetting-factor recursion: the matrix analogue of the running-variance
recursion on the cited page) and asserts that it does exactly what was asked.

* Time constant: `α = 1/τ`, with `0 < α ≤ 1`. The mean update of the source, `τ Δμ = −μ + x_t`,
  is `μ_t = μ_{t-1} + α (x_t − μ_{t-1})`.
* Data: an arbitrary sequence `x : ℕ → Fin N → ℝ`; the points processed are `x 1, x 2, …`
  (`x 0` is not used). No probabilistic assumption is made: every claim is an exact identity for
  every data sequence.
* Online, without any memory: the estimator keeps only the pair (mean, matrix) and reads each data
  point once. This is built into `state`, which is the iteration of the one-point update `step`.
* Covariance update in a similar way: with `δ_t = x_t − μ_{t-1}` (deviation from the OLD mean),
  `S_t = (1 − α) (S_{t-1} + α δ_t δ_tᵀ)`, started from `μ_0 = m`, `S_0 = C`, `C` positive
  semidefinite.
* What the recursion estimates: give `x i` the weight `α (1 − α)^(t − i)` for `1 ≤ i ≤ t`, and give
  the initial condition `(m, C)` the weight `(1 − α)^t`.
  (a) these weights sum to one and `μ_t` is the weighted mean;
  (b) `S_t` is exactly the weighted scatter (covariance) matrix about the CURRENT weighted mean
      `μ_t`, although the recursion never revisits old data and never re-centres;
  (c) numerically stable: `S_t` is positive semidefinite for every `t` (the update only adds
      positive semidefinite terms with nonnegative coefficients, so there is no cancellation).
  The word best in the source is not a mathematical claim and is not formalised.
-/

namespace OMA.S_mo_151040

/-- One memoryless update. The state is the pair (running mean `μ`, running scatter matrix `S`).
On a new data point `y`, with innovation `δ = y - μ` taken about the OLD mean:
`μ ← μ + α • δ` and `S ← (1 - α) • (S + α • δ δᵀ)`. -/
noncomputable def step {N : ℕ} (α : ℝ) (p : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ :=
  (p.1 + α • (y - p.1), (1 - α) • (p.2 + α • Matrix.vecMulVec (y - p.1) (y - p.1)))

/-- The state `(μ_t, S_t)` after the data points `x 1, …, x t` have been processed, starting from
the initial mean `m` and the initial matrix `C`. -/
noncomputable def state {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : ℕ → (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ
  | 0 => (m, C)
  | t + 1 => step α (state α x m C t) (x (t + 1))

theorem main : ∀ (N : ℕ) (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ), 0 < α → α ≤ 1 → C.PosSemidef → ∀ t : ℕ,
    let μ := (state α x m C t).1
    let S := (state α x m C t).2
    ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1) ∧
    (μ = (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i) ∧
    (S = (1 - α) ^ t • (C + Matrix.vecMulVec (m - μ) (m - μ)) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i - μ) (x i - μ)) ∧
    S.PosSemidef := by
  sorry

end OMA.S_mo_151040
