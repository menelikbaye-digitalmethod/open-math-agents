import Mathlib

/-!
# Monotonicity of the hard EM algorithm

Source: https://mathoverflow.net/questions/69690
Credit: @joaonevess

The question, quoted: Consider the problem where we want to find a maximum likelihood estimate of
`θ`, given `X` and `P_θ(Y) = ∑_z P_θ(Y,x)` where `x` is a latent variable. I know that the soft
EM algorithm guarantees that every step will not decrease the likelihood of the observed data.
I'm pretty sure it is also true for the hard EM algorithm [...]. By hard EM I mean
`x_t = argmax_z P_{θ_{t-1}}(Y,x)`, `θ_t = argmax_θ P_θ(Y,x_t)`.

The claim stated here is the one the asker is pretty sure of: one step of hard EM never decreases
the likelihood `P_θ(Y)` of the observed data. It is false. The asker's own edit gives the toy
model that refutes it (latent `x` a fair coin flip in `{0,1}`, observation `y ~ N(x, s)` with the
parameter `s > 0`, one observation `y = -0.75`), and the answers only confirm that monotonicity
holds for soft EM (Dempster, Laird and Rubin) and, for hard EM, only for the lower bound
`max_x P_θ(Y,x)`, not for the likelihood.

How the notions are read:
* A latent variable model: a parameter set `Θ`, a finite set `L` of latent values (the sum over
  `z` in `P_θ(Y) = ∑_z P_θ(Y,x)`), and an observation space `Ω` with a reference measure `ν`.
  `p θ x y` is the joint likelihood `P_θ(y, x)`: for every `θ` the functions `p θ x` are
  nonnegative and integrable, and `∑_x ∫ p θ x y dν(y) = 1` (`IsLatentModel`). A whole data set
  is one observation `y ∈ Ω` (take `Ω` a product space).
* The likelihood of the observed data `y` is `P_θ(y) = ∑_x p θ x y` (`likelihood`).
* One hard EM step from `θ` is a choice of `x'` maximizing `p θ · y` followed by a choice of `θ'`
  maximizing `p · x' y` (`IsHardEMStep`); ties may be broken in any way.
* `main` says that every hard EM step of every latent variable model satisfies
  `P_θ(y) ≤ P_θ'(y)`.
-/

namespace OMA.S_mo_69690

open MeasureTheory

/-- `p θ x y` is the joint likelihood `P_θ(y, x)` of a model with finite latent set `L` and
observations in `Ω`, as a density with respect to the reference measure `ν`. -/
def IsLatentModel {Θ L Ω : Type} [Fintype L] [MeasurableSpace Ω] (ν : Measure Ω)
    (p : Θ → L → Ω → ℝ) : Prop :=
  (∀ θ x y, 0 ≤ p θ x y) ∧ (∀ θ x, Integrable (p θ x) ν) ∧
    (∀ θ, ∑ x, ∫ y, p θ x y ∂ν = 1)

/-- One hard EM step from `θ` at the observation `y`: `x'` maximizes `x ↦ P_θ(y, x)` and `θ'`
maximizes `η ↦ P_η(y, x')`. -/
def IsHardEMStep {Θ L Ω : Type} (p : Θ → L → Ω → ℝ) (y : Ω) (θ : Θ) (x' : L) (θ' : Θ) :
    Prop :=
  (∀ x, p θ x y ≤ p θ x' y) ∧ (∀ η, p η x' y ≤ p θ' x' y)

/-- The likelihood of the observed data: `P_θ(y) = ∑_x P_θ(y, x)`. -/
def likelihood {Θ L Ω : Type} [Fintype L] (p : Θ → L → Ω → ℝ) (θ : Θ) (y : Ω) : ℝ :=
  ∑ x, p θ x y

theorem main : ∀ (Θ L Ω : Type) [Fintype L] [MeasurableSpace Ω] (ν : Measure Ω)
    (p : Θ → L → Ω → ℝ), IsLatentModel ν p →
    ∀ (y : Ω) (θ : Θ) (x' : L) (θ' : Θ), IsHardEMStep p y θ x' θ' →
      likelihood p θ y ≤ likelihood p θ' y := by
  sorry

end OMA.S_mo_69690
