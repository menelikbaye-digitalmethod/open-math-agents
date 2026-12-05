import Mathlib

/-!
# Concentration of the norm of a subgaussian vector without independent coordinates

Source: https://mathoverflow.net/questions/357484
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source, abridged):

> Let `X = (X_1 ... X_n) ∈ ℝ^n` be a subgaussian random vector so that `X_i`'s are independent,
> `E X_i = 0, E X_i^2 = 1`. [...] A random variable `V ∈ ℝ` is called subgaussian, if
> `P[|V| ≥ t] ≤ 2 e^{-c(V) t^2}, c(V) > 0` [...] define the Orlicz norm:
> `||V||_{ψ_2} := inf_{t > 0} E[exp(V^2/t^2)] ≤ 2.` [...]
> A random vector `X ∈ ℝ^n` is called subgaussian if `<X,x>` is subgaussian random variable for
> every constant `x ∈ ℝ^n`. [...] do we necessarily have tighter concentration of the norm
> around `√n` as `n → ∞`? That is: do we have:
> `(1a) lim_{n → ∞} |E||X||_2 - √n| = 0?`
> `(1b) lim_{n → ∞} |E||X||_2 / √n - 1| = 0?`
> `(2a) lim_{n → ∞} || ||X||_2 - √n ||_{ψ_2} = 0?`
> `(2b) lim_{n → ∞} || ||X||_2/√n - 1 ||_{ψ_2} = 0?`
> Next, if we don't assume that the co-ordinates are independent, are (1a,b) and (2a,b) still
> true?

This file formalizes the SECOND sub-question (coordinates not assumed independent).

Reading choices (for the reviewer):

* One probability space `(Ω, P)` (any `Ω : Type` with a σ-algebra and a probability measure)
  carries, for every dimension `n`, a measurable random vector `X n : Ω → (Fin n → ℝ)`. No
  independence (between coordinates, or between different `n`) is assumed.
* Hypotheses on the family (`Admissible`): every coordinate is integrable with mean `0`, has
  integrable square with `E (X n i)^2 = 1`; the coordinates are uniformly subgaussian
  (one `c > 0` with `P(|X n i| ≥ t) ≤ 2 exp(-c t^2)` for all `n, i` and `t ≥ 0`), which is the
  natural reading of the dimension-free constant `K = max_i ||X_i||_{ψ_2}` as `n → ∞`; and
  every one-dimensional marginal `<X n, x>` is subgaussian (with its own constant), which is the
  asker's definition of a subgaussian random vector (confirmed in the comments).
* `||X||_2` is the Euclidean norm `√(∑ X_i^2)` (`euclNorm`); `E` is the Bochner integral.
* `||V||_{ψ_2}` is `sInf {t > 0 | E exp(V^2/t^2) ≤ 2}`, the expectation taken as a lower
  Lebesgue integral of the nonnegative function `exp(V^2/t^2)` (so a non-integrable value counts
  as `∞` and never qualifies). Mathlib's convention `sInf ∅ = 0` is never used for subgaussian
  `V`, for which the set is nonempty.
* Limits are `Filter.Tendsto ... atTop (𝓝 _)` over `n : ℕ`; the value at `n = 0` (where
  `√0 = 0` and division by `0` gives `0`) does not affect a limit.
* The asker's `are (1a,b) and (2a,b) still true?` is read as: does each of them hold for EVERY such family.
  `main` states that at least one of the four universal claims holds; refuting `main` therefore
  shows that all four fail without independence.
-/

namespace OMA.S_mo_357484

open MeasureTheory Filter Topology

/-- Subgaussian tail with constant `c`: `P(|V| ≥ t) ≤ 2 exp(-c t^2)` for every `t ≥ 0`. -/
def TailBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |V ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2)))

/-- A real random variable is subgaussian if some `c > 0` gives the tail bound. -/
def Subgaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ TailBound P V c

/-- The Orlicz norm `||V||_{ψ_2} = inf {t > 0 | E exp(V^2/t^2) ≤ 2}`. -/
noncomputable def psi2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P ≤ 2}

/-- The Euclidean norm `||v||_2 = √(∑ v_i^2)` of `v ∈ ℝ^n`. -/
noncomputable def euclNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- The hypotheses of the question, without independence: measurable vectors, coordinates with
mean `0` and variance `1`, uniformly subgaussian coordinates, subgaussian marginals. -/
def Admissible {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : (n : ℕ) → Ω → Fin n → ℝ) : Prop :=
  (∀ n, Measurable (X n)) ∧
  (∀ n i, Integrable (fun ω => X n ω i) P ∧ ∫ ω, X n ω i ∂P = 0) ∧
  (∀ n i, Integrable (fun ω => X n ω i ^ 2) P ∧ ∫ ω, X n ω i ^ 2 ∂P = 1) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ n i, TailBound P (fun ω => X n ω i) c) ∧
  (∀ n (x : Fin n → ℝ), Subgaussian P (fun ω => ∑ i, X n ω i * x i))

/-- (1a) for every admissible family: `E ||X||_2 - √n → 0`. -/
def Claim1a : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → Fin n → ℝ), Admissible P X →
    Tendsto (fun n : ℕ => (∫ ω, euclNorm (X n ω) ∂P) - Real.sqrt n) atTop (𝓝 0)

/-- (1b) for every admissible family: `E ||X||_2 / √n → 1`. -/
def Claim1b : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → Fin n → ℝ), Admissible P X →
    Tendsto (fun n : ℕ => (∫ ω, euclNorm (X n ω) ∂P) / Real.sqrt n) atTop (𝓝 1)

/-- (2a) for every admissible family: `|| ||X||_2 - √n ||_{ψ_2} → 0`. -/
def Claim2a : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → Fin n → ℝ), Admissible P X →
    Tendsto (fun n : ℕ => psi2 P (fun ω => euclNorm (X n ω) - Real.sqrt n)) atTop (𝓝 0)

/-- (2b) for every admissible family: `|| ||X||_2/√n - 1 ||_{ψ_2} → 0`. -/
def Claim2b : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → Fin n → ℝ), Admissible P X →
    Tendsto (fun n : ℕ => psi2 P (fun ω => euclNorm (X n ω) / Real.sqrt n - 1)) atTop (𝓝 0)

/-- Without independence, at least one of (1a), (1b), (2a), (2b) still holds for all admissible
families. (A disproof shows that all four fail.) -/
theorem main : Claim1a ∨ Claim1b ∨ Claim2a ∨ Claim2b := by
  sorry

end OMA.S_mo_357484
