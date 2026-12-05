import Mathlib

/-!
# Probabilistic convergence for the one-dimensional fractional cubic wave equation

Source: https://arxiv.org/abs/2604.05938
Credit: @ryouiki

Ruffenach and Tzvetkov, Conjecture 1.7 and equation (9), version 2.
The period is one. The Fourier cutoff acts on the initial displacement and velocity.
-/

namespace OMA.S_arxiv_2604_05938

open MeasureTheory

/-- Two sequences of real coordinates, for the displacement and the velocity. -/
abbrev WaveNoise := (Fin 2 × ℤ) → ℝ

/-- The coordinate law for both independent fields and all their free real modes. -/
noncomputable def noiseLaw (θ : Measure ℝ) : Measure WaveNoise :=
  Measure.infinitePi (fun _ : Fin 2 × ℤ => θ)

/-- The hypotheses on the real scalar law in Conjecture 1.7. -/
def centeredFiniteVariance (θ : Measure ℝ) : Prop :=
  (∫ x : ℝ, x ∂θ) = 0 ∧ Integrable (fun x : ℝ => x ^ 2) θ

/-- At each positive frequency the two real coordinates give its real and imaginary parts.
The opposite frequency is its conjugate, and the zero frequency is real. -/
def fourierNoise (ω : WaveNoise) (field : Fin 2) (n : ℤ) : ℂ :=
  if n = 0 then (ω (field, 0) : ℂ)
  else
    let m : ℤ := n.natAbs
    ⟨ω (field, m), if 0 < n then ω (field, -m) else -ω (field, -m)⟩

/-- The Japanese bracket for the period-one torus, with the paper's Fourier convention. -/
noncomputable def waveBracket (n : ℤ) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi * (n : ℝ)) ^ 2)

/-- A Fourier coefficient of (9), with exponent α for field 0 and α−β for field 1. -/
noncomputable def truncatedData (ω : WaveNoise) (field : Fin 2) (exponent : ℝ)
    (N : ℕ) (n : ℤ) : ℂ :=
  if n.natAbs ≤ N then fourierNoise ω field n / ((waveBracket n ^ exponent : ℝ) : ℂ)
  else 0

open scoped ContDiff

/-- The `n`-th spatial Fourier coefficient of a real function of period one. -/
noncomputable def spatialFourier (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    (f x : ℂ) * Complex.exp (-(2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)

/-- The time derivative of the displacement. -/
noncomputable def waveVelocity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ => u τ x) t

/-- A smooth real solution on `I` with initial displacement and velocity coefficients `a, b`.
The equation is imposed at every spatial frequency, including those outside the data cutoff. -/
def SmoothWaveSolution (β : ℝ) (I : Set ℝ) (a b : ℤ → ℂ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) ∧
  (∀ t ∈ I, Function.Periodic (u t) 1) ∧
  (∀ t ∈ I, ∀ n : ℤ,
    spatialFourier (fun x => iteratedDeriv 2 (fun τ => u τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * spatialFourier (u t) n +
      spatialFourier (fun x => u t x ^ 3) n = 0) ∧
  (∀ n : ℤ, spatialFourier (u 0) n = a n) ∧
  (∀ n : ℤ, spatialFourier (waveVelocity u 0) n = b n)

/-- Uniform Cauchy convergence on `I` in `Hˢ × Hˢ⁻ᵝ`, expressed using all finite
partial sums of the squared Fourier norms for displacement and velocity. -/
def SobolevCauchyOn (s β : ℝ) (I : Set ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N, ∀ t ∈ I, ∀ F : Finset ℤ,
    F.sum (fun n => waveBracket n ^ (2 * s) *
        ‖spatialFourier (u M t) n - spatialFourier (u K t) n‖ ^ 2 +
      waveBracket n ^ (2 * (s - β)) *
        ‖spatialFourier (waveVelocity (u M) t) n -
          spatialFourier (waveVelocity (u K) t) n‖ ^ 2) ≤ ε

/-- The smooth flows from truncations at frequencies `|n| ≤ N`, on a common time interval. -/
def SolvesTruncations (sample : WaveNoise) (α β : ℝ) (I : Set ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ N : ℕ, 0 < N →
    SmoothWaveSolution β I (truncatedData sample 0 α N) (truncatedData sample 1 (α - β) N) (u N)

/-- Ruffenach–Tzvetkov, Conjecture 1.7. The global topology is uniform convergence on
compact time intervals. In the local assertion the common time may depend on the sample. -/
theorem main :
    ∀ (θ : Measure ℝ) [IsProbabilityMeasure θ], centeredFiniteVariance θ →
    ∀ β α s : ℝ, 0 < β → β < 1 / 2 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ᵐ sample ∂noiseLaw θ,
      (1 / 4 < β →
        ∃ u : ℕ → ℝ → ℝ → ℝ, SolvesTruncations sample α β Set.univ u ∧
          ∀ R : ℝ, 0 < R → SobolevCauchyOn s β (Set.Icc (-R) R) u) ∧
      (β < 1 / 4 →
        ∃ (T : ℝ) (_ : 0 < T) (u : ℕ → ℝ → ℝ → ℝ),
          SolvesTruncations sample α β (Set.Icc 0 T) u ∧
            SobolevCauchyOn s β (Set.Icc 0 T) u) := by
  sorry

end OMA.S_arxiv_2604_05938
