import Mathlib

/-!
Source: https://mathoverflow.net/questions/384608

Characterize the complex Hilbert-space coefficients for which the symmetric
partial sums of the random Fourier series converge almost surely uniformly.
The right side is a deterministic test using finite lists of coefficients,
signs and rational phases. At resolution 1/(k+1), count sign words for which
the single tail polynomial from N to M exceeds the resolution at a sampled
phase. No intermediate partial sums enter the count. Divide by the total
number of words, take the supremum over finite phase grids and upper cutoffs,
then the infimum over N. The resulting numbers must all vanish.

The continuous-function norm on the closed interval is the uniform norm.
A Boolean variable chooses the sign, and independence and the two marginal
probabilities specify the Rademacher law on any probability space. Rational
phases are clamped to the interval so that they include a dense set and both
endpoints. An answer on MathOverflow refers to entropy and Bernoulli-process
criteria; the finite counting criterion here uses a different argument.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_384608

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

abbrev Time := Icc (0:ℝ) (2*Real.pi)

noncomputable def probe (q : ℚ) : Time :=
  projIcc 0 (2*Real.pi) (by positivity) (q:ℝ)

noncomputable def window (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) N

abbrev Word (M : ℕ) := (j : ↥(window M)) → Bool

noncomputable def extendWord {M : ℕ} (w : Word M) (i : ℤ) : Bool :=
  if h : i ∈ window M then w ⟨i,h⟩ else false

noncomputable def wave {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (s : ℤ → Bool) (i : ℤ) : C(Time,H) :=
  ⟨fun t => Complex.exp (((i:ℂ)*(t.val:ℂ))*Complex.I) • (if s i then -a i else a i),
    by fun_prop⟩

noncomputable def sums {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (s : ℤ → Bool) (N : ℕ) : C(Time,H) := ∑ i ∈ window N, wave a s i

def terminal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (N M : ℕ) (D : Finset ℚ) (e : ℝ) (w : Word M) : Prop :=
  N ≤ M ∧ ∃ q ∈ D, e < dist (sums a (extendWord w) M (probe q)) (sums a (extendWord w) N (probe q))

noncomputable def terminalWords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (N M : ℕ) (D : Finset ℚ) (e : ℝ) : Finset (Word M) := by
  classical
  exact Finset.univ.filter (terminal a N M D e)

noncomputable def terminalFraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℤ → H) (N M : ℕ) (D : Finset ℚ) (e : ℝ) : ℝ≥0∞ :=
  ((terminalWords a N M D e).card : ℝ≥0∞) * (1/2 : ℝ≥0∞)^(window M).card

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : ℤ → H) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → Ω → Bool), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ (i : ℤ) (b : Bool), μ ((X i) ⁻¹' {b}) = 1/2) →
    ((∀ᵐ ω ∂μ, ∃ F : C(Time,H), Tendsto (sums a (fun i => X i ω)) atTop (𝓝 F)) ↔
      ∀ k : ℕ, (⨅ N : ℕ, ⨆ M : ℕ, ⨆ D : Finset ℚ, terminalFraction a N M D (1/(k+1:ℝ))) = 0) := by
  sorry

end OMA.S_mo_384608

