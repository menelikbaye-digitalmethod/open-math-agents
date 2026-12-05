import Mathlib

/-!
# Paraproduct and Fourier series

Source: https://mathoverflow.net/questions/186260 (Phi, 5 November 2014)
Credit: @sobrien032

Question (MathOverflow 186260, Phi, 2014).

I want to prove the following estimate
$$\lVert T_au\rVert_{H^s}\le C \lVert a \rVert_{\infty}(1+\lVert u \rVert_{H^s})$$
using only Fourier series, but it's not clear to me how i can define $T_a u$.

`main` states that the Bony paraproduct constructed below maps the prescribed inputs into
`H^s` and satisfies the displayed estimate.

Conventions:
* Fourier series are taken on the `d`-dimensional unit torus `(ℝ/ℤ)^d`, for every positive
  integer `d`, with probability Haar measure and complex coefficients. This is the periodic
  reading used by Bazin (https://mathoverflow.net/a/186564). The coefficient `a` is in Mathlib's
  `Lp ℂ ∞` and `‖a‖` is its essential supremum norm. `mFourierCoeff` uses the character
  `exp(-2π i k · x)`.
* An element of periodic `H^s` is represented by its Fourier coefficient sequence, with
  `s : ℝ` arbitrary. Frequencies have the supremum norm `‖k‖`. The inhomogeneous norm
  is the square root of `∑ (1 + ‖k‖)^(2s) |û(k)|²`. The ratio of `1 + ‖k‖` to the
  Euclidean Japanese bracket is bounded above and below by positive constants depending on
  the dimension, so this convention gives the usual `H^s` and an equivalent norm.
  The sequence representation includes periodic distributions when `s` is negative.
* `cutoff m` gives the coefficients of a low-pass convolution kernel for each positive
  scale `m`. Its multiplier is the indicator of the frequency cube of radius `6m`
  convolved on the lattice with a nonnegative smooth bump of total lattice mass one.
  The unnormalized bump is the product of `Real.smoothTransition ((4 - t²)/3)`
  at the scaled coordinates `t = k_i/m`. The multiplier is one on the cube of radius
  `4m` and zero outside the cube of radius `8m`. It is the restriction to the lattice
  of the following smooth filter. At a real frequency `t`, sum the scaled bump at
  `t-l` over integer vectors `l` in the cube of radius `6m` and divide by the sum
  over all integer vectors. This denominator is positive and equals `bumpMass`
  at integer frequencies.
* Write `L_m` for this low-pass multiplier, `r = 2^j` and `R = (d+1)r`.
  `paraproduct` sums the products of `L_r a` and `(L_{16R}-L_{8R})u` for
  `j ≥ 0`. These are low-frequency times high-frequency terms from a smooth dyadic
  decomposition. The coarse block `L_{8(d+1)}u` has no lower block and contributes
  no term, as in Bazin's starting-index convention. The dimension factor keeps the
  two frequency supports separated also in the Euclidean norm. Multiplication of
  trigonometric polynomials is lattice convolution in Mathlib's `AddMonoidAlgebra`.
* The bound uses one positive constant for each dimension and real index, uniform
  over the two inputs, with the additive `1` retained in the conclusion. The request
  to use only Fourier series is implemented by the coefficient construction and is
  a requirement on the proof method. The symbol formula in the remark describes
  the same operation and does not add a second estimate.
-/

namespace OMA.S_mo_186260

open MeasureTheory UnitAddTorus
open scoped ENNReal

abbrev Frequency (d : ℕ) := Fin d → ℤ

noncomputable abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

abbrev TrigPoly (d : ℕ) := AddMonoidAlgebra ℂ (Frequency d)

open Classical in
noncomputable def cube (d r : ℕ) : Finset (Frequency d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(r : ℤ)) r)

open Classical in
noncomputable def frequencyPoly {d : ℕ} (S : Finset (Frequency d))
    (f : Frequency d → ℂ) : TrigPoly d :=
  ∑ k ∈ S, AddMonoidAlgebra.single k (f k)

noncomputable def bump {d : ℕ} (m : ℕ) (k : Frequency d) : ℝ :=
  ∏ i, Real.smoothTransition ((4 - ((k i : ℝ) / (m : ℝ)) ^ 2) / 3)

noncomputable def bumpMass (d m : ℕ) : ℝ :=
  ∑ k ∈ cube d (2 * m), bump m k

noncomputable def cutoff {d : ℕ} (m : ℕ) : TrigPoly d :=
  ((bumpMass d m : ℂ)⁻¹ : ℂ) •
    (frequencyPoly (cube d (6 * m)) (fun _ => 1) *
     frequencyPoly (cube d (2 * m)) (fun k => (bump m k : ℂ)))

noncomputable def low {d : ℕ} (m : ℕ) (a : Lp ℂ ∞ (torusMeasure d)) : TrigPoly d :=
  frequencyPoly (cube d (8 * m)) fun k => (cutoff m).coeff k * mFourierCoeff a k

def scale (j : ℕ) : ℕ := 2 ^ j

def frequencyScale (d j : ℕ) : ℕ := (d + 1) * scale j

noncomputable def high {d : ℕ} (j : ℕ) (u : Frequency d → ℂ) : TrigPoly d :=
  frequencyPoly (cube d (128 * frequencyScale d j)) fun k =>
    ((cutoff (16 * frequencyScale d j)).coeff k - (cutoff (8 * frequencyScale d j)).coeff k) * u k

noncomputable def block {d : ℕ} (a : Lp ℂ ∞ (torusMeasure d)) (u : Frequency d → ℂ)
    (j : ℕ) : TrigPoly d :=
  low (scale j) a * high j u

noncomputable def paraproduct {d : ℕ} (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (k : Frequency d) : ℂ :=
  ∑' j : ℕ, (block a u j).coeff k

noncomputable def energy {d : ℕ} (s : ℝ) (u : Frequency d → ℂ) (k : Frequency d) : ℝ :=
  (1 + ‖k‖) ^ (2 * s) * ‖u k‖ ^ 2

def MemHs {d : ℕ} (s : ℝ) (u : Frequency d → ℂ) : Prop :=
  Summable (energy s u)

noncomputable def hsNorm {d : ℕ} (s : ℝ) (u : Frequency d → ℂ) : ℝ :=
  Real.sqrt (∑' k, energy s u k)

/-- The periodic Fourier-series paraproduct is bounded on every real Sobolev scale. -/
theorem main : ∀ (d : ℕ) (s : ℝ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (a : Lp ℂ ∞ (torusMeasure d)) (u : Frequency d → ℂ), MemHs s u →
      MemHs s (paraproduct a u) ∧
        hsNorm s (paraproduct a u) ≤ C * ‖a‖ * (1 + hsNorm s u) := by
  sorry

end OMA.S_mo_186260
