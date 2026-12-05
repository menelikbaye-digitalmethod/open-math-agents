import Mathlib

/-!
Source: https://mathoverflow.net/questions/289947

The question asks for a measure-free optimization formula for the probability
of an interval under a Gaussian kernel estimate minus a multiple of its
Wasserstein transport cost from the empirical distribution. We use the
Kantorovich dual characterization of the p-th power of the distance stated
in the question. Writing a supremum over strict lower bounds of attainable
values gives the same supremum. No regularity of the potentials beyond
integrability is imposed in that dual.

There are n+1 sample points, with repetitions allowed. The bandwidth is
the standard deviation. At zero bandwidth the Gaussian mixture is the
empirical measure. The numerical formula uses only finite sums, ordinary
one-dimensional Gaussian density integrals, and optimization over real
prices at the observations and a single nonnegative real cutoff. Equal
observations have equal prices. The minimum of the transport costs minus
the prices, capped at the cutoff, supplies the other dual potential.
The transport identity holds separately at every bandwidth, so it also
applies if only strictly positive bandwidths are allowed.
The MathOverflow discussion requested clarification but gave no solution.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_289947

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

abbrev Sample (n : ℕ) := Fin (n+1) → ℝ

noncomputable def avg {n : ℕ} (b : Sample n) : ℝ := (n+1 : ℝ)⁻¹ * ∑ i, b i

noncomputable def bandwidthVar (α : ℝ) : ℝ≥0 := ⟨α^2,sq_nonneg _⟩

noncomputable def mix {n : ℕ} (a : Sample n) (α : ℝ) : Measure ℝ :=
  ((n+1 : ℝ≥0)⁻¹) • ∑ i, gaussianReal (a i) (bandwidthVar α)

noncomputable def quad {n : ℕ} (a : Sample n) (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  if α = 0 then avg (fun i => f (a i)) else
    avg fun i => ∫ y, gaussianPDFReal (a i) (bandwidthVar α) y * f y

noncomputable def transport (p : ℝ) (μ ν : Measure ℝ) : ℝ :=
  sSup {t : ℝ | ∃ u v : ℝ → ℝ, Integrable u μ ∧ Integrable v ν ∧
    (∀ x y, u x + v y ≤ |x-y|^p) ∧ t < (∫ x, u x ∂μ) + ∫ y, v y ∂ν}

noncomputable def envelope {n : ℕ} (p : ℝ) (a w : Sample n) (M y : ℝ) : ℝ :=
  min M (Finset.univ.inf' Finset.univ_nonempty (fun i => |a i-y|^p-w i))

noncomputable def numerical {n : ℕ} (p : ℝ) (a : Sample n) (α : ℝ) : ℝ :=
  sSup {t : ℝ | ∃ (w : Sample n) (M : ℝ), 0 ≤ M ∧
    (∀ i j, a i = a j → w i = w j) ∧ t < avg w + quad a α (envelope p a w M)}

noncomputable def intervalTest (x h : ℝ) : ℝ → ℝ :=
  (Icc x (x+h)).indicator (fun _ => 1)

theorem main : ∀ (n : ℕ) (a : Sample n) (p x h penalty : ℝ), 1 ≤ p → 0 < h → 0 ≤ penalty →
    (∀ α : ℝ, 0 ≤ α → transport p (mix a 0) (mix a α) = numerical p a α) ∧
    (⨆ α : {b : ℝ // 0 ≤ b}, (∫ y, intervalTest x h y ∂(mix a α.val)) -
      penalty * transport p (mix a 0) (mix a α.val)) =
    ⨆ α : {b : ℝ // 0 ≤ b}, quad a α.val (intervalTest x h) - penalty * numerical p a α.val := by
  sorry

end OMA.S_mo_289947

