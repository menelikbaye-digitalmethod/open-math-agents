import Mathlib

/-!
# Pointwise localization and sharp weighted bounds for Rubio de Francia square functions

Source: https://arxiv.org/abs/2308.01442
Credit: @myonlinecode1988

Di Plinio, Flórez-Amatriain, Parissis, Roncal (abstract): the paper contains two results related to
the outstanding conjecture that $T^Ω$ is bounded on $L^2(w)$ if and only if $w ∈ A_1$
(Section 1.4 attributes the $L^2(w)$-boundedness for $w ∈ A_1$ to Rubio de Francia,
Rev. Mat. Iberoam. 1 (1985), Section 6, and calls it open; the paper only proves it for even
radially decreasing $A_1$ weights and for the Walsh analogue).

Definitions, as in the paper:
* For an interval $ω ⊂ ℝ$ and $f ∈ L^2(ℝ)$, $H_ω f$ is the Fourier restriction of $f$ to $ω$,
  i.e. the inverse Fourier transform of $1_ω \hat f$. We use the Mathlib $L^2$ Fourier transform
  (normalization $e^{-2π i x ξ}$); the paper uses $e^{-i x ξ}$ with an opposite sign in the
  inversion formula. The two conventions differ by the change of frequency variable
  $ξ ↦ ± 2π ξ$, which maps intervals to intervals and collections of pairwise disjoint intervals
  to such collections bijectively, so the family of operators $T^Ω$ is the same.
* $T^Ω f = (∑_{ω ∈ Ω} |H_ω f|^2)^{1/2}$ for a collection $Ω$ of pairwise disjoint intervals.
  Intervals are the order-connected subsets of ℝ (any type of endpoints, possibly unbounded);
  endpoints are null sets, so this is immaterial. We require Ω to be countable: a collection of
  pairwise disjoint intervals has only countably many members of positive length, and the
  degenerate ones (empty or a point) contribute $H_ω f = 0$; the countability only avoids
  choosing representatives of uncountably many null functions.
* A weight is a positive locally integrable function; $w ∈ A_1$ means
  $[w]_{A_1} = \sup_I ⟨w⟩_{1,I} (\inf_I w)^{-1} < ∞$, the supremum over intervals $I$, with
  $⟨w⟩_{1,I} = |I|^{-1} ∫_I w$ and $\inf_I$ the essential infimum on $I$.
* $T^Ω$ bounded on $L^2(w)$: reading standard for this conjecture (Rubio de Francia's bounds
  are uniform in Ω, as are the bounds of Theorem E of the paper), there is a constant $C$
  depending only on $w$ such that $‖T^Ω f‖_{L^2(w)} ≤ C ‖f‖_{L^2(w)}$ for every collection Ω
  of pairwise disjoint intervals and every $f ∈ L^2(ℝ)$ (we state it with squared norms).

The statement below is the conjecture exactly as stated in the abstract (the equivalence).
It is open; it is not proved in the paper.
-/

namespace OMA.S_arxiv_2308_01442

open MeasureTheory FourierTransform

/-- `H_ω f`: the Fourier restriction of `f ∈ L²(ℝ)` to the interval `ω`, i.e. the inverse
Fourier transform of `1_ω · 𝓕 f`, as an element of `L²(ℝ)`. -/
noncomputable def fourierRestriction (ω : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MemLp.toLp (ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f))
      ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).indicator hω.measurableSet))

/-- The Rubio de Francia square function `T^Ω f (x) = (∑_{ω ∈ Ω} |H_ω f (x)|²)^{1/2}`
(valued in `ℝ≥0∞`); `hΩ` says that every member of `Ω` is an interval. -/
noncomputable def rubioDeFranciaSquareFunction (Ω : Set (Set ℝ))
    (hΩ : ∀ ω ∈ Ω, ω.OrdConnected) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) : ENNReal :=
  (∑' ω : Ω, ‖fourierRestriction ω.1 (hΩ ω.1 ω.2) f x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)

/-- A weight on ℝ: a positive, locally integrable function. -/
def IsWeight (w : ℝ → ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ LocallyIntegrable w volume

/-- The Muckenhoupt `A_1` condition: `sup_I ⟨w⟩_{1,I} (ess inf_I w)⁻¹ < ∞`, the supremum
being over all (bounded, nondegenerate) intervals `I = [a, b]`. -/
def IsA1 (w : ℝ → ℝ) : Prop :=
  ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ a b : ℝ, a < b →
    (∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)) / ENNReal.ofReal (b - a) ≤
      C * essInf (fun x => ENNReal.ofReal (w x)) (volume.restrict (Set.Icc a b))

/-- `T^Ω` is bounded on `L²(w)`, uniformly over all collections `Ω` of pairwise disjoint
intervals: `∫ (T^Ω f)² w ≤ C ∫ |f|² w` for all `f ∈ L²(ℝ)`. -/
def RubioDeFranciaBoundedOnL2Weighted (w : ℝ → ℝ) : Prop :=
  ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (Ω : Set (Set ℝ)) (hΩ : ∀ ω ∈ Ω, ω.OrdConnected),
    Ω.Countable → Ω.PairwiseDisjoint id →
    ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) * ENNReal.ofReal (w x) ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w x)

/-- Rubio de Francia's conjecture, as stated in the abstract of arXiv:2308.01442:
for a weight `w` on ℝ, `T^Ω` is bounded on `L²(w)` if and only if `w ∈ A_1`. -/
theorem main : ∀ w : ℝ → ℝ, IsWeight w →
    (RubioDeFranciaBoundedOnL2Weighted w ↔ IsA1 w) := by
  sorry

end OMA.S_arxiv_2308_01442
