import Mathlib

/-!
# Inclusion of Hardy spaces
Source: https://mathoverflow.net/questions/296574

The local Hardy seminorm over a bounded real interval is the supremum over
positive heights of the horizontal-slice Lp norms. Local Hardy convergence
means convergence in all these seminorms. Exponents are extended nonnegative
reals, so the assertion includes both 1 and infinity.
-/
namespace OMA.S_mo_296574
open MeasureTheory Set Filter
open scoped Topology

/-- Local Hardy seminorm on a bounded interval of the boundary. -/
noncomputable def hseminorm (p : ENNReal) (f : ℂ → ℂ) (a b : ℝ) : ENNReal :=
  ⨆ y : {y : ℝ // 0 < y},
    eLpNorm (fun x : ℝ => f ((x : ℂ) + (y.val : ℂ) * Complex.I)) p
      (volume.restrict (Icc a b))

/-- Convergence in every local Hardy seminorm. -/
def hlocConverges (p : ENNReal) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, Tendsto (fun n => hseminorm p (F n - f) a b) atTop (𝓝 0)

theorem main :
    ∀ (p q : ENNReal) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
      1 ≤ q → q ≤ p →
      (∀ n, DifferentiableOn ℂ (F n) {z : ℂ | 0 < z.im}) →
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
      hlocConverges p F f → hlocConverges q F f := by
  sorry
end OMA.S_mo_296574
