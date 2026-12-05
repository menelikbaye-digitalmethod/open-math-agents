import Mathlib

/-!
# Best L∞ approximation by sums of n products with L∞ factors

Source: https://mathoverflow.net/questions/163888
Credit: Sudharsan Rajendiran

A. L. Brown (Best n-dimensional approximation to sets of functions, 1964) showed that a continuous
complex-valued function on `[0,1]²` need not have a best `L∞` approximation by continuous functions
of the form `∑_{i=1}^n f_i(x) g_i(y)` (question Q1 of the post). The asker notes that statements at
the end of Brown's paper suggest a positive answer to Q2: if the factors `f_i, g_i` are only
required to lie in `L∞([0,1])`, then for every `n` a best approximation always exists. We state
this suggested positive answer to Q2.

Conventions:
* `[0,1]` carries Lebesgue measure and `[0,1]²` the product Lebesgue measure; the norm is the
  essential supremum `eLpNorm · ∞` on the square (valued in `ℝ≥0∞`).
* The target `F : ℝ × ℝ → ℂ` is continuous on the square; its values outside are irrelevant.
* An admissible approximant is a pair of families `f g : Fin n → ℝ → ℂ` with every `f i`, `g i`
  essentially bounded (and a.e.-strongly measurable) on `[0,1]`, i.e. `MemLp · ∞` there.
* A best approximation is an admissible pair whose error is at most the error of every
  admissible pair.
-/

namespace OMA.S_mo_163888

open MeasureTheory

/-- Lebesgue measure on the unit interval. -/
noncomputable def μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Lebesgue measure on the unit square. -/
noncomputable def μS : Measure (ℝ × ℝ) :=
  volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

/-- Admissible factors: every `f i` and `g i` lies in `L∞([0,1])`. -/
def Admissible {n : ℕ} (f g : Fin n → ℝ → ℂ) : Prop :=
  ∀ i, MemLp (f i) ⊤ μI ∧ MemLp (g i) ⊤ μI

/-- The `L∞([0,1]²)` error of approximating `F` by `∑ i, f i x * g i y`. -/
noncomputable def err (F : ℝ × ℝ → ℂ) {n : ℕ} (f g : Fin n → ℝ → ℂ) : ENNReal :=
  eLpNorm (fun p : ℝ × ℝ => F p - ∑ i, f i p.1 * g i p.2) ⊤ μS

/-- Q2 (suggested positive answer): every continuous `F` on `[0,1]²` has, for every `n`, a best
`L∞` approximation by sums `∑_{i<n} f_i(x) g_i(y)` with `f_i, g_i ∈ L∞([0,1])`. -/
theorem main : ∀ (n : ℕ) (F : ℝ × ℝ → ℂ),
    ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
    ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧
      ∀ f' g' : Fin n → ℝ → ℂ, Admissible f' g' → err F f g ≤ err F f' g' := by
  sorry

end OMA.S_mo_163888
