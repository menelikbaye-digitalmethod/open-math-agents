import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Powerset

namespace OMA.S_mo_159431

open MeasureTheory

/-- The cumulative distribution function associated to a probability density `f` on `ℝ`. -/
noncomputable def cdf (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, f t

/-- For `N` independent continuous random variables with densities `f 0, ..., f (N - 1)`, the
probability that variable `i` has rank `r` (0-indexed from largest to smallest, i.e., exactly `r`
other variables exceed `X_i`). -/
noncomputable def rankProb {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) (r : Fin N) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powersetCard r.val,
    ∫ x : ℝ, f i x * (∏ k ∈ S, (1 - cdf (f k) x)) *
      (∏ l ∈ (Finset.univ.erase i) \ S, cdf (f l) x)

/-- Monotone likelihood ratio ordering `f > g` on strictly positive densities on `ℝ`:
for all `a < b`, `g a / g b > f a / f b`. -/
def StrictMLRP (f g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → g a / g b > f a / f b

/-- Conjecture from MathOverflow 159431: if `N` independent random variables have strictly positive
integrable probability densities `f 0 > f 1 > ... > f (N - 1)` in the strict MLRP sense, then for
all `i < j` the rank order statistics `O_i` and `O_j` also satisfy strict MLRP
(better/smaller rank `r < s` has strictly larger likelihood ratio for `O_i` than for `O_j`). -/
theorem main :
    ∀ (N : ℕ) (f : Fin N → ℝ → ℝ),
      (∀ i x, 0 < f i x) →
      (∀ i, Integrable (f i)) →
      (∀ i, ∫ x : ℝ, f i x = 1) →
      (∀ i j : Fin N, i < j → StrictMLRP (f i) (f j)) →
      ∀ i j : Fin N, i < j → ∀ r s : Fin N, r < s →
        rankProb f i r / rankProb f i s > rankProb f j r / rankProb f j s := by
  sorry

end OMA.S_mo_159431
