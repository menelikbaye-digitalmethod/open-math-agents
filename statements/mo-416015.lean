import Mathlib

open MeasureTheory

/-!
# MathOverflow 416015: Is the cone of positive elements in `L¹(G)` norm closed?

For a locally compact group `G`, consider the convolution Banach `*`-algebra `L¹(G)` and its cone of
positive elements `L¹(G)_+ = {∑_{j=1}^n f_j^* * f_j | f_j ∈ L¹(G), n ∈ ℕ}`.

The answer is **NO**: on the compact abelian group `G = AddCircle (1 : ℝ)` equipped with its
normalized Haar probability measure `AddCircle.haarAddCircle`, the cone `L¹(𝕋)_+` is not norm
closed in `L¹(𝕋)`.
-/

namespace OMA.S_mo_416015

noncomputable section

/-- The circle group `𝕋 = ℝ / ℤ` as a compact abelian group. -/
abbrev Torus := AddCircle (1 : ℝ)

/-- Normalized Haar probability measure on `𝕋 = AddCircle (1 : ℝ)`. -/
abbrev μ : Measure Torus :=
  @AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩

/-- The Banach space `L¹(𝕋, ℂ)` with respect to normalized Haar measure. -/
abbrev L1Circle := Lp ℂ 1 μ

/-- The convolution involution `f^*(x) = star (f (-x))` on `L¹(𝕋)`. -/
def invol (f : L1Circle) : L1Circle :=
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hf : Integrable (fun x : Torus => star (f (-x))) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((memLp_one_iff_integrable.mp (Lp.memLp f)).comp_neg)
  (memLp_one_iff_integrable.mpr hf).toLp _

/-- Circular convolution `(f * g)(x) = ∫ y, f y * g (x - y) ∂μ` on `L¹(𝕋)`. -/
def conv (f g : L1Circle) : L1Circle :=
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfg : Integrable (convolution (f : Torus → ℂ) (g : Torus → ℂ)
      (ContinuousLinearMap.mul ℝ ℂ) μ) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp f)).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℂ) (memLp_one_iff_integrable.mp (Lp.memLp g))
  (memLp_one_iff_integrable.mpr hfg).toLp _

/-- The cone of positive elements `L¹(𝕋)_+ = {∑_{j=1}^n f_j^* * f_j | f_j ∈ L¹(𝕋), n ∈ ℕ}`. -/
def positiveCone : Set L1Circle :=
  {g : L1Circle | ∃ (n : ℕ) (f : Fin n → L1Circle),
    g = ∑ j : Fin n, conv (invol (f j)) (f j)}

/-- On the compact abelian group `G = AddCircle (1 : ℝ)`, the cone `L¹(G)_+` of finite sums of
elements `f_j^* * f_j` is not norm closed in `L¹(G)`. -/
theorem main : ¬ IsClosed positiveCone := by
  sorry

end

end OMA.S_mo_416015
