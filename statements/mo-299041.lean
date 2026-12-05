import Mathlib

/-!
# `-Δu = div F` with `F ∈ L¹` need not have a solution in `W^{1,1}_0`

Source: https://mathoverflow.net/questions/299041
Credit: @max-otc

The question: let `Ω ⊂ ℝⁿ` be a bounded domain with smooth boundary and let `F ∈ L¹(Ω, ℝⁿ)`.
Can one find a solution of `-Δu = div F` in `W^{1,1}_0(Ω)`? The asker writes: "I think the
answer is no, but I do not know a counterexample". The statement below is the claim that the
answer is no: on every such domain there is an `F ∈ L¹` for which no solution lies in
`W^{1,1}_0(Ω)`.

The source also asks open-ended questions about regularity, and about solutions in
`W^{1,p}_0(Ω)` for `F ∈ Lᵖ`, `1 < p < ∞`. These are not part of this statement.

Choices made here:

* The statement assumes `2 ≤ n`. The source does not say this, but the answer is yes for
  `n = 1`: on an interval, take `u' = -F + C`, where `C` is the average of `F`.
* The source does not say which domain makes the answer negative. The statement is the
  stronger reading: a counterexample `F` exists on every bounded smooth domain.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure. A domain is a nonempty connected
  open set.
* Smooth boundary: near each boundary point, `Ω` is the set `{g < 0}` for a smooth function
  `g` whose derivative at that point is nonzero.
* `W^{1,1}_0(Ω)` is the closure of `C_c^∞(Ω)` in the `W^{1,1}(Ω)` norm. A member is given by
  a function `u` together with its gradient `Du`. Both are integrable on `Ω`, and they are the
  `L¹(Ω)` limits of `φ k` and `∇ (φ k)` for test functions `φ k`.
* The equation holds in the sense of distributions: `∫_Ω Du · ∇ψ = -∫_Ω F · ∇ψ` for every
  `ψ ∈ C_c^∞(Ω)`.
-/

namespace OMA.S_mo_299041

open MeasureTheory Filter Topology

/-- `Ω` has smooth boundary: it is locally a strict sublevel set of a smooth function with
nonzero derivative at the boundary point. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ fderiv ℝ g x ≠ 0 ∧
      Ω ∩ U = {y | y ∈ U ∧ g y < 0}

/-- `φ` belongs to `C_c^∞(Ω)`. -/
def IsTestFunction {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u`, with weak gradient `Du`, belongs to `W^{1,1}_0(Ω)`. -/
def MemW110 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IntegrableOn u Ω ∧ IntegrableOn Du Ω ∧
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, IsTestFunction Ω (φ k)) ∧
      Tendsto (fun k => ∫⁻ x in Ω, ‖φ k x - u x‖ₑ) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫⁻ x in Ω, ‖gradient (φ k) x - Du x‖ₑ) atTop (𝓝 0)

/-- `-Δu = div F` in the sense of distributions on `Ω`, where `Du` is the gradient of `u`. -/
def SolvesEquation {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Du F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction Ω ψ →
    ∫ x in Ω, inner ℝ (Du x) (gradient ψ x) = -∫ x in Ω, inner ℝ (F x) (gradient ψ x)

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
      ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IntegrableOn F Ω ∧
        ¬ ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
            (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          MemW110 Ω u Du ∧ SolvesEquation Ω Du F := by
  sorry

end OMA.S_mo_299041
