import Mathlib

/-!
# MathOverflow 445306: approximating the weak Laplacian by smooth functions

Source: https://mathoverflow.net/questions/445306

Let `Ω ⊆ ℝ^N` be a bounded Lipschitz domain, let `h ∈ H¹(Ω)` have weak Laplacian
`Δh ∈ L²(Ω)`, and let `f_k ∈ C^∞(Ω)` with `f_k → h` in `H¹(Ω)`. The question asks
whether then `∫_Ω g Δf_k → ∫_Ω g Δh` for every `g ∈ H¹(Ω)`.

Translation choices.
* `ℝ^N` is `EuclideanSpace ℝ (Fin N)` with `N = n + 1 ≥ 1`.
* A bounded Lipschitz domain is a bounded, open, connected set such that near every boundary
  point `p`, after a rigid motion `x ↦ A (x - p)` (`A` a linear isometry), the set is the
  part of a box `{|y'| < r, |y_N| < a}` lying strictly above the graph of a Lipschitz
  function `γ` of the first `n` coordinates with `|γ| < a / 2` on the base of the box
  (Grisvard, Definition 1.2.1.1, up to orientation).
* Test functions are smooth, compactly supported functions with support inside `Ω`.
* `u ∈ H¹(Ω)` with weak partial derivatives `G i` means `u, G i ∈ L²(Ω)` and
  `∫_Ω u ∂ᵢφ = -∫_Ω (G i) φ` for all test functions `φ`.
* `L` is the weak Laplacian of `h` if `∫_Ω h Δφ = ∫_Ω L φ` for all test functions `φ`.
  `Δ` is Mathlib's Laplacian (sum of pure second partial derivatives).
* `f_k → h` in `H¹(Ω)` means the `L²(Ω)` norms of `f_k - h` and of `∂ᵢ f_k - ∂ᵢ h`
  (for every `i`) tend to zero.
* For the integrals `∫_Ω g Δf_k` to make sense, we assume `g Δf_k` is integrable on `Ω`
  for every `k`. (`g · Δh` is automatically integrable since both factors are in `L²`.)
-/

namespace OMA.S_mo_445306

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff

/-- The standard basis vector `e i` of `ℝ^N`. -/
noncomputable abbrev basisVec {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single i 1

/-- Bounded Lipschitz domain in `ℝ^(n+1)`: bounded, open, connected, and locally (after a
rigid motion sending the boundary point to `0`) the region strictly above a Lipschitz graph
over the first `n` coordinates. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (γ : (Fin n → ℝ) → ℝ) (K : NNReal) (r a : ℝ),
    0 < r ∧ 0 < a ∧ LipschitzWith K γ ∧
    (∀ z : Fin n → ℝ, (∀ i, |z i| < r) → |γ z| < a / 2) ∧
    ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i : Fin n, |A (x - p) (Fin.castSucc i)| < r) → |A (x - p) (Fin.last n)| < a →
      (x ∈ Ω ↔ γ (fun i => A (x - p) (Fin.castSucc i)) < A (x - p) (Fin.last n))

/-- Test functions on `Ω`: smooth, compactly supported, with support inside `Ω`. -/
def IsTestFunction {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `v` is the weak partial derivative of `u` in direction `i` on `Ω`. -/
def IsWeakPartialDeriv {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N) (v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ φ, IsTestFunction Ω φ →
    ∫ x in Ω, u x * fderiv ℝ φ x (basisVec i) = -∫ x in Ω, v x * φ x

/-- `u ∈ H¹(Ω)` with weak partial derivatives `G i`. -/
def IsH1 {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (G i) 2 (volume.restrict Ω) ∧ IsWeakPartialDeriv Ω u i (G i)

/-- `L` is the weak (distributional) Laplacian of `u` on `Ω`. -/
def IsWeakLaplacian {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u L : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ φ, IsTestFunction Ω φ → ∫ x in Ω, u x * Δ φ x = ∫ x in Ω, L x * φ x

/-- The MathOverflow question, stated as the claim that the answer is yes. -/
theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    IsBoundedLipschitzDomain Ω →
    ∀ (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Dh : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      IsH1 Ω h Dh → MemLp L 2 (volume.restrict Ω) → IsWeakLaplacian Ω h L →
    ∀ f : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ, (∀ k, ContDiffOn ℝ ∞ (f k) Ω) →
      Tendsto (fun k => eLpNorm (fun x => f k x - h x) 2 (volume.restrict Ω)) atTop (𝓝 0) →
      (∀ i, Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (f k) x (basisVec i) - Dh i x) 2
        (volume.restrict Ω)) atTop (𝓝 0)) →
    ∀ (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Dg : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      IsH1 Ω g Dg →
      (∀ k, IntegrableOn (fun x => g x * Δ (f k) x) Ω) →
      Tendsto (fun k => ∫ x in Ω, g x * Δ (f k) x) atTop (𝓝 (∫ x in Ω, g x * L x)) := by
  sorry

end OMA.S_mo_445306
