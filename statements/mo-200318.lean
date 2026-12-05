import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Sobolev estimates for nearest-point projection

Source: user35593, https://mathoverflow.net/questions/200318 (CC BY-SA 3.0).

The domain and target are finite-dimensional real inner product spaces. A compact
embedded submanifold is locally flattened to a fixed linear subspace by smooth maps
with invertible derivative. The nearest-point projection is smooth on its given
open neighborhood. The conclusion concerns inputs on which it is defined.

The Sobolev jet is represented by its positive-order weak derivatives. We use their
equivalent local smooth approximation characterization: on compact subsets of the open
domain the function and all these derivatives are simultaneous L¹ limits of classical
smooth jets. Testing against compactly supported smooth functions gives the weak
derivative identities; conversely local mollification gives these approximants.
The derivatives themselves have the specified global Lᵖ integrability, including
p = ∞. Multilinear operator norms give equivalent finite-dimensional Sobolev norms.
-/

namespace OMA.S_mo_200318
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

def Embedded (M : Set F) : Prop :=
  ∃ L : Submodule ℝ F, ∀ a ∈ M, ∃ O : Set F, IsOpen O ∧ a ∈ O ∧
    ∃ φ : F → F, ContDiffOn ℝ ∞ φ O ∧ Function.Bijective (fderiv ℝ φ a) ∧
      ∀ y ∈ O, (y ∈ M ↔ φ y ∈ L)

abbrev Jet (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := (k : ℕ) → E → (E [×(k+1)]→L[ℝ] F)

variable [MeasurableSpace E] [BorelSpace E]

def Sobolev (μ : Measure E) (O : Set E) (p : ℝ≥0∞) (m : ℕ) (g : E → F)
    (J : Jet E F) : Prop :=
  MemLp g p (μ.restrict O) ∧
    (∀ k < m, MemLp (J k) p (μ.restrict O)) ∧
    ∀ K ⊆ O, IsCompact K → ∃ u : ℕ → E → F,
      (∀ n, ContDiffOn ℝ ∞ (u n) O) ∧
      Tendsto (fun n => eLpNorm (u n - g) 1 (μ.restrict K)) atTop (𝓝 0) ∧
      ∀ k < m, Tendsto (fun n => eLpNorm (iteratedFDeriv ℝ (k+1) (u n) - J k)
        1 (μ.restrict K)) atTop (𝓝 0)

noncomputable def orderDist (μ : Measure E) (p : ℝ≥0∞) (g h : E → F)
    (J H : Jet E F) : ℕ → ℝ
  | 0 => (eLpNorm (g-h) p μ).toReal
  | k+1 => (eLpNorm (J k-H k) p μ).toReal

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (M U : Set F) (P : F → F), IsCompact M → Embedded M → IsOpen U → M ⊆ U →
    ContDiffOn ℝ ∞ P U →
    (∀ y ∈ U, P y ∈ M ∧ ∀ z ∈ M, dist y (P y) ≤ dist y z ∧
      (dist y (P y) = dist y z → z = P y)) →
    ∀ (p : ℝ≥0∞) (m : ℕ), 1 ≤ p → (Module.finrank ℝ E : ℝ) * (p⁻¹).toReal < m →
    ∀ (f : E → F) (Jf : Jet E F), Sobolev μ Ω p m f Jf →
    (∀ᵐ x ∂μ.restrict Ω, f x ∈ M) →
    ∃ C h : ℝ, 0 < C ∧ 0 < h ∧ ∀ (g₁ g₂ : E → F) (J₁ J₂ : Jet E F),
      Sobolev μ Ω p m g₁ J₁ → Sobolev μ Ω p m g₂ J₂ →
      (∀ᵐ x ∂μ.restrict Ω, g₁ x ∈ U ∧ g₂ x ∈ U) →
      (∑ k ∈ Finset.range (m+1), orderDist (μ.restrict Ω) p g₁ f J₁ Jf k) ≤ h →
      (∑ k ∈ Finset.range (m+1), orderDist (μ.restrict Ω) p g₂ f J₂ Jf k) ≤ h →
      ∀ l ≤ m, ∃ D : Jet E F, Sobolev μ Ω p l (P ∘ g₁ - P ∘ g₂) D ∧
        orderDist (μ.restrict Ω) p (P ∘ g₁ - P ∘ g₂) 0 D 0 l ≤
          C * orderDist (μ.restrict Ω) p g₁ g₂ J₁ J₂ l := by
  sorry

end OMA.S_mo_200318
