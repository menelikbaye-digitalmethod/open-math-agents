import Mathlib
/-! # Conformal Transformations that are Ricci Positive Invariant
https://mathoverflow.net/questions/260961

Test the Ricci tensor in smooth parametrizations regular at the test point
(the inverse function theorem makes these local coordinates). Smooth maps
from the model space suffice: any chart inverse can locally be precomposed
with a smooth cutoff into a small coordinate ball. Pull the metric itself
back by the tangent map, before taking any coordinate derivatives.
-/
namespace OMA.S_mo_260961
open scoped Manifold ContDiff
noncomputable section
abbrev E (n : ℕ) := Fin n → ℝ
abbrev Coeff (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ
def D {n : ℕ} (i : Fin n) (f : E n → ℝ) (x : E n) := fderiv ℝ f x (Pi.single i 1)
def gamma {n : ℕ} (g : Coeff n) (k i j : Fin n) (x : E n) := (∑ l, (g x)⁻¹ k l * (D i (fun z => g z l j) x + D j (fun z => g z i l) x - D l (fun z => g z i j) x)) / 2
def ric {n : ℕ} (g : Coeff n) (x : E n) (i j : Fin n) := ∑ k, (D k (gamma g k i j) x - D j (gamma g k i k) x + ∑ l, (gamma g k k l x * gamma g l i j x - gamma g k j l x * gamma g l i k x))
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
abbrev Tensor (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] := (p : M) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,E n) p)
def coeff (g : Tensor n M) (s : E n → M) : Coeff n := fun x i j => g (s x) (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) s x (Pi.single i 1)) (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) s x (Pi.single j 1))
def positive (g : Tensor n M) := ∀ (s : E n → M), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ s → ∀ x, Function.Bijective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) s x) → ∀ v : E n, v ≠ 0 → 0 < ∑ i, ∑ j, v i * ric (coeff g s) x i j * v j
def pb (F : Diffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) M M ∞) (g : Tensor n M) : Tensor n M := fun p => (g (F p)).compl₁₂ (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) F p).toLinearMap (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) F p).toLinearMap
theorem main : ∀ (_ : 0 < n) [IsManifold 𝓘(ℝ,E n) ∞ M] (g : Tensor n M) (_ : ∀ p, (g p).IsSymm ∧ (g p).Nondegenerate) (_ : ∀ (s : E n → M), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ s → ∀ i j, ContDiff ℝ ∞ (fun x => coeff g s x i j)) (F : Diffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) M M ∞), positive g ↔ positive (pb F g) := by sorry
end
end OMA.S_mo_260961
