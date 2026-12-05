import Mathlib

/-!
# Tent functions for totally positive log-concave density estimation

The tent-function conjecture in the abstract and Section 5 of Robeva,
Sturmfels, Tran and Uhler, https://arxiv.org/html/1806.10120.
This states the asserted shape whenever the weighted maximum likelihood
estimate exists, for both of the density classes in (1.2) and (1.3).
The likelihood is written in product form so a density that vanishes at
a sample point has likelihood zero. Densities are identified almost
everywhere, as in Theorem 1.1.
-/

namespace OMA.S_arxiv_1806_10120

open MeasureTheory
open scoped BigOperators

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Density (d : ℕ) := Space d → ℝ

def IsLogConcaveDensity {d : ℕ} (f : Density d) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x) = 1 ∧
    ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (f x) t * Real.rpow (f y) (1 - t) ≤ f (t • x + (1 - t) • y)

def IsMTP2 {d : ℕ} (f : Density d) : Prop :=
  ∀ x y, f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)

def IsLogLNaturalConcave {d : ℕ} (f : Density d) : Prop :=
  ∀ (x y : Space d) (t : ℝ), 0 ≤ t →
    f x * f y ≤ f ((x + fun _ => t) ⊓ y) * f (x ⊔ (y - fun _ => t))

noncomputable def likelihood {d n : ℕ} (X : Fin n → Space d) (w : Fin n → ℝ)
    (f : Density d) : ℝ :=
  ∏ i, Real.rpow (f (X i)) (w i)

/-- The exponential of a tent is zero off the convex hull of its poles
and takes the maximum of the exponentiated lifted heights at each point. -/
noncomputable def tentDensity {d k : ℕ} (poles : Fin k → Space d)
    (heights : Fin k → ℝ) (x : Space d) : ℝ :=
  sSup ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
    (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = x ∧
      r = Real.exp (∑ i, coeff i * heights i)})

def HasTentForm {d : ℕ} (f : Density d) : Prop :=
  ∃ (k : ℕ) (poles : Fin k → Space d) (heights : Fin k → ℝ),
    f =ᵐ[volume] tentDensity poles heights

def MLEHasTentForm {d n : ℕ} (X : Fin n → Space d) (w : Fin n → ℝ)
    (shape : Density d → Prop) : Prop :=
  ∀ f, IsLogConcaveDensity f → shape f →
    (∀ g, IsLogConcaveDensity g → shape g → likelihood X w g ≤ likelihood X w f) →
      HasTentForm f

theorem main : ∀ (d n : ℕ) (X : Fin n → Space d) (w : Fin n → ℝ),
    (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    MLEHasTentForm X w IsMTP2 ∧ MLEHasTentForm X w IsLogLNaturalConcave := by
  sorry

end OMA.S_arxiv_1806_10120
