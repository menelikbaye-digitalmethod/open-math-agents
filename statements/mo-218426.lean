import Mathlib
/-! # Maximum-likelihood estimation for univariate responses from multivariate data
Source: https://mathoverflow.net/questions/218426

The proposed framework is conditional density estimation by conditional maximum
likelihood, also called distributional regression. The general construction
below takes any family of scalar densities and any class of parameter maps
from finite feature vectors. It produces normalized predictive densities and
normalized joint densities for conditionally independent responses, and proves
that the joint-density MLE is exactly the maximizer of the proposed objective.
Gaussian linear regression is an explicit example with least-squares fitting.
Positivity at the observations is imposed to use real rather than extended-real
logarithms. No assertion that every arbitrary class admits an MLE is intended.
-/
namespace OMA.S_mo_218426
noncomputable section
open ProbabilityTheory
abbrev Vec (m : ℕ) := Fin m → ℝ
def likelihood {m n k : ℕ} (x : Fin n → Vec m) (y : Fin n → ℝ)
    (f : Vec k → ℝ → ℝ) (θ : Vec m → Vec k) : ℝ := ∏ i, f (θ (x i)) (y i)
def score {m n k : ℕ} (x : Fin n → Vec m) (y : Fin n → ℝ)
    (f : Vec k → ℝ → ℝ) (θ : Vec m → Vec k) : ℝ := ∑ i, Real.log (f (θ (x i)) (y i))
def density {m : ℕ} (v : NNReal) (b u : Vec m) (z : ℝ) := gaussianPDFReal (∑ j, b j * u j) v z
def rss {m n : ℕ} (x : Fin n → Vec m) (y : Fin n → ℝ) (b : Vec m) := ∑ i, (y i - ∑ j, b j * x i j)^2
def ll {m n : ℕ} (x : Fin n → Vec m) (y : Fin n → ℝ) (v : NNReal) (b : Vec m) := ∑ i, Real.log (density v b (x i) (y i))
theorem main : ∀ (m n : ℕ) (x : Fin n → Vec m) (y : Fin n → ℝ),
    (∀ (k : ℕ) (f : Vec k → ℝ → ℝ) (Θ : Set (Vec m → Vec k)),
      (∀ t, Measurable (f t) ∧ (∀ z, 0 ≤ f t z) ∧ ∫ z : ℝ, f t z = 1) →
      (∀ θ ∈ Θ, ∀ i, 0 < f (θ (x i)) (y i)) →
      ∀ θ ∈ Θ,
        (∀ u : Vec m, Measurable (f (θ u)) ∧ (∀ z, 0 ≤ f (θ u) z) ∧ ∫ z : ℝ, f (θ u) z = 1) ∧
        (∀ z, 0 ≤ likelihood x z f θ) ∧
        (∫ z : Fin n → ℝ, likelihood x z f θ = 1) ∧
        Real.log (likelihood x y f θ) = score x y f θ ∧
        ((∀ η ∈ Θ, likelihood x y f η ≤ likelihood x y f θ) ↔
         (∀ η ∈ Θ, score x y f η ≤ score x y f θ))) ∧
    (∀ (v : NNReal), 0 < v →
      (∀ b u : Vec m, ∫ z : ℝ, density v b u z = 1) ∧
      (∀ b, ll x y v b = (n : ℝ) * Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ - rss x y b / (2 * (v : ℝ))) ∧
      (∀ b, (∀ c, ll x y v c ≤ ll x y v b) ↔ (∀ c, rss x y b ≤ rss x y c))) := by sorry
end
end OMA.S_mo_218426
