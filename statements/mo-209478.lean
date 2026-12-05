import Mathlib
/-! # MLE and CRLB with mismatched likelihoods
Source: https://mathoverflow.net/questions/209478 -/
namespace OMA.S_mo_209478
noncomputable section
/-- The parameter space is `{0,M}` in the real line; the observation is a bit. -/
def par (M : ℝ) : Set ℝ := {0,M}
def grid (M : ℝ) (j : Bool) : ℝ := if j then M else 0
def p (e : ℝ) (x : Bool) (θ : ℝ) : ℝ := if x = decide (θ ≠ 0) then 1/2 + e else 1/2 - e
def L (e : ℝ) (x : Bool) (θ : ℝ) := Real.log (p e x θ)
def s (x : Bool) : ℝ := if x then 1 else -1
def a (e : ℝ) := (Real.log (1/2+e) + Real.log (1/2-e))/2
def b (e : ℝ) := (Real.log (1/2+e) - Real.log (1/2-e))/2
def cut (e : ℝ) (_ : Bool) (_ : ℝ) := a e
def mle (M : ℝ) (x : Bool) := grid M x
def approxMLE (_ : Bool) : ℝ := 0
def Maximizes (M : ℝ) (f : Bool → ℝ → ℝ) (x : Bool) (θ : ℝ) := θ ∈ par M ∧ ∀ z ∈ par M, f x z ≤ f x θ
/-- A normalized two-point model with an explicit uniform-weight rank-one truncation, and a scalar finite-sample information inequality for estimating a working-score target under the true sampling law `P`. -/
theorem main :
 (∀ d : ℝ, 0 < d → ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
 (∀ θ, (∑ x : Bool, p e x θ) = 1 ∧ ∀ x, 0 < p e x θ) ∧
 (∑ x : Bool, s x) = 0 ∧ (∑ x : Bool, (s x)^2)/2 = 1 ∧
 (b e)^2 < (a e)^2 ∧ 1-d < (a e)^2 / ((a e)^2 + (b e)^2) ∧
 ∀ R : ℝ, ∃ M : ℝ, 0 < M ∧
 (∀ x j, L e x (grid M j) = cut e x (grid M j) + b e * s x * s j) ∧
 (∑ x : Bool, ∑ j : Bool, (L e x (grid M j))^2)/4 = (a e)^2 + (b e)^2 ∧
 (∀ x, Maximizes M (L e) x (mle M x) ∧ (∀ z, Maximizes M (L e) x z → z = mle M x) ∧ Maximizes M (cut e) x (approxMLE x)) ∧
 R < |approxMLE true - mle M true|) ∧
 (∀ {X : Type} [Fintype X] (P : ℝ → X → ℝ) (ell : X → ℝ → ℝ) (g : ℝ → ℝ) (T : X → ℝ) (t : ℝ),
 (∀ u, ∑ x, P u x = 1) → (∀ x, 0 < P t x) → (∀ x, DifferentiableAt ℝ (fun u => P u x) t) → DifferentiableAt ℝ g t →
 (∀ x, DifferentiableAt ℝ (deriv (ell x)) (g t)) →
 (∀ᶠ u in nhds t, (∑ x, P u x * deriv (ell x) (g u)) = 0) →
 (∀ᶠ u in nhds t, (∑ x, P u x * T x) = g u) →
 let I := ∑ x, (deriv (fun u => P u x) t)^2 / P t x
 let A := -(∑ x, P t x * deriv (deriv (ell x)) (g t))
 let C := ∑ x, deriv (fun u => P u x) t * deriv (ell x) (g t)
 0 < I → A ≠ 0 → deriv g t = C/A ∧ C^2 / (A^2*I) ≤ ∑ x, P t x * (T x - g t)^2) := by sorry
end
end OMA.S_mo_209478
