import Mathlib

/-!
# A global representation of the fractional logistic solution

Source: https://arxiv.org/abs/2105.00779, abstract and Section 4.2.
Credit: @marcusbuffett

The Caputo initial value problem is expressed in both its Volterra form and
the Laplace-transform form of equation (2.7). The formula is an absolutely
convergent series of explicit nested quadratures for every nonnegative time.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace OMA.S_arxiv_2105_00779

def logistic (x : ℝ) : ℝ := x * (1 - x)

def clippedLogistic (x : ℝ) : ℝ := logistic (max 0 (min 1 x))

def kernel (α r : ℝ) : ℝ := r ^ (α - 1) / Real.Gamma α

def fractionalIntegral (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioo 0 t, kernel α r * f (t - r)

def quadrature (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  c + fractionalIntegral α (clippedLogistic ∘ f) t

/-- Differences of successive quadratures, indexed from the constant initial iterate. -/
def terms (α c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (quadrature α c)^[n + 1] (fun _ => c) t -
    (quadrature α c)^[n] (fun _ => c) t

def globalFormula (α c t : ℝ) : ℝ := c + ∑' n, terms α c n t

def IsLogisticSolution (α c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧
    (∀ t ≥ 0, u t ∈ Icc 0 1) ∧
    ∀ t ≥ 0, u t = c + fractionalIntegral α (logistic ∘ u) t

def laplace (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * f t

/-- The identity for the Laplace transform of the Caputo derivative in equation (2.7). -/
def IsCaputoSolution (α c : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = c ∧ ∀ p > 0,
    p ^ α * (laplace p u - c / p) = laplace p (logistic ∘ u)

theorem main :
    ∀ α c : ℝ, 0 < α → α < 1 → 0 < c → c < 1 →
      IsLogisticSolution α c (globalFormula α c) ∧
      IsCaputoSolution α c (globalFormula α c) ∧
      (∀ t ≥ 0, Summable (fun n => ‖terms α c n t‖)) ∧
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        ‖globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t‖ ≤
          Real.exp ((2 : ℝ) ^ (1 / α) * t) * (1 / 2 : ℝ) ^ n) ∧
      ∀ u : ℝ → ℝ, IsLogisticSolution α c u → EqOn u (globalFormula α c) (Ici 0) := by
  sorry

end OMA.S_arxiv_2105_00779
