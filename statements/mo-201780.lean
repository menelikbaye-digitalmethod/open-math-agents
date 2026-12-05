import Mathlib

/-! # Constrained vs Unconstrained Optimization
https://mathoverflow.net/questions/201780

An equivalent exact-penalty reformulation can introduce a strict nonglobal
local minimum even when every local minimum of the original is global. -/
namespace OMA.S_mo_201780

def g (x : ℝ) := x * ((x - 4)^2 + 6)
def feasible (x : ℝ) := -1 ≤ x ∧ g x ≤ 0
def penalized (x : ℝ) := -x + max 0 (g x)

def LocalMin (f : ℝ → ℝ) (D : ℝ → Prop) (x : ℝ) :=
  D x ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, D y → |y-x| < ε → f x ≤ f y

def GlobalMin (f : ℝ → ℝ) (D : ℝ → Prop) (x : ℝ) :=
  D x ∧ ∀ y, D y → f x ≤ f y

theorem main :
  (∀ x, LocalMin (fun t => -t) feasible x → GlobalMin (fun t => -t) feasible x) ∧
  (∀ x, GlobalMin (fun t => -t) feasible x ↔ GlobalMin penalized (fun t => -1 ≤ t) x) ∧
  (∃ x : ℝ, -1 ≤ x ∧ ¬ GlobalMin penalized (fun t => -1 ≤ t) x ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, -1 ≤ y → y ≠ x → |y-x| < ε → penalized x < penalized y) := by sorry

end OMA.S_mo_201780
