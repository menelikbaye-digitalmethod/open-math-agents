import Mathlib

/-! Various Hardy–Littlewood Tauberian theorems. Source: https://mathoverflow.net/questions/247706 -/

open Filter
open scoped Topology BigOperators

namespace OMA.S_mo_247706

def PowerHyp (a : ℕ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ => a n * x ^ n)) ∧
  Tendsto (fun x : ℝ => (1-x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 1)

def LaplaceHyp (a : ℕ → ℝ) : Prop :=
  (∀ y > (0 : ℝ), Summable (fun n : ℕ => a n * Real.exp (-(n : ℝ) * y))) ∧
  Tendsto (fun y : ℝ => y * ∑' n : ℕ, a n * Real.exp (-(n : ℝ) * y)) (𝓝[>] 0) (𝓝 1)

def PartialHyp (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n+1), a k) / (n : ℝ)) atTop (𝓝 1)

def LambertHyp (a : ℕ → ℝ) (A : ℝ) : Prop :=
  (∀ n : ℕ, -1 < ((n+1 : ℕ) : ℝ) * a n) ∧
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable
    (fun n : ℕ => a n * ((n+1 : ℕ) : ℝ) * x^(n+1) / (1-x^(n+1)))) ∧
  Tendsto (fun x : ℝ => (1-x) * ∑' n : ℕ,
    a n * ((n+1 : ℕ) : ℝ) * x^(n+1) / (1-x^(n+1))) (𝓝[<] 1) (𝓝 A)

/-- The proposed package of Tauberian assertions, using asymptotic readings
of A and B and indexing C from the first positive integer. -/
theorem main :
    (∀ a : ℕ → ℝ, PowerHyp a ↔ LaplaceHyp a) ∧
    (∀ a : ℕ → ℝ, PowerHyp a → PartialHyp a) ∧
    (∀ a : ℕ → ℝ, LaplaceHyp a → PartialHyp a) ∧
    (∀ (a : ℕ → ℝ) (A : ℝ), LambertHyp a A →
      Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, a n) atTop (𝓝 A)) := by sorry

end OMA.S_mo_247706
