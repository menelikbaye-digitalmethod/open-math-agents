import Mathlib

/-! # How to model how players affect each others in a cooperative game?
https://mathoverflow.net/questions/239562

Use the change in a player's Shapley payoff upon including a partner. These changes define an undirected weighted network (balanced contributions), with an explicit coalition-interaction formula. -/
namespace OMA.S_mo_239562
open Finset
variable {P : Type*} [DecidableEq P]
/-- Weight of a predecessor coalition of size k among m other players. -/
noncomputable def w (m k : ℕ) : ℝ := (k.factorial : ℝ) * (m-k).factorial / (m+1).factorial
/-- Shapley payoff to i, where s is the set of other players. -/
noncomputable def payoff (v : Finset P → ℝ) (s : Finset P) (i : P) : ℝ := ∑ t ∈ s.powerset, w s.card t.card * (v (insert i t) - v t)
/-- Edge score in the presence of background players s. -/
noncomputable def edge (v : Finset P → ℝ) (s : Finset P) (i j : P) : ℝ := ∑ t ∈ s.powerset, w (s.card+1) (t.card+1) * (v (insert i (insert j t)) - v (insert i t) - v (insert j t) + v t)
theorem main : ∀ (v : Finset P → ℝ) (s : Finset P) (i j : P), i ≠ j → i ∉ s → j ∉ s →
  payoff v (insert j s) i - payoff v s i = edge v s i j ∧
  payoff v (insert i s) j - payoff v s j = edge v s i j := by sorry
end OMA.S_mo_239562
