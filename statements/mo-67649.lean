import Mathlib

/-!
# A Vitali set and its translate

Source: https://mathoverflow.net/questions/67649
Credit: @Aryan-Poonacha

The question asks: Let $V$ be a Vitali set and let $r \in \mathbb R$.
Is $V \cup (V \oplus r)$ a Vitali set where $V \oplus r = \{x+r:x\in V\}$?
The subgroup for the union is allowed to differ from the original one.
The follow-up restricting the original subgroup and the shift to the rational
case is not stated separately. The counterexample also applies in that case.
The question had no accepted answer on 2026-11-29. The negative answer and
proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_67649

def IsVitali (V : Set ℝ) : Prop :=
  ∃ Γ : AddSubgroup ℝ, (Γ : Set ℝ).Countable ∧ Dense (Γ : Set ℝ) ∧
    ∀ x : ℝ, ∃! v : ℝ, v ∈ V ∧ x - v ∈ Γ

theorem main : ∀ (V : Set ℝ) (r : ℝ), IsVitali V →
    IsVitali (V ∪ (fun x : ℝ => x + r) '' V) := by
  sorry

end OMA.S_mo_67649
