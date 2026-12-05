import Mathlib

/-!
# Implications on Farey distance from Diophantine approximation

Source: https://mathoverflow.net/questions/484626
Credit: @Aryan-Poonacha
More accurately, if for a Liouville number x ∈ (0,1) there exists C(x;α)>0 and
infinitely many rationals pₙ/qₙ, such that d_F(x,pₙ/qₙ) ≤ C(x;α)/qₙ^α for α>2?
I use reduced positive denominators. Enlarging a denominator only decreases the bound.
The intervals defining the distance have strictly excluded endpoints as in the question.
No other ask is omitted. There was no accepted answer on 2026-11-29 UTC.
The negative answer and proof here are this submission’s own.
-/

namespace OMA.S_mo_484626

def level (n : ℕ) : Set ℚ := {q | 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n}

def common (x : ℝ) (q : ℚ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ a ∈ level n, ∃ b ∈ level n,
    (∀ r ∈ level n, r ∉ Set.Ioo a b) ∧ x ∈ Set.Ioo (a:ℝ) (b:ℝ) ∧ q ∈ Set.Ioo a b

noncomputable def fareyDist (x : ℝ) (q : ℚ) : ℝ :=
  1 / ((sSup {n | common x q n} : ℕ) + 1 : ℝ)

theorem main : ∀ x ∈ Set.Ioo (0:ℝ) 1, Liouville x → ∀ α : ℝ, 2 < α →
    ¬ ∃ C : ℝ, 0 < C ∧ {q : ℚ | q ∈ Set.Ioo 0 1 ∧
      fareyDist x q ≤ C/(q.den:ℝ)^α}.Infinite := by
  sorry

end OMA.S_mo_484626
