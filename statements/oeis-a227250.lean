import Mathlib

/-!
# A227250: Binary labeled two-colored trees with n leaves avoiding the easiest 6-pattern set

Source: https://oeis.org/A227250
Credit: @marcusbuffett

Conjecture (Vaclav Kotesovec, Jun 15 2015), recorded in A227250: the e.g.f. (for offset 0)
satisfies A'(x) = 1 + A(x)^3 with A(0) = 1.

The definitions below follow the companion entry https://oeis.org/A258969, where the same
conjecture is recorded.

Sources: https://oeis.org/A258969 and https://oeis.org/A227250.

We use the first six-pattern set in A227250. At each fork of a shuffle tree
the smallest leaf label is in the left subtree. The label of a subtree in a
pattern is the smallest label below it (Dotsenko, *Pattern avoidance in
labelled trees*, §2.1). Shifting all labels down by one gives `List.range n`.
-/

namespace OMA.S_oeis_a227250

inductive Color where
  | black | white

inductive Tree where
  | leaf (label : ℕ)
  | fork (color : Color) (left right : Tree)

def Tree.labels : Tree → List ℕ
  | .leaf i => [i]
  | .fork _ l r => l.labels ++ r.labels

def Tree.least : Tree → ℕ
  | .leaf i => i
  | .fork _ l r => min l.least r.least

/-- The forbidden left-child patterns at a fork. When the colors agree and
are black, both relative orders of the other two labels are forbidden. -/
def badLeft : Color → Tree → Tree → Prop
  | .black, .fork .black _ _, _ => True
  | .black, .fork .white _ v, r => r.least < v.least
  | .white, .fork .black _ v, r => v.least < r.least
  | _, _, _ => False

/-- Both possible colors of a right fork give a forbidden pattern at a black fork. -/
def badRight : Color → Tree → Prop
  | .black, .fork _ _ _ => True
  | _, _ => False

def Tree.admissible : Tree → Prop
  | .leaf _ => True
  | .fork c l r => l.least < r.least ∧ ¬ badLeft c l r ∧ ¬ badRight c r ∧
      l.admissible ∧ r.admissible

noncomputable def a227250 (n : ℕ) : ℕ :=
  Nat.card {t : Tree // t.labels.Perm (List.range n) ∧ t.admissible}

/-- A258969 is the sequence of exponential coefficients of the formal
solution with constant term one. Its index starts at zero. -/
theorem main :
    ∀ A : PowerSeries ℚ, PowerSeries.coeff 0 A = 1 →
      PowerSeries.derivative ℚ A = 1 + A ^ 3 →
      ∀ n : ℕ, (a227250 (n + 1) : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n A := by
  sorry

end OMA.S_oeis_a227250
