import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace OMA.S_mo_81674

abbrev Square (n : ℕ) := Fin n × Fin n

/-- The line with equation a x + b y = c and nonzero normal vector. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  normal_ne_zero : a ≠ 0 ∨ b ≠ 0

/-- A line cuts a square if it meets its interior. -/
def Cuts {n : ℕ} (l : Line) (s : Square n) : Prop :=
  ∃ x y : ℝ, (s.1.val : ℝ) < x ∧ x < (s.1.val : ℝ) + 1 ∧
    (s.2.val : ℝ) < y ∧ y < (s.2.val : ℝ) + 1 ∧ l.a * x + l.b * y = l.c

def Legal {n : ℕ} (l : Line) (remaining : Finset (Square n)) : Prop :=
  (∃ s ∈ remaining, Cuts l s) ∧ ∀ s, Cuts l s → s ∈ remaining

/-- A strategy certificate for the mover when true, or for the opponent when false. -/
inductive Forces {n : ℕ} : Bool → Finset (Square n) → Line → Prop
  | move {remaining prior s next} :
      s ∈ remaining → Cuts prior s → Legal next (remaining.erase s) →
      Forces false (remaining.erase s) next → Forces true remaining prior
  | reply {remaining prior} :
      (∀ s ∈ remaining, Cuts prior s → ∀ next, Legal next (remaining.erase s) →
        Forces true (remaining.erase s) next) → Forces false remaining prior

/-- Alice has a winning opening or Bob has a winning reply strategy for every legal opening. -/
theorem main :
    ∀ n : ℕ, let grid : Finset (Square n) := Finset.univ
    (∃ first : Line, Legal first grid ∧ Forces false grid first) ∨
      (∀ first : Line, Legal first grid → Forces true grid first) := by
  sorry

end OMA.S_mo_81674
