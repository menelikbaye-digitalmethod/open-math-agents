import Mathlib

/-!
# Further undetermined subspaces of the real line (MathOverflow 343726)

Adding an arbitrary meagre subset of the real line to a dense undetermined
subspace gives another undetermined subspace. For example, start with a
Bernstein set and add a countable union of Cantor sets chosen so that every
nonempty open interval contains one of them. Every nonempty open subspace
of the example contains a Cantor space, whereas a Bernstein set contains none.

For a dense subspace X of the line we present its nonempty relatively open
moves by nonempty ambient open sets. A move U represents U ∩ X. All legal
relative moves can be lifted: inside the preceding ambient move, intersect
that move with any open representative of the new relative move. Conversely,
tracing an ambient play on X gives a legal relative play with precisely the
same payoff. These two history-dependent procedures transfer strategies.
-/
namespace OMA.S_mo_343726

abbrev Move := {U : Set ℝ // IsOpen U ∧ U.Nonempty}

/-- A reply may depend on the complete list of previous opposing moves and
on the current opposing move. Its own previous moves are thereby determined. -/
abbrev Strategy := (n : ℕ) → (Fin n → Move) → Move → Move

def Legal (s : Strategy) : Prop :=
  ∀ n h U, (s n h U).val ⊆ U.val

def reply (s : Strategy) (u : ℕ → Move) (n : ℕ) : Move :=
  s n (fun j => u j.val) (u n)

/-- I chooses the first open set, then responds to each of II's moves. -/
def FirstWins (X : Set ℝ) : Prop :=
  ∃ (first : Move) (s : Strategy), Legal s ∧
    ∀ b : ℕ → Move, (b 0).val ⊆ first.val →
      (∀ n, (b (n+1)).val ⊆ (reply s b n).val) →
      ¬ ∃ x ∈ X, ∀ n, x ∈ (b n).val

/-- II replies to each of I's moves, including the first one. -/
def SecondWins (X : Set ℝ) : Prop :=
  ∃ s : Strategy, Legal s ∧ ∀ a : ℕ → Move,
    (∀ n, (a (n+1)).val ⊆ (reply s a n).val) →
    ∃ x ∈ X, ∀ n, x ∈ (reply s a n).val

def Undetermined (X : Set ℝ) : Prop := ¬ FirstWins X ∧ ¬ SecondWins X

theorem main : ∀ B D : Set ℝ, Dense B → Undetermined B → IsMeagre D →
    Dense (B ∪ D) ∧ Undetermined (B ∪ D) := by
  sorry

end OMA.S_mo_343726
