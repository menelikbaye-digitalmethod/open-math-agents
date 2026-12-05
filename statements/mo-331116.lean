import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Learning a uniformly random balanced coloring with item–color equality queries

Source: https://mathoverflow.net/questions/331116, CC BY-SA. Credit: @davidNbreslauer.

There are n labelled items, m colors, and s items of each color. All balanced colorings
are equally likely. At an internal node the strategy chooses an item and a color. Its
next decision depends on the yes/no response. A color is undetermined after a transcript
when two consistent assignments disagree about it. A guessing rule may propose an
entire coloring, including values it cannot certify.

For m ≥ 2, at most nm/8 queries leave at least n/2 colors undetermined in expectation.
Any transcript-based guessing rule also makes at least n/4 errors on average.
The one-color case mentioned in the source discussion has no uncertainty.
-/


namespace OMA.S_mo_331116
abbrev Coloring (n m : ℕ) := Fin n → Fin m

def worlds (n m s : ℕ) : Finset (Coloring n m) :=
  Finset.univ.filter fun a => ∀ c, (Finset.univ.filter fun i => a i = c).card = s

def yes {n m : ℕ} (W : Finset (Coloring n m)) (i : Fin n) (c : Fin m) := W.filter fun a => a i = c

def no {n m : ℕ} (W : Finset (Coloring n m)) (i : Fin n) (c : Fin m) := W.filter fun a => a i ≠ c

def uncertain {n m : ℕ} (W : Finset (Coloring n m)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ a ∈ W, ∃ b ∈ W, a i ≠ b i

inductive Strategy (n m : ℕ) : ℕ → Type
  | stop : Strategy n m 0
  | ask {q} (i : Fin n) (c : Fin m) (hit miss : Strategy n m q) : Strategy n m (q+1)

def remaining {n m q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m))
    (a : Coloring n m) : Finset (Coloring n m) := match T with
  | .stop => W
  | .ask i c hit miss =>
    if a i = c then remaining hit (yes W i c) a else remaining miss (no W i c) a

def totalUnknown {n m q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m)) : ℕ :=
  ∑ a ∈ W, (uncertain (remaining T W a)).card
end OMA.S_mo_331116

namespace OMA.S_mo_331116
def history {n m q : ℕ} (T : Strategy n m q) (a : Coloring n m) : List Bool := match T with
  | .stop => []
  | .ask i c hit miss => if a i = c then true :: history hit a else false :: history miss a

def mistakes {n m : ℕ} (a g : Coloring n m) : ℕ := (Finset.univ.filter fun i => g i ≠ a i).card

def totalWrong {n m q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m))
    (g : List Bool → Coloring n m) : ℕ := ∑ a ∈ W, mistakes a (g (history T a))
end OMA.S_mo_331116

namespace OMA.S_mo_331116
open Finset
variable {n m s q : ℕ}

def expectedUnknown (T : Strategy n m q) (s : ℕ) : ℚ :=
  (totalUnknown T (worlds n m s) : ℚ) / (worlds n m s).card

def expectedWrong (T : Strategy n m q) (s : ℕ) (g : List Bool → Coloring n m) : ℚ :=
  (totalWrong T (worlds n m s) g : ℚ) / (worlds n m s).card
end OMA.S_mo_331116

namespace OMA.S_mo_331116
theorem main :
    (∀ n m s q (T : Strategy n m q), n = m*s → 2 ≤ m → 0 < s →
      (worlds n m s).Nonempty ∧
      ((n:ℚ) ≤ expectedUnknown T s + 4*q/m ∧
        ∀ g, (n:ℚ) ≤ 2*expectedWrong T s g + 4*q/m) ∧
      (8*q ≤ n*m → (n:ℚ)/2 ≤ expectedUnknown T s ∧
        ∀ g, (n:ℚ)/4 ≤ expectedWrong T s g)) ∧
    (∀ n m s q k (p : Fin k → ℝ) (T : Fin k → Strategy n m q)
      (g : Fin k → List Bool → Coloring n m), n = m*s → 2 ≤ m → 0 < s →
      8*q ≤ n*m → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (n:ℝ)/2 ≤ ∑ i, p i*expectedUnknown (T i) s ∧
      (n:ℝ)/4 ≤ ∑ i, p i*expectedWrong (T i) s (g i)) ∧
    (∀ n q (T : Strategy n 1 q), expectedUnknown T n = 0 ∧
      ∀ g, expectedWrong T n g = 0) := by
  sorry
end OMA.S_mo_331116
