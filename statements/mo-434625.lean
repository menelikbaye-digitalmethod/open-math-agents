import Mathlib

/-!
# Reconstruction from the two colored cover graphs of a permutation

Source: https://mathoverflow.net/questions/434625
Credit: @avatarneil

Vertices retain their labels under the displayed bijection. Red means increasing in both
coordinates and blue means increasing in position and decreasing in value. Only cover pairs
retain their color.

The conclusion describes the source's global and split reflections in rank coordinates.
After a possible half-turn, cut the first plot into consecutive blocks forming a direct sum
or a skew sum. In a direct sum each selected block is transposed; in a skew sum it is
reflected in its anti-diagonal. Outside such a block both orders are preserved. The
one-block case includes either global diagonal reflection. An interior block reflection
can be obtained by reflecting the prefix ending with that block and then the earlier prefix.
-/

namespace OMA.S_mo_434625

def before {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  a < b ∧ if red then p a < p b else p b < p a

def cover {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  before p red a b ∧ ¬ ∃ t, before p red a t ∧ before p red t b

def visible {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  cover p red a b ∨ cover p red b a

def orientedLT {n : ℕ} (backwards : Bool) (a b : Fin n) : Prop :=
  if backwards then b < a else a < b

/-- A partition into intervals of positions whose distinct blocks are increasingly
ordered in value for a direct sum and decreasingly ordered for a skew sum. -/
def splitBlocks {n : ℕ} (p : Equiv.Perm (Fin n)) (skew : Bool) (B : Setoid (Fin n)) : Prop :=
  (∀ a t b, B.r a b → a < t → t < b → B.r a t) ∧
  ∀ a b, ¬ B.r a b → a < b → orientedLT skew (p a) (p b)

/-- Order comparison in the second plot, with labels transported by the given
bijection. Reflecting within a block exchanges its two coordinate orders. -/
def relatedByReflections {n : ℕ} (p q labels : Equiv.Perm (Fin n)) : Prop :=
  ∃ (halfTurn skew : Bool) (B : Setoid (Fin n)) (reflect : Fin n → Bool),
    splitBlocks p skew B ∧ (∀ a b, B.r a b → reflect a = reflect b) ∧
    ∀ a b, (B.r a b ∧ reflect a = true →
      (orientedLT halfTurn (labels a) (labels b) ↔ orientedLT skew (p a) (p b)) ∧
      (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ orientedLT skew a b)) ∧
      (¬ (B.r a b ∧ reflect a = true) →
      (orientedLT halfTurn (labels a) (labels b) ↔ a < b) ∧
      (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ p a < p b))

theorem main : ∀ (n : ℕ) (p q labels : Equiv.Perm (Fin n)),
    (∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b)) →
    relatedByReflections p q labels := by
  sorry

end OMA.S_mo_434625
