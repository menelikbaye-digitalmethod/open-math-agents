import Mathlib

/-!
# An even-length submonoid fails condition (C)
The question asks about submonoids of a free monoid satisfying condition
(C). On a one-letter alphabet, words of even length form a submonoid, but
it does not satisfy (C): inserting a two-letter word between two one-letter
words yields an even-length word although its two outer pieces are odd.

Source: https://mathoverflow.net/questions/403541
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_403541

def evenWord (w : List Unit) : Prop := w.length % 2 = 0

theorem main : evenWord [] ∧
    (∀ u v, evenWord u → evenWord v → evenWord (u++v)) ∧
    (∃ u n v, n ≠ [] ∧ evenWord n ∧ evenWord (u++n++v) ∧ ¬ evenWord u) := by sorry

end OMA.S_mo_403541