import Mathlib

/-!
# Strings with all substrings of a given length distinct (binary examples from the question)

The question states: all 2-substrings of the binary strings 1011 and 10011 are unique, 5 seems to
be the longest binary string all of whose 2-substrings are unique, and 000101100 has all
3-substrings unique. The general question (longest string over an alphabet of size n with all
substrings of length m distinct, and an algorithm) is not formalized. This file formalizes exactly
those stated binary facts: the three listed strings have pairwise distinct windows, and no binary
string of length at least 6 has pairwise distinct windows of length 2.

Source: https://mathoverflow.net/questions/277790
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_277790

/-- The list of the contiguous substrings (windows) of length m of s, in order of position. -/
def windows (m : ℕ) (s : List (Fin 2)) : List (List (Fin 2)) :=
  (List.range (s.length + 1 - m)).map (fun i => (s.drop i).take m)

/-- All windows of length m of s are pairwise distinct. -/
def UniqueWindows (m : ℕ) (s : List (Fin 2)) : Prop := (windows m s).Nodup

theorem main : UniqueWindows 2 [1, 0, 1, 1] ∧ UniqueWindows 2 [1, 0, 0, 1, 1] ∧
    UniqueWindows 3 [0, 0, 0, 1, 0, 1, 1, 0, 0] ∧
    ∀ s : List (Fin 2), 6 ≤ s.length → ¬ UniqueWindows 2 s := by sorry

end OMA.S_mo_277790
