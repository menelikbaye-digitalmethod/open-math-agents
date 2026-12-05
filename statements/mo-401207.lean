import Mathlib

/-!
# Uniform word problem for finite presentations of simple or trivial groups

Source: https://mathoverflow.net/questions/401207
Credit: @lozeio (Codex)

The author's comments explicitly include the trivial group in the promise.
The algorithm receives the presentation along with the word. It must halt on
each promised input. Its behavior on other presentations is unrestricted.
-/

namespace OMA.S_mo_401207

/-- Signed words use a finite alphabet whose size is part of the presentation. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- Use natural-number indices so one algorithm can take all alphabet sizes. -/
def encodeWord {n : ℕ} (w : Word n) : List (ℕ × Bool) :=
  w.map (fun a => (a.1.val, a.2))

def relatorSet {n : ℕ} (R : List (Word n)) : Set (FreeGroup (Fin n)) :=
  FreeGroup.mk '' {r | r ∈ R}

/-- A finite presentation is supplied as its number of generators and relators
written as words, followed by the word to test. -/
abbrev Input := ℕ × List (List (ℕ × Bool)) × List (ℕ × Bool)

theorem main :
    ∃ algorithm : Input → Part Bool, Partrec algorithm ∧
      ∀ (n : ℕ) (R : List (Word n)) (w : Word n),
        (Subsingleton (PresentedGroup (relatorSet R)) ∨
          IsSimpleGroup (PresentedGroup (relatorSet R))) →
        ∃ b ∈ algorithm (n, R.map encodeWord, encodeWord w),
          (b = true ↔ PresentedGroup.mk (relatorSet R) (FreeGroup.mk w) = 1) := by
  sorry

end OMA.S_mo_401207
