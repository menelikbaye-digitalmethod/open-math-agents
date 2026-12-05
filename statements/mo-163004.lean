import Mathlib

/-!
# Comparing Knuth up-arrow numbers: the first rule has a counterexample

The question lists comparison rules for a (up^b) c versus d (up^e) f (a, b, c, d, e, f > 1,
excluding the trivial value-4 cases a = c = 2 and d = f = 2), stated to hold "in most cases",
and asks how to detect counterexamples. The first rule says that if b > e then a (up^b) c is
the larger number. We formalize that this rule does not hold universally: it is not true that
for all such parameters b > e implies d (up^e) f < a (up^b) c. (Concretely, 3 (up^3) 2 = 3^27 is
smaller than 12 (up^2) 2 = 12^12.) Here `up a b c` is a (up^b) c with b arrows, b = 0 being
multiplication, b = 1 power, b = 2 tetration, and so on.

Source: https://mathoverflow.net/questions/163004
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_163004

/-- `up a b c` is `a ↑^b c` (Knuth up-arrows with `b` arrows); `b = 0` is multiplication and
`a ↑^(b+1) c` is `c`-fold iteration of `a ↑^b` started from `1`. -/
def up (a : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun c => a * c
  | b + 1 => fun c => (up a b)^[c] 1

theorem main :
    ¬ (∀ a b c d e f : ℕ, 1 < a → 1 < b → 1 < c → 1 < d → 1 < e → 1 < f →
        ¬ (a = 2 ∧ c = 2) → ¬ (d = 2 ∧ f = 2) →
        e < b → up d e f < up a b c) := by
  sorry

end OMA.S_mo_163004
