import Mathlib

/-!
# OEIS A284746: a(n)/n -> r for the n-th 0 of the fixed point of 0 -> 01, 1 -> 000

Source: https://oeis.org/A284746 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 13 2017), offset 1: Positions of 0 in A284745; complement of A191263.
Comment: Conjecture: a(n)/n -> (5 + sqrt(13))/6.
A284745 is the fixed point of the morphism 0 -> 01, 1 -> 000.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 01 -> 01000 -> ...
  Each iterate extends the previous one, and the fixed point is their limit (it starts
  0, 1, 0, 0, 0, 0, 1, 0, as the data of A284745).
* `A284745 i` is the i-th letter (i >= 1) of that word, read off `iter i`, which has more than i
  letters; any later iterate gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A284745(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 1, 3, 4, 5, 6, 8, 10, 12, the entry's data.
* `main` states that a(n)/n converges to (5 + sqrt(13))/6 in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit.
-/

namespace OMA.S_oeis_a284746

/-- The morphism 0 -> 01, 1 -> 000 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0, 0, 0]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A284745(i) for i >= 1: the i-th letter of the word, read off `iter i`. -/
def A284745 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A284746(n) for n >= 1: the position of the n-th 0 in A284745. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284745 i = 0) (n - 1)

/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds ((5 + Real.sqrt 13) / 6)) := by
  sorry

end OMA.S_oeis_a284746
