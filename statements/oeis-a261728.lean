import Mathlib

/-!
# A261728: Greedy sequence and the Collatz conjecture

Source: https://oeis.org/A261728
Credit: @drdedge
-/

namespace OMA.S_oeis_a261728

/-- Candidates arising from one application of a rule to an earlier term. -/
def candidates (earlier : List ℕ) : List ℕ :=
  earlier.flatMap fun k =>
    if k % 2 = 0 then [3 * k + 1, k / 2] else [3 * k + 1]

/-- The first `n` terms in reverse order. The one-step interpretation of the
rules agrees with the source's third term, 4. For a nonempty prefix, applying
the first rule to its largest entry always gives an unused candidate. -/
def reversedPrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let earlier := reversedPrefix n
    let next :=
      if n = 0 then 1
      else if (n + 1) % 2 = 0 then 3 * ((n + 1) / 2)
      else ((candidates earlier).filter fun k => !earlier.contains k).min?.getD 0
    next :: earlier

/-- The sequence uses the source's positive indexing. -/
def term (n : ℕ) : ℕ := (reversedPrefix n).headD 0

def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main :
    Set.BijOn term (Set.Ioi 0) (Set.Ioi 0) ↔
      ∀ n : ℕ, 0 < n → ∃ k : ℕ, Nat.iterate collatzStep k n = 1 := by
  sorry

end OMA.S_oeis_a261728
