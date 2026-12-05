import Mathlib

/-!
# Infinitely many decreases in the integer Newton iteration count

Source: https://oeis.org/A400649
Conjecture: Max Alekseyev

FirstHit defines A327008 as the first time the integer Newton
iteration reaches q. The next index must take exactly one fewer step.
-/

namespace OMA.S_oeis_a400649

open Function
open scoped Classical

def step (q x : ℕ) : ℕ :=
  (x + q ^ 2 / x) / 2

def FirstHit (q k : ℕ) : Prop :=
  IsLeast {i : ℕ | (step q)^[i] (q ^ 2) = q} k

theorem main :
    {q : ℕ | 0 < q ∧ ∃ k : ℕ, FirstHit q (k + 1) ∧ FirstHit (q + 1) k}.Infinite := by
  sorry

end OMA.S_oeis_a400649
