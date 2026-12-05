import Mathlib

/-!
# OEIS A341883: Three-term representations after repeated pseudo-lucky sieving

Source: https://oeis.org/A341883

Sources: https://oeis.org/A339506 and https://oeis.org/A249876

A stride k deletes every kth entry in one-based positions. Its ith
zero-based survivor had index i + i/(k-1) before deletion. A complete
pass starts at the given zero-based index and advances the index after
each deletion. Since the increasing positive sequence has value at
least j+1 at index j, the ith value has stabilized after i+1 steps.
-/

namespace OMA.S_oeis_a341883

def deleteEvery (a : ℕ → ℕ) (k : ℕ) (i : ℕ) : ℕ :=
  a (i + i / (k - 1))

def sieveRounds : (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ)
  | a, _, 0 => a
  | a, start, rounds + 1 => sieveRounds (deleteEvery a (a start)) (start + 1) rounds

def generation : ℕ → (ℕ → ℕ)
  | 0 => fun i => i + 1
  | g + 1 => fun i => sieveRounds (generation g) (g + 1) (i + 1) i

def Survives (x : ℕ) : Prop :=
  ∀ g : ℕ, x ∈ Set.range (generation g)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ x y z : ℕ,
      Survives x ∧ Survives y ∧ Survives z ∧ x + y + z = 2 * n + 1 := by
  sorry

end OMA.S_oeis_a341883
