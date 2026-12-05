import Mathlib

/-!
# A398589: the self-banning rows are eventually periodic

Source: https://oeis.org/A398589
Credit: @marcusbuffett

Row `n` of A398589 is the lexicographically earliest sequence starting with `T(n,1) = n` whose
terms are integers `≥ n`, where each term `T(n,k)` is banned for the next `T(n,k)` terms of the
row. Indexing the row from position `0`, a value `x` placed at position `s` forbids `x` at the
positions `s+1, ..., s+x`; so `x` may stand at position `t` exactly when `x ≥ n` and every earlier
occurrence `s < t` of `x` has `s + x < t`. Being lexicographically earliest, each term is the
least such `x` (the row is greedy, since an allowed value always exists).

Conjecture (entry comment): all of the rows are eventually periodic.
-/

namespace OMA.S_oeis_a398589

/-- `x` may be placed at position `t` of row `n`, after the terms `r 0, ..., r (t-1)`. -/
def Allowed (n t x : ℕ) (r : ℕ → ℕ) : Prop :=
  n ≤ x ∧ ∀ s, s < t → r s = x → s + x < t

/-- `r` is row `n` of A398589, read as an infinite sequence indexed from `0`. -/
def IsRow (n : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = n ∧ ∀ t, 0 < t → Allowed n t (r t) r ∧ ∀ x, Allowed n t x r → r t ≤ x

theorem main : ∀ n : ℕ, (∃ r : ℕ → ℕ, IsRow n r) ∧
    ∀ r : ℕ → ℕ, IsRow n r → ∃ N p : ℕ, 0 < p ∧ ∀ t, N ≤ t → r (t + p) = r t := by
  sorry

end OMA.S_oeis_a398589
