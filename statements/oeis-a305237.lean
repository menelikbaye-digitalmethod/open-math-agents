import Mathlib

/-!
# A305237: three consecutive integers that all have primitive roots

Numbers `m` such that `m`, `m + 1` and `m + 2` all have primitive roots.

The source says that beyond `(25, 26, 27)` and `(241, 242, 243)`, it is very likely that
all triples of consecutive numbers with primitive roots have one of these forms:
* `(3^i, 3^i + 1, 3^i + 2)`, where `(3^i + 1)/2` and `3^i + 2` are prime;
* `(3^j - 2, 3^j - 1, 3^j)`, where `3^j - 2` and `(3^j - 1)/2` are prime;
* `(2*3^k - 1, 2*3^k, 2*3^k + 1)`, where `2*3^k - 1` and `2*3^k + 1` are prime.

"Beyond `(241, 242, 243)`" is read as `m > 241`.

Source: https://oeis.org/A305237

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a305237

/-- `n` has a primitive root: the unit group of `ZMod n` is cyclic. -/
def HasPrimitiveRoot (n : ℕ) : Prop :=
  IsCyclic (ZMod n)ˣ

theorem main :
    ∀ m : ℕ, 241 < m →
      HasPrimitiveRoot m → HasPrimitiveRoot (m + 1) → HasPrimitiveRoot (m + 2) →
      (∃ i : ℕ, m = 3 ^ i ∧ ((3 ^ i + 1) / 2).Prime ∧ (3 ^ i + 2).Prime) ∨
      (∃ j : ℕ, m = 3 ^ j - 2 ∧ (3 ^ j - 2).Prime ∧ ((3 ^ j - 1) / 2).Prime) ∨
      (∃ k : ℕ, m = 2 * 3 ^ k - 1 ∧ (2 * 3 ^ k - 1).Prime ∧ (2 * 3 ^ k + 1).Prime) := by
  sorry

end OMA.S_oeis_a305237
