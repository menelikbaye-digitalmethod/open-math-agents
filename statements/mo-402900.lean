import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Insert

/-!
# Is it intractable to locate a sequence of prime/not-prime bits?

Source: https://mathoverflow.net/questions/402900
Credit: @yhay81

The question asks how hard it is to recover `m` from the bits telling which of
`m, m+1, ..., m+k-1` are prime. The only answer works an example with `m = 314159265358`:
the first ten offsets `i` with `m + i` prime are `1, 31, 33, 39, 63, 91, 159, 169, 219, 235`,
and it says that these alone reveal the residues of `m` modulo `2, 3, 5, 7`, because each
offset `s` with `m + s` prime rules out the class `-s` modulo each small prime `p`.

Stated here: this inference, for every `m ≥ 7`. If `m + s` is prime for each of the ten
offsets, then `m ≡ 0 (mod 2)`, `m ≡ 1 (mod 3)`, `m ≡ 3 (mod 5)` and `m ≡ 1 (mod 7)` (and
indeed `314159265358` has these residues). The answer writes the residues as `[0,2,2,6]`;
those are the residues of `-m`, and the theorem shows that `m` itself cannot have them.

Not stated here: the complexity question, the primality of the ten numbers `m + s` for the
answer's `m`, and the answer's further claims about the full set of 73 offsets.
-/

namespace OMA.S_mo_402900

/-- The first ten offsets `s` of the answer's example with `m + s` prime. -/
def offsets : Finset ℕ := {1, 31, 33, 39, 63, 91, 159, 169, 219, 235}

/-- The ten offsets determine `m` modulo `2, 3, 5, 7`. -/
theorem main :
    ∀ m : ℕ, 7 ≤ m → (∀ s ∈ offsets, Nat.Prime (m + s)) →
      m % 2 = 0 ∧ m % 3 = 1 ∧ m % 5 = 3 ∧ m % 7 = 1 := by
  sorry

end OMA.S_mo_402900
