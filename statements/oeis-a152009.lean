import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Function.Iterate

/-!
# The triangular limit of Layman's iterated L-sieve

Source: https://oeis.org/A152009, John W. Layman (2008).

Indices and values are represented here by their positive-integer values minus
one. The range of the input sequence gives the positions to delete, so
their order and repetitions do not matter. The complement must be infinite
for the sieve to keep an infinite row. After removing its first element, a row retains its old positions
`1 + c(0), 1 + c(1), ...`, where `c` enumerates that complement. Starting
with the row of all natural numbers, the successive removed heads are thus
obtained by iterating this index map from zero.

The source says to start with a random sequence without specifying a
probability law. We state coordinatewise eventual equality for every such
input. Adding one to the encoded output recovers the positive triangular
numbers 1, 3, 6, 10, ... .
-/

namespace OMA.S_oeis_a152009

noncomputable section

/-- The old index of the `j`-th retained entry after removing a head. -/
def step (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.nth (fun x => x ∉ Set.range f) j + 1

/-- One full L-sieve transform, listing the removed heads. -/
def sieve (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => step f (sieve f k)

/-- The positive triangular sequence, encoded with values starting at zero. -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k + 2

theorem main :
    ∀ f : ℕ → ℕ, (Set.range f)ᶜ.Infinite →
      ∀ k : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ((sieve^[m]) f) k + 1 = (k + 1) * (k + 2) / 2 := by
  sorry

end

end OMA.S_oeis_a152009
