import Mathlib

/-!
# A245229: Primes that are the sum of 7 cubes and no fewer.

Source: https://oeis.org/A245229
Entry by Rafael F. Farias, Jul 13 2014.

Claim (from the entry): "If, as is conjectured, the last term of A018890 is 8042, there are no
more terms than those shown." - Robert Israel, Jul 14 2014.

Formalization notes.
* Cubes are cubes of positive integers. `sumCubes k n` says n is a sum of exactly k positive
  cubes; A018890 (`inA018890`) is the set of n that are a sum of 7 positive cubes and not a sum
  of fewer (j < 7) positive cubes. A245229 is the set of primes in A018890.
* "The last term of A018890 is 8042": 8042 is in A018890 and every term of A018890 is at most
  8042.
* "No more terms than those shown": the set of terms is exactly the 22 data terms
  7, 47, ..., 5279.
-/

namespace OMA.S_oeis_a245229

/-- n is the sum of exactly k positive cubes. -/
def sumCubes (k n : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = k ∧ (∀ x ∈ L, 0 < x) ∧ (L.map (fun x => x ^ 3)).sum = n

/-- A018890: sums of 7 positive cubes and no fewer. -/
def inA018890 (n : ℕ) : Prop := sumCubes 7 n ∧ ∀ j < 7, ¬ sumCubes j n

/-- The terms shown in the entry. -/
def shown : Set ℕ :=
  {7, 47, 61, 103, 113, 211, 223, 229, 311, 337, 401, 419, 491, 787, 1021, 1453, 1489,
    1697, 2039, 3659, 4703, 5279}

theorem main : (inA018890 8042 ∧ ∀ n, inA018890 n → n ≤ 8042) →
    {p : ℕ | p.Prime ∧ inA018890 p} = shown := by
  sorry

end OMA.S_oeis_a245229
