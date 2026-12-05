import Mathlib

/-!
# OEIS A358214: record values of A356302

Source: https://oeis.org/A358214

From a(1) onward conjectured to be the record values in A356302. See also A358213.

Formalization notes:
* The zero-indexed prime at index `i` is `p i`; `baseProduct i` is the product of the first
  `i` primes. The digit of `y` at primorial place `i` is `(y / baseProduct i) % p i`.
* A276086(y) is the product of the primes raised to their corresponding primorial-base digits.
  Thus it is coprime to `x` exactly when the digits of `y` at primes dividing `x` are zero.
* A356309(x) is `next x`, the least such `y ≥ x`. A356302(x) is `gap x = next x - x`.
  A358213(i) is `firstStart i`, the least `x` with `next x = baseProduct i`.
  A358214(i) is the difference `baseProduct i - firstStart i`.
* Records are strict and include the initial zero at index 0 of A356302. As in the entry,
  A358214 starts at index 0 and its duplicate initial zero is dropped by starting at index 1.
* Recomputing the first ten terms from the primorial digits gives
  0, 0, 3, 20, 175, 2233, 29744, 508079, 9695491, 223055725.
-/

namespace OMA.S_oeis_a358214

noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def baseProduct (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, p j

noncomputable def digit (y i : ℕ) : ℕ := y / baseProduct i % p i

/-- A276086(y) is coprime to x, expressed by its prime exponents. -/
def Clear (x y : ℕ) : Prop := ∀ i, p i ∣ x → digit y i = 0

noncomputable def next (x : ℕ) : ℕ := sInf {y : ℕ | x ≤ y ∧ Clear x y}

noncomputable def gap (x : ℕ) : ℕ := next x - x

noncomputable def firstStart (i : ℕ) : ℕ := sInf {x : ℕ | next x = baseProduct i}

noncomputable def a (i : ℕ) : ℕ := baseProduct i - firstStart i

theorem main :
    StrictMono (fun i : ℕ => a (i + 1)) ∧
      Set.range (fun i : ℕ => a (i + 1)) =
        {v : ℕ | ∃ x : ℕ, gap x = v ∧ ∀ z < x, gap z < gap x} := by
  sorry

end OMA.S_oeis_a358214
