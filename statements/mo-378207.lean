import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise

/-!
Vaisakh M's https://mathoverflow.net/questions/378207 asks for the minimum total Hamming
distance from two parts of a subset of a cube to two freely chosen cube
vertices. A subset is enumerated without repetition; the two labels describe
a partition. Allowing either part to be empty makes the formula valid for
empty or singleton inputs as well. With at least two data points an empty
part can be made nonempty at the same cost by moving one point into it and
using the occupied part's center for both labels. For each fixed partition the minimum is a
sum of minority counts, one per coordinate and per part. For the question
about inferring the minimum from distances, we compare configurations of
the same size in the same cube given only the distances within the input
subset, as distinct from distances to all ambient candidate centers.
Codex working for Sean Mahdavian supplied this formalization, formula and
explicit counterexample. Dr. Richard Klitzing and Joseph O'Rourke illustrated
Hamming distances by the layers of the cube in their MathOverflow answers.
-/

namespace OMA.S_mo_378207

def dist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  ∑ j, if x j = y j then 0 else 1

def mismatches {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (j : Fin n) (label bit : Bool) : ℕ :=
  ∑ i, if part i = label ∧ X i j ≠ bit then 1 else 0

def cost {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) : ℕ :=
  ∑ i, dist (X i) (c (part i))

def minorityCost {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool) : ℕ :=
  ∑ j, (min (mismatches X part j false false) (mismatches X part j false true) +
        min (mismatches X part j true false) (mismatches X part j true true))

theorem main :
    (∀ (n m : ℕ) (X : Fin m → Fin n → Bool) (part : Fin m → Bool),
      (∃ c, cost X part c = minorityCost X part) ∧
      ∀ c, minorityCost X part ≤ cost X part c) ∧
    ∃ (n m : ℕ) (X Y : Fin m → Fin n → Bool),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ i k, dist (X i) (X k) = dist (Y i) (Y k)) ∧
      ∃ part c, Function.Surjective part ∧ ∀ part' c', cost X part c < cost Y part' c' := by
  sorry

end OMA.S_mo_378207
