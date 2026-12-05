import Mathlib

/-!
# OEIS A322253: circular permutations of 0..n generating a complete stepping-on sequence

Source: https://oeis.org/A322253
Credit: Sudharsan Rajendiran

A322253(n) (offset 1) is the number of circular permutations of the integers 0..n that generate a
complete stepping-on sequence: placing the integers around a circle, choose a start position and
repeatedly move by the number of places given by the current value, to the left if the value is odd
and to the right if it is even; the arrangement is counted when some start visits all n + 1 values
(such a sequence necessarily ends at 0).

Ian Duff conjectured (Dec 2018), after checking up to n = 7 (resp. n up to 11), that:
(1) a(2k - 1) = A141599(k) for all k >= 1;
(2) for the complementary rule in which every move is in the same direction, the number of complete
    arrangements of 0..n for odd n equals A141599((n + 1)/2).
Here A141599(k) is the number of difference sets for permutations of [2k] with distinct
differences, i.e. the number of all-interval rows in 2k-edo: arrangements (π(0), ..., π(2k-1)) of the
residues mod 2k with π(0) = 0 whose 2k - 1 successive differences π(i+1) - π(i) mod 2k are distinct.

Conventions: positions and values are `Fin (n + 1)` with arithmetic mod n + 1; a circular
permutation is represented by σ : Equiv.Perm (Fin (n + 1)) with σ 0 = 0 (value at position j is σ j;
fixing 0 at position 0 picks one representative per rotation class, giving n! arrangements); moving
right by v from position j gives j + v, left gives j - v. Complete means: for some start s, the n + 1
positions visited at times 0..n are pairwise distinct. For A141599(k) we use n = 2k - 1, so the
residues mod 2k are `Fin (n + 1)`.
-/

namespace OMA.S_oeis_a322253

/-- One move under the parity rule: right by an even value, left by an odd value. -/
def stepP {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Fin (n + 1) :=
  if Even (σ j).val then j + σ j else j - σ j

/-- One move under the same-direction rule: always right. -/
def stepS {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Fin (n + 1) :=
  j + σ j

/-- Some start position visits all n + 1 positions under the moves `f`. -/
abbrev Complete {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) : Prop :=
  ∃ s : Fin (n + 1), Function.Injective (fun t : Fin (n + 1) => f^[t.val] s)

/-- A322253(n): circular arrangements of 0..n complete under the parity rule. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0 ∧ Complete (stepP σ))).card

/-- The same-direction count: circular arrangements of 0..n complete when always moving right. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0 ∧ Complete (stepS σ))).card

/-- All-interval rows of the n + 1 residues mod n + 1 starting at 0. -/
def allInterval (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
    σ 0 = 0 ∧ Function.Injective (fun i : Fin n => σ i.succ - σ i.castSucc))).card

/-- A141599(k): all-interval rows in 2k-edo (k >= 1). -/
def A141599 (k : ℕ) : ℕ := allInterval (2 * k - 1)

theorem main :
    (∀ k : ℕ, 1 ≤ k → a (2 * k - 1) = A141599 k) ∧
    (∀ n : ℕ, Odd n → b n = A141599 ((n + 1) / 2)) := by
  sorry

end OMA.S_oeis_a322253
