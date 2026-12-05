import Mathlib

/-!
# A109385: Maximum number of prime implicants of a symmetric function of n Boolean variables.

Source: https://oeis.org/A109385
Credit: @jsnider3

Many people have conjectured that this sequence is equal to A003039. Certainly it is a lower bound. An upper bound is given in A109388. — Don Knuth, Aug 25 2005 (entry author and date).

Conventions:
* Both sequences start at n = 1. A truth assignment is the set of variables assigned true, and a Boolean function is its set of satisfying assignments.
* A face [lo, hi] fixes the variables in lo to true and those outside hi to false. A prime implicant is a maximal face contained in the satisfying set. The empty conjunction is the whole cube.
* Symmetry means the value depends only on the number of true variables. The maxima range over symmetric functions and over all functions respectively.
-/

namespace OMA.S_oeis_a109385

abbrev Assignment (n : ℕ) := Finset (Fin n)
abbrev TruthSet (n : ℕ) := Finset (Assignment n)

def assignments (n : ℕ) : TruthSet n := (Finset.univ : Assignment n).powerset

def implicant {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) : Bool :=
  decide (lo ⊆ hi ∧ ∀ x ∈ hi.powerset, lo ⊆ x → x ∈ f)

def primeCount {n : ℕ} (f : TruthSet n) : ℕ :=
  ∑ hi ∈ assignments n, (hi.powerset.filter fun lo =>
    implicant f lo hi = true ∧
    (∀ i ∈ lo, implicant f (lo.erase i) hi = false) ∧
    (∀ i ∈ Finset.univ \ hi, implicant f lo (insert i hi) = false)).card

def symmetric {n : ℕ} (f : TruthSet n) : Bool :=
  decide (∀ x ∈ assignments n, ∀ y ∈ assignments n,
    x.card = y.card → (x ∈ f ↔ y ∈ f))

def functionsOn (n : ℕ) := (assignments n).powerset

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((functionsOn n).filter (fun f => symmetric f = true)).sup primeCount = (functionsOn n).sup primeCount := by
  sorry

end OMA.S_oeis_a109385
