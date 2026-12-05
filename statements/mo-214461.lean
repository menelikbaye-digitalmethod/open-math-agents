import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union

/-!
# Words with local and global constraints

Source: https://mathoverflow.net/questions/214461
Credit: @davidNbreslauer

A map from letters to families specifies the partition of the alphabet.
The count fixes one particular first letter, so a word of length zero
contributes nothing.
-/

namespace OMA.S_mo_214461

/-- All length-k words without repetition that use letters from A. -/
def words {N : ℕ} : ℕ → Finset (Fin N) → Finset (List (Fin N))
  | 0, _ => {[]}
  | k + 1, A => A.biUnion (fun x => (words k (A.erase x)).image (List.cons x))

/-- Number of family changes in the tail, including the transition from its predecessor. -/
def changes {N p : ℕ} (family : Fin N → Fin p) :
    Fin p → List (Fin N) → ℤ
  | _, [] => 0
  | i, x :: xs => (if i = family x then 0 else 1) + changes family (family x) xs

/-- Number of unused letters in each family. -/
def inventory {N p : ℕ} (A : Finset (Fin N)) (family : Fin N → Fin p) (i : Fin p) : ℕ :=
  (A.filter (fun x => family x = i)).card

/-- Recurrence on the remaining length, using only family sizes and the preceding family.
A negative switch budget gives zero through the base case. -/
def count {p : ℕ} : ℕ → (Fin p → ℕ) → Fin p → ℤ → ℕ
  | 0, _, _, s => if s = 0 then 1 else 0
  | k + 1, m, i, s =>
      ∑ j : Fin p, m j * count k (fun t => if t = j then m t - 1 else m t) j
        (s - if i = j then 0 else 1)

theorem main :
    ∀ (N p q s : ℕ) (family : Fin N → Fin p) (first : Fin N), q ≤ N →
      ((words q Finset.univ).filter (fun w =>
        w.head? = some first ∧ changes family (family first) w = (s : ℤ))).card =
      (match q with
       | 0 => 0
       | k + 1 => count k (inventory (Finset.univ.erase first) family) (family first) s) := by
  sorry

end OMA.S_mo_214461
