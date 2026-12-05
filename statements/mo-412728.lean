import Mathlib

/-! MathOverflow 412728, Andrea. Compute the smallest number of retained rows
that meet every column of a rectangular Boolean matrix with constant row
and column sums. Enumerate row subsets and take the least feasible size.
Return none if there is a zero column. -/

namespace OMA.S_mo_412728

def sizes {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : Finset ℕ :=
  ((Finset.univ : Finset (Fin m)).powerset.filter
    (fun s => ∀ j, ∃ i ∈ s, A i j = true)).image Finset.card

def minimumRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : Option ℕ :=
  if h : (sizes A).Nonempty then some ((sizes A).min' h) else none

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool), m ≠ n →
    (∀ i i', (∑ j, (A i j).toNat) = ∑ j, (A i' j).toNat) →
    (∀ j j', (∑ i, (A i j).toNat) = ∑ i, (A i j').toNat) →
    (match minimumRows A with
     | none => ¬ ∃ s : Finset (Fin m), ∀ j, 0 < ∑ i ∈ s, (A i j).toNat
     | some k => (∃ s : Finset (Fin m), s.card = k ∧ ∀ j, 0 < ∑ i ∈ s, (A i j).toNat) ∧
         ∀ s : Finset (Fin m), (∀ j, 0 < ∑ i ∈ s, (A i j).toNat) → k ≤ s.card) := by sorry

end OMA.S_mo_412728
