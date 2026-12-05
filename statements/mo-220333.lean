import Mathlib

/-! # What statistical data are known about visits by a generic orbit?
https://mathoverflow.net/questions/220333

Finite uniform probability spaces suffice for non-determination. Transitivity
of the permutation makes it ergodic. Over a full period, count each outside-to-
inside transition as an entry; occupied time divided by entries is the average
length of a maximal inside run (counting cyclically across the period end).
-/
namespace OMA.S_mo_220333

def mass {d : ℕ} (S : Finset (Fin d)) : ℚ := (S.card : ℚ) / d

def countIn {d : ℕ} (T : Fin d → Fin d) (S : Finset (Fin d)) (x : Fin d) :=
  ((Finset.range d).filter fun i => T^[i] x ∈ S).card

def countEntries {d : ℕ} (T : Fin d → Fin d) (S : Finset (Fin d)) (x : Fin d) :=
  ((Finset.range d).filter fun i => T^[i] x ∉ S ∧ T^[i+1] x ∈ S).card

def rate {d : ℕ} (T : Fin d → Fin d) (S : Finset (Fin d)) (x : Fin d) : ℚ := (countEntries T S x : ℚ) / d

def length {d : ℕ} (T : Fin d → Fin d) (S : Finset (Fin d)) (x : Fin d) : ℚ := (countIn T S x : ℚ) / countEntries T S x

theorem main : ∃ (d : ℕ) (T : Fin d → Fin d) (A B : Finset (Fin d)),
  0 < d ∧ Function.Bijective T ∧ (∀ x y, ∃ i : Fin d, T^[i.val] x = y) ∧
  (∀ x, T^[d] x = x) ∧ mass A = mass B ∧ mass A = 1/2 ∧
  ∀ x, rate T A x = 1/4 ∧ rate T B x = 1/2 ∧ length T A x = 2 ∧ length T B x = 1 := by sorry
end OMA.S_mo_220333
