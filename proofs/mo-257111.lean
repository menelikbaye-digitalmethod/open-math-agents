import OMAStatements.S_mo_257111
import Mathlib

-- Counterexample at a fixed point of the shift: X = Unit, so X^ℤ has one point x with
-- shift x = x, and F x is the set of the two alternating Boolean sequences, which the shift
-- swaps. A selection f with f (shift x) = shift (f x) would need f x = shift (f x), but no
-- alternating sequence is fixed by the shift.

namespace OMA.P257111

open OMA.S_mo_257111

def alt (b : Bool) : ℤ → Bool := fun i => if Even i then b else !b

theorem shift_alt (b : Bool) : shift (alt b) = alt (!b) := by
  funext i
  simp only [shift, alt]
  by_cases h : Even i
  · have : ¬ Even (i + 1) := by rw [Int.even_add_one]; exact not_not.2 h
    simp [h, this]
  · have : Even (i + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

def F (_ : ℤ → Unit) : Set (ℤ → Bool) := Set.range alt

theorem shift_unit (x : ℤ → Unit) : shift x = x := by
  funext i
  rfl

theorem F_shift (x : ℤ → Unit) : F (shift x) = shift '' F x := by
  ext s
  simp only [F, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨alt (!b), ⟨!b, rfl⟩, by rw [shift_alt, Bool.not_not]⟩
  · rintro ⟨t, ⟨b, rfl⟩, rfl⟩
    exact ⟨!b, (shift_alt b).symm⟩

end OMA.P257111

open OMA.P257111 OMA.S_mo_257111 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257111.main) := by
  intro h
  obtain ⟨f, hf, hfs⟩ := h Unit Bool F (fun x => ⟨alt true, ⟨true, rfl⟩⟩) F_shift
  let x : ℤ → Unit := fun _ => ()
  obtain ⟨b, hb⟩ := hf x
  have h1 := hfs x
  rw [shift_unit, ← hb, shift_alt] at h1
  have h2 := congrFun h1 0
  simp [alt] at h2
