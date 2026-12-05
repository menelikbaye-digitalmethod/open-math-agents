import OMAStatements.S_mo_256450
import Mathlib

namespace OMA.P_mo_256450

open OMA.S_mo_256450

/-- The indicator sequence of the even integers. -/
def y0 : ℤ → ℝ := fun n => if Even n then 1 else 0

/-- The indicator sequence of the odd integers. -/
def y1 : ℤ → ℝ := fun n => if Even n then 0 else 1

lemma shift_y0 : shift y0 = y1 := by
  funext n
  by_cases h : Even n <;> simp [shift, y0, y1, Int.even_add_one, h]

lemma shift_y1 : shift y1 = y0 := by
  funext n
  by_cases h : Even n <;> simp [shift, y0, y1, Int.even_add_one, h]

lemma y0_ne_y1 : y0 ≠ y1 := by
  intro h
  have := congrFun h 0
  simp [y0, y1] at this

end OMA.P_mo_256450

open OMA.S_mo_256450 OMA.P_mo_256450 in
theorem OMA.solution : type_of% @OMA.S_mo_256450.main := by
  intro h
  obtain ⟨f, -, hf, hcomm⟩ := h Unit (fun _ => {y0, y1})
    (fun _ => ⟨y0, by simp⟩)
    (fun _ => (Set.toFinite _).isClosed)
    (fun _ _ => Subsingleton.measurableSet)
    (fun _ => by
      rw [Set.image_pair, shift_y0, shift_y1, Set.pair_comm])
  have hx : shift (fun _ : ℤ => ()) = (fun _ : ℤ => ()) := rfl
  have h1 : f (fun _ => ()) = shift (f (fun _ => ())) := by
    have := congrFun hcomm (fun _ => ())
    simpa [hx] using this
  rcases hf (fun _ => ()) with h0 | h0
  · rw [h0, shift_y0] at h1
    exact y0_ne_y1 h1
  · rw [Set.mem_singleton_iff] at h0
    rw [h0, shift_y1] at h1
    exact y0_ne_y1 h1.symm
