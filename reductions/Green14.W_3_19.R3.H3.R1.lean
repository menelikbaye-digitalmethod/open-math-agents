import OMAReductions.R_Green14_W_3_19_R3
import Mathlib

/-!
The four cases separate the three smaller residue masks from the largest
mask. For the largest mask the certificates start with two interior
color decisions. Each branch has its own bounded replay.
-/

namespace OMA.R_Green14_W_3_19_R3_H3_R1

private def Admissible (mask : ℕ) (w : ℕ → Bool) : Prop :=
  w 0 = true ∧ w 348 = true ∧
  (∀ x : ℕ, 0 < x → x < 348 → w x = true → mask.testBit (x % 19) = true) ∧
  (∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
    ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true)) ∧
  (∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
    ∃ t : Fin 19, w (a + t.val * d) = true)

def H1 : Prop :=
  ∀ mask ∈ ([1342, 12350, 131390] : List ℕ), ∀ w, Admissible mask w → False

def H2 : Prop :=
  ∀ w, Admissible 25662 w → w 192 = true → False

def H3 : Prop :=
  ∀ w, Admissible 25662 w → w 192 = false → w 162 = true → False

def H4 : Prop :=
  ∀ w, Admissible 25662 w → w 192 = false → w 162 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_19_R3.H3 := by
  intro three firstRed secondRed bothBlue mask membership w first last supported noRed hits
  have admissible : Admissible mask w := ⟨first, last, supported, noRed, hits⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl
  · exact three _ (by simp) w admissible
  · exact three _ (by simp) w admissible
  · cases color192 : w 192 with
    | false =>
      cases color162 : w 162 with
      | false => exact bothBlue w admissible color192 color162
      | true => exact secondRed w admissible color192 color162
    | true => exact firstRed w admissible color192
  · exact three _ (by simp) w admissible

end OMA.R_Green14_W_3_19_R3_H3_R1
