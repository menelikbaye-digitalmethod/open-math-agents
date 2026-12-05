import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 121) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1.H4 := by
  intro at121 at123 r p which midpoint picked earlier noRed noBlue
  rcases which with rfl | rfl
  · exact at121 r midpoint picked earlier noRed noBlue
  · exact at123 r midpoint picked earlier noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1
