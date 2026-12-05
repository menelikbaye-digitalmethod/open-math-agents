import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = true →
    r (Fin.ofNat 217 104) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = true →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = true →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = true →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro part1 part2 part3 part4 r midpoint picked earlier e1 noRed noBlue
  rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 104)) with e2 | e2
  · exact part1 r midpoint picked earlier e1 e2 noRed noBlue
  · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 116)) with e3 | e3
    · exact part2 r midpoint picked earlier e1 e2 e3 noRed noBlue
    · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 122)) with e4 | e4
      · exact part3 r midpoint picked earlier e1 e2 e3 e4 noRed noBlue
      · exact part4 r midpoint picked earlier e1 e2 e3 e4 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
