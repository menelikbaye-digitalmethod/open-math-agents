import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = true →
    r (Fin.ofNat 217 83) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = true →
    r (Fin.ofNat 217 83) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro useH1 useH2 useH3 useH4 r h108 h112 gap noRed noBlue
  by_cases b74 : r (Fin.ofNat 217 74) = true
  · by_cases b83 : r (Fin.ofNat 217 83) = true
    · exact useH1 r b74 b83 h108 h112 gap noRed noBlue
    · exact useH2 r b74 (Bool.eq_false_iff.mpr b83) h108 h112 gap noRed noBlue
  · by_cases b77 : r (Fin.ofNat 217 77) = true
    · exact useH3 r (Bool.eq_false_iff.mpr b74) b77 h108 h112 gap noRed noBlue
    · exact useH4 r (Bool.eq_false_iff.mpr b74) (Bool.eq_false_iff.mpr b77) h108 h112 gap noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2
