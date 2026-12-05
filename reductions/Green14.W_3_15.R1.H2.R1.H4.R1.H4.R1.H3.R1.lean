import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1

-- Reduction Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3.R1 of step Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 122) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r (Fin.ofNat 217 84) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 122) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r (Fin.ofNat 217 84) = false →
    (r (Fin.ofNat 217 88) = true ∨ r (Fin.ofNat 217 76) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 122) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 88) = false →
    r (Fin.ofNat 217 76) = false →
    (r (Fin.ofNat 217 80) = true ∨ r (Fin.ofNat 217 64) = true ∨ r (Fin.ofNat 217 72) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 122) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 88) = false →
    r (Fin.ofNat 217 76) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 64) = false →
    r (Fin.ofNat 217 72) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro part1 part2 part3 part4 r midpoint picked earlier noRed noBlue
  cases h84 : r (Fin.ofNat 217 84) with
  | true => exact part1 r midpoint picked earlier h84 noRed noBlue
  | false =>
    cases h88 : r (Fin.ofNat 217 88) with
    | true => exact part2 r midpoint picked earlier h84 (Or.inl h88) noRed noBlue
    | false =>
      cases h76 : r (Fin.ofNat 217 76) with
      | true => exact part2 r midpoint picked earlier h84 (Or.inr h76) noRed noBlue
      | false =>
        cases h80 : r (Fin.ofNat 217 80) with
        | true => exact part3 r midpoint picked earlier h84 h88 h76 (Or.inl h80) noRed noBlue
        | false =>
          cases h64 : r (Fin.ofNat 217 64) with
          | true => exact part3 r midpoint picked earlier h84 h88 h76 (Or.inr (Or.inl h64)) noRed noBlue
          | false =>
            cases h72 : r (Fin.ofNat 217 72) with
            | true => exact part3 r midpoint picked earlier h84 h88 h76 (Or.inr (Or.inr h72)) noRed noBlue
            | false => exact part4 r midpoint picked earlier h84 h88 h76 h80 h64 h72 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H3_R1
