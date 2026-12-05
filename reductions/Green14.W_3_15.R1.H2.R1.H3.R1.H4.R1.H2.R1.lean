import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H2.R1 of step Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H2
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    r (Fin.ofNat 217 85) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    r (Fin.ofNat 217 85) = false →
    (r (Fin.ofNat 217 89) = true ∨ r (Fin.ofNat 217 77) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    r (Fin.ofNat 217 85) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 77) = false →
    (r (Fin.ofNat 217 65) = true ∨ r (Fin.ofNat 217 81) = true ∨ r (Fin.ofNat 217 73) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    r (Fin.ofNat 217 85) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 65) = false →
    r (Fin.ofNat 217 81) = false →
    r (Fin.ofNat 217 73) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro part1 part2 part3 part4 r midpoint picked earlier noRed noBlue
  cases h85 : r (Fin.ofNat 217 85) with
  | true => exact part1 r midpoint picked earlier h85 noRed noBlue
  | false =>
    cases h89 : r (Fin.ofNat 217 89) with
    | true => exact part2 r midpoint picked earlier h85 (Or.inl h89) noRed noBlue
    | false =>
      cases h77 : r (Fin.ofNat 217 77) with
      | true => exact part2 r midpoint picked earlier h85 (Or.inr h77) noRed noBlue
      | false =>
        cases h65 : r (Fin.ofNat 217 65) with
        | true => exact part3 r midpoint picked earlier h85 h89 h77 (Or.inl h65) noRed noBlue
        | false =>
          cases h81 : r (Fin.ofNat 217 81) with
          | true => exact part3 r midpoint picked earlier h85 h89 h77 (Or.inr (Or.inl h81)) noRed noBlue
          | false =>
            cases h73 : r (Fin.ofNat 217 73) with
            | true => exact part3 r midpoint picked earlier h85 h89 h77 (Or.inr (Or.inr h73)) noRed noBlue
            | false => exact part4 r midpoint picked earlier h85 h89 h77 h65 h81 h73 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1
