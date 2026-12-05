import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 131) = true →
    r (Fin.ofNat 217 159) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 131) = true →
    r (Fin.ofNat 217 159) = false →
    (r (Fin.ofNat 217 71) = true ∨ r (Fin.ofNat 217 157) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 131) = true →
    r (Fin.ofNat 217 159) = false →
    r (Fin.ofNat 217 71) = false →
    r (Fin.ofNat 217 157) = false →
    (r (Fin.ofNat 217 75) = true ∨ r (Fin.ofNat 217 135) = true ∨ r (Fin.ofNat 217 67) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 131) = true →
    r (Fin.ofNat 217 159) = false →
    r (Fin.ofNat 217 71) = false →
    r (Fin.ofNat 217 157) = false →
    r (Fin.ofNat 217 75) = false →
    r (Fin.ofNat 217 135) = false →
    r (Fin.ofNat 217 67) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro part1 part2 part3 part4 r midpoint picked earlier hr131 noRed noBlue
  cases h159 : r (Fin.ofNat 217 159) with
  | true => exact part1 r midpoint picked earlier hr131 h159 noRed noBlue
  | false =>
    cases h71 : r (Fin.ofNat 217 71) with
    | true => exact part2 r midpoint picked earlier hr131 h159 (Or.inl h71) noRed noBlue
    | false =>
      cases h157 : r (Fin.ofNat 217 157) with
      | true => exact part2 r midpoint picked earlier hr131 h159 (Or.inr h157) noRed noBlue
      | false =>
        cases h75 : r (Fin.ofNat 217 75) with
        | true => exact part3 r midpoint picked earlier hr131 h159 h71 h157 (Or.inl h75) noRed noBlue
        | false =>
          cases h135 : r (Fin.ofNat 217 135) with
          | true => exact part3 r midpoint picked earlier hr131 h159 h71 h157 (Or.inr (Or.inl h135)) noRed noBlue
          | false =>
            cases h67 : r (Fin.ofNat 217 67) with
            | true => exact part3 r midpoint picked earlier hr131 h159 h71 h157 (Or.inr (Or.inr h67)) noRed noBlue
            | false => exact part4 r midpoint picked earlier hr131 h159 h71 h157 h75 h135 h67 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
