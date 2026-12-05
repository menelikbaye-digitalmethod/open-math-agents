import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1 of step Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = false →
    (r (Fin.ofNat 217 149) = true ∨ r (Fin.ofNat 217 139) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = false →
    r (Fin.ofNat 217 149) = false →
    r (Fin.ofNat 217 139) = false →
    (r (Fin.ofNat 217 119) = true ∨ r (Fin.ofNat 217 129) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = false →
    r (Fin.ofNat 217 149) = false →
    r (Fin.ofNat 217 139) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 129) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro part1 part2 part3 part4 r midpoint picked earlier hb134 hb104 hb124 noRed noBlue
  cases h145 : r (Fin.ofNat 217 145) with
  | true => exact part1 r midpoint picked earlier hb134 hb104 hb124 h145 noRed noBlue
  | false =>
    cases h149 : r (Fin.ofNat 217 149) with
    | true => exact part2 r midpoint picked earlier hb134 hb104 hb124 h145 (Or.inl h149) noRed noBlue
    | false =>
      cases h139 : r (Fin.ofNat 217 139) with
      | true => exact part2 r midpoint picked earlier hb134 hb104 hb124 h145 (Or.inr h139) noRed noBlue
      | false =>
        cases h119 : r (Fin.ofNat 217 119) with
        | true => exact part3 r midpoint picked earlier hb134 hb104 hb124 h145 h149 h139 (Or.inl h119) noRed noBlue
        | false =>
          cases h129 : r (Fin.ofNat 217 129) with
          | true => exact part3 r midpoint picked earlier hb134 hb104 hb124 h145 h149 h139 (Or.inr h129) noRed noBlue
          | false => exact part4 r midpoint picked earlier hb134 hb104 hb124 h145 h149 h139 h119 h129 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
