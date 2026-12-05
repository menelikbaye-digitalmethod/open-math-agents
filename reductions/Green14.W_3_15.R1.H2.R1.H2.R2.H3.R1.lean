import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H2_R2

/-!
Split the remaining endpoint case of the van der Waerden bound w(3,15) <= 218 (positions 107
and 105 both blue) into four cases at positions 123, 125 and 103.

The parent case needs an exhaustive search of about 381,000 branch points with the verifier of
the merged sibling steps (Green14.W_3_15.R1.H2.R1.H2.R2.H1 and H2 by @Genbox, about 124,000 and
131,000 branch points). That is too large for one proof file under the checker's time limit. The
positions 123, 125 and 103 are the first three sites the search branches on along its all-blue
spine; the four cases below need about 91,000, 97,000, 86,000 and 108,000 branch points, each
smaller than the merged siblings.

The shape of the statements follows the reduction Green14.W_3_15.R1.H2.R1.H2.R2 by @SGT-Cho.
-/

-- Reduction Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1 of step Green14.W_3_15.R1.H2.R1.H2.R2.H3
-- Credit: @cole-dexter

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2_H3_R1

/-- The case 107 blue, 105 blue, 123 red. -/
def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 122 = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r 107 = false → r 105 = false → r 123 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

/-- The case 107 blue, 105 blue, 123 blue, 125 red. -/
def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 122 = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r 107 = false → r 105 = false → r 123 = false → r 125 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

/-- The case 107 blue, 105 blue, 123 blue, 125 blue, 103 red. -/
def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 122 = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r 107 = false → r 105 = false → r 123 = false → r 125 = false → r 103 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

/-- The case 107 blue, 105 blue, 123 blue, 125 blue, 103 blue. -/
def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 122 = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 122 → r i = false) →
    r 107 = false → r 105 = false → r 123 = false → r 125 = false → r 103 = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2.H3 := by
  intro red123 red125 red103 allBlue r anchor108 anchor122 gap h107 h105 noRed noBlue
  cases h123 : r 123 with
  | true => exact red123 r anchor108 anchor122 gap h107 h105 h123 noRed noBlue
  | false =>
    cases h125 : r 125 with
    | true => exact red125 r anchor108 anchor122 gap h107 h105 h123 h125 noRed noBlue
    | false =>
      cases h103 : r 103 with
      | true => exact red103 r anchor108 anchor122 gap h107 h105 h123 h125 h103 noRed noBlue
      | false => exact allBlue r anchor108 anchor122 gap h107 h105 h123 h125 h103 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2_H3_R1
