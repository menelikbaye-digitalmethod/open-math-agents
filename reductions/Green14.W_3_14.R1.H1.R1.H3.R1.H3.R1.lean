import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! The anchored case (91, 101) on the board of 185 points is split by the colors of
the points 90, 84 and 78, following the top of a measured search tree: the four
sub-cases need about 52.8, 53.2, 21.9 and 63.6 thousand branch points. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true → c 90 = true →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true → c 90 = false → c 84 = true →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true → c 90 = false → c 84 = false → c 78 = true →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true → c 90 = false → c 84 = false → c 78 = false →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c anchor red blue
  cases col90 : c 90 with
  | true => exact h1 c anchor red col90 blue
  | false =>
    cases col84 : c 84 with
    | true => exact h2 c anchor red col90 col84 blue
    | false =>
      cases col78 : c 78 with
      | true => exact h3 c anchor red col90 col84 col78 blue
      | false => exact h4 c anchor red col90 col84 col78 blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1
