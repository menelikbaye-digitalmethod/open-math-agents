import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! The two next-red positions 102 and 104 are each cut into two groups of leaves of a
color decision tree, sized so that each group is one kernel-checkable search certificate. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 102 = true →
    ((c 86 = true) ∨ (c 86 = false ∧ c 74 = false ∧ c 88 = false ∧ c 76 = false)) →
    (∀ q : Nat, 91 < q → q < 102 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 102 = true →
    ((c 86 = false ∧ c 74 = true) ∨ (c 86 = false ∧ c 74 = false ∧ c 88 = true) ∨
      (c 86 = false ∧ c 74 = false ∧ c 88 = false ∧ c 76 = true)) →
    (∀ q : Nat, 91 < q → q < 102 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 104 = true →
    ((c 90 = true) ∨ (c 90 = false ∧ c 84 = true)) →
    (∀ q : Nat, 91 < q → q < 104 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 104 = true →
    ((c 90 = false ∧ c 84 = false)) →
    (∀ q : Nat, 91 < q → q < 104 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c p member anchor red blue
  rcases member with rfl | rfl
  · cases col86 : c 86 with
    | true => exact h1 c anchor red (Or.inl col86) blue
    | false =>
      cases col74 : c 74 with
      | true => exact h2 c anchor red (Or.inl ⟨col86, col74⟩) blue
      | false =>
        cases col88 : c 88 with
        | true => exact h2 c anchor red (Or.inr (Or.inl ⟨col86, col74, col88⟩)) blue
        | false =>
          cases col76 : c 76 with
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr ⟨col86, col74, col88, col76⟩)) blue
          | false => exact h1 c anchor red (Or.inr ⟨col86, col74, col88, col76⟩) blue
  · cases col90 : c 90 with
    | true => exact h3 c anchor red (Or.inl col90) blue
    | false =>
      cases col84 : c 84 with
      | true => exact h3 c anchor red (Or.inr ⟨col90, col84⟩) blue
      | false => exact h4 c anchor red ⟨col90, col84⟩ blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1
