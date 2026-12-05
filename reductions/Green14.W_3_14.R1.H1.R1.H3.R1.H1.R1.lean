import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 103 = true →
    ((c 90 = true ∧ c 104 = true) ∨ (c 90 = true ∧ c 104 = false ∧ c 110 = true) ∨ (c 90 = true ∧ c 104 = false ∧ c 110 = false ∧ c 86 = true) ∨ (c 90 = true ∧ c 104 = false ∧ c 110 = false ∧ c 86 = false) ∨ (c 90 = false ∧ c 88 = true ∧ c 104 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 104 = false ∧ c 106 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 104 = false ∧ c 106 = false)) →
    (∀ q : Nat, 91 < q → q < 103 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 103 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 104 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 104 = false ∧ c 106 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 104 = false ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 104 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 104 = false)) →
    (∀ q : Nat, 91 < q → q < 103 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 103 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = true ∧ c 104 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = true ∧ c 104 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = false ∧ c 80 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = false ∧ c 80 = false)) →
    (∀ q : Nat, 91 < q → q < 103 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 c anchor red blue
  cases col90_0 : c 90 with
  | false =>
    cases col88_1 : c 88 with
    | false =>
      cases col86_2 : c 86 with
      | false =>
        cases col84_3 : c 84 with
        | false =>
          cases col82_4 : c 82 with
          | false =>
            cases col80_5 : c 80 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col86_2, col84_3, col82_4, col80_5⟩)))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col82_4, col80_5⟩)))) blue
          | true =>
            cases col104_6 : c 104 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col82_4, col104_6⟩))) blue
            | true =>
              exact h3 c anchor red (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col82_4, col104_6⟩)) blue
        | true =>
          cases col104_7 : c 104 with
          | false =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col86_2, col84_3, col104_7⟩)))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col104_7⟩)))))) blue
      | true =>
        cases col104_8 : c 104 with
        | false =>
          cases col106_9 : c 106 with
          | false =>
            cases col108_10 : c 108 with
            | false =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col104_8, col106_9, col108_10⟩))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col104_8, col106_9, col108_10⟩)))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col104_8, col106_9⟩))) blue
        | true =>
          exact h2 c anchor red (Or.inl (⟨col90_0, col88_1, col86_2, col104_8⟩)) blue
    | true =>
      cases col104_11 : c 104 with
      | false =>
        cases col106_12 : c 106 with
        | false =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col104_11, col106_12⟩))))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col104_11, col106_12⟩))))))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col104_11⟩)))))) blue
  | true =>
    cases col104_13 : c 104 with
    | false =>
      cases col110_14 : c 110 with
      | false =>
        cases col86_15 : c 86 with
        | false =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col104_13, col110_14, col86_15⟩))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col104_13, col110_14, col86_15⟩)))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inl (⟨col90_0, col104_13, col110_14⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨col90_0, col104_13⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H1_R1
