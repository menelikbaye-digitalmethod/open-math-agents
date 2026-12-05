import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 105 = true →
    ((c 90 = true ∧ c 110 = true) ∨ (c 90 = true ∧ c 110 = false ∧ c 107 = true) ∨ (c 90 = true ∧ c 110 = false ∧ c 107 = false ∧ c 86 = true) ∨ (c 90 = true ∧ c 110 = false ∧ c 107 = false ∧ c 86 = false) ∨ (c 90 = false ∧ c 88 = true ∧ c 106 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 106 = false ∧ c 108 = false ∧ c 110 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false ∧ c 112 = true)) →
    (∀ q : Nat, 91 < q → q < 105 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 105 = true →
    ((c 90 = false ∧ c 88 = true ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false ∧ c 112 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 106 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 106 = false ∧ c 108 = false ∧ c 110 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 106 = true)) →
    (∀ q : Nat, 91 < q → q < 105 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 105 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 106 = false ∧ c 108 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = false)) →
    (∀ q : Nat, 91 < q → q < 105 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H2 := by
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
            exact h3 c anchor red (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col86_2, col84_3, col82_4⟩)))) blue
          | true =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col82_4⟩)))) blue
        | true =>
          cases col106_5 : c 106 with
          | false =>
            cases col108_6 : c 108 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col106_5, col108_6⟩))) blue
            | true =>
              exact h3 c anchor red (Or.inl (⟨col90_0, col88_1, col86_2, col84_3, col106_5, col108_6⟩)) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col86_2, col84_3, col106_5⟩)))))) blue
      | true =>
        cases col106_7 : c 106 with
        | false =>
          cases col108_8 : c 108 with
          | false =>
            cases col110_9 : c 110 with
            | false =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col106_7, col108_8, col110_9⟩)))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col106_7, col108_8, col110_9⟩))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col106_7, col108_8⟩)))) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inl (⟨col90_0, col88_1, col86_2, col106_7⟩))) blue
    | true =>
      cases col106_10 : c 106 with
      | false =>
        cases col108_11 : c 108 with
        | false =>
          cases col110_12 : c 110 with
          | false =>
            cases col112_13 : c 112 with
            | false =>
              exact h2 c anchor red (Or.inl (⟨col90_0, col88_1, col106_10, col108_11, col110_12, col112_13⟩)) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col88_1, col106_10, col108_11, col110_12, col112_13⟩)))))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col106_10, col108_11, col110_12⟩)))))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col106_10, col108_11⟩))))))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col88_1, col106_10⟩)))))) blue
  | true =>
    cases col110_14 : c 110 with
    | false =>
      cases col107_15 : c 107 with
      | false =>
        cases col86_16 : c 86 with
        | false =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col110_14, col107_15, col86_16⟩))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col110_14, col107_15, col86_16⟩)))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inl (⟨col90_0, col110_14, col107_15⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨col90_0, col110_14⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H2_R1
