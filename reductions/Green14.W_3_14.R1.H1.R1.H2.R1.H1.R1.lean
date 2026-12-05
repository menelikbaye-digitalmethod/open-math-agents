import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = true ∧ c 90 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = false) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = false ∧ c 88 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = false ∧ c 88 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = false ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = false ∧ c 90 = false ∧ c 96 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = false ∧ c 90 = false ∧ c 96 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = true ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = true ∧ c 90 = false ∧ c 96 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = true ∧ c 90 = false ∧ c 96 = false ∧ c 84 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = true ∧ c 90 = false ∧ c 96 = false ∧ c 84 = false ∧ c 102 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = true ∧ c 90 = false ∧ c 96 = false ∧ c 84 = false ∧ c 102 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = true ∧ c 63 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = true ∧ c 63 = false ∧ c 57 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = true ∧ c 63 = false ∧ c 57 = false)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = true ∧ c 123 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = true ∧ c 123 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = false ∧ c 123 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = false ∧ c 123 = false ∧ c 57 = true ∧ c 129 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = false ∧ c 123 = false ∧ c 57 = true ∧ c 129 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = false ∧ c 69 = false ∧ c 117 = false ∧ c 63 = false ∧ c 123 = false ∧ c 57 = false)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c anchor red blue
  cases col81_0 : c 81 with
  | false =>
    cases col105_1 : c 105 with
    | false =>
      cases col75_2 : c 75 with
      | false =>
        cases col111_3 : c 111 with
        | false =>
          cases col69_4 : c 69 with
          | false =>
            cases col117_5 : c 117 with
            | false =>
              cases col63_6 : c 63 with
              | false =>
                cases col123_7 : c 123 with
                | false =>
                  cases col57_8 : c 57 with
                  | false =>
                    exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_7, col57_8⟩)))))) blue
                  | true =>
                    cases col129_9 : c 129 with
                    | false =>
                      exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_7, col57_8, col129_9⟩)))))) blue
                    | true =>
                      exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_7, col57_8, col129_9⟩))))) blue
                | true =>
                  exact h4 c anchor red (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_7⟩)))) blue
              | true =>
                cases col123_10 : c 123 with
                | false =>
                  exact h4 c anchor red (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_10⟩))) blue
                | true =>
                  exact h4 c anchor red (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_6, col123_10⟩)) blue
            | true =>
              cases col63_11 : c 63 with
              | false =>
                cases col57_12 : c 57 with
                | false =>
                  exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_11, col57_12⟩))))))))) blue
                | true =>
                  exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_11, col57_12⟩))))))))) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col117_5, col63_11⟩)))))))) blue
          | true =>
            cases col90_13 : c 90 with
            | false =>
              cases col96_14 : c 96 with
              | false =>
                cases col84_15 : c 84 with
                | false =>
                  cases col102_16 : c 102 with
                  | false =>
                    exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col90_13, col96_14, col84_15, col102_16⟩))))))) blue
                  | true =>
                    exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col90_13, col96_14, col84_15, col102_16⟩)))))) blue
                | true =>
                  exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col90_13, col96_14, col84_15⟩))))) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col90_13, col96_14⟩)))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_4, col90_13⟩))) blue
        | true =>
          cases col69_17 : c 69 with
          | false =>
            cases col90_18 : c 90 with
            | false =>
              cases col96_19 : c 96 with
              | false =>
                exact h3 c anchor red (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_17, col90_18, col96_19⟩)) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col81_0, col105_1, col75_2, col111_3, col69_17, col90_18, col96_19⟩))))))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_17, col90_18⟩))))))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_3, col69_17⟩)))))))) blue
      | true =>
        cases col111_20 : c 111 with
        | false =>
          cases col117_21 : c 117 with
          | false =>
            cases col90_22 : c 90 with
            | false =>
              cases col96_23 : c 96 with
              | false =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_20, col117_21, col90_22, col96_23⟩))))))) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_20, col117_21, col90_22, col96_23⟩)))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_20, col117_21, col90_22⟩))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_20, col117_21⟩)))) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inl (⟨col81_0, col105_1, col75_2, col111_20⟩))) blue
    | true =>
      cases col90_24 : c 90 with
      | false =>
        cases col96_25 : c 96 with
        | false =>
          cases col102_26 : c 102 with
          | false =>
            cases col88_27 : c 88 with
            | false =>
              exact h2 c anchor red (Or.inl (⟨col81_0, col105_1, col90_24, col96_25, col102_26, col88_27⟩)) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col81_0, col105_1, col90_24, col96_25, col102_26, col88_27⟩))))))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col90_24, col96_25, col102_26⟩))))))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col90_24, col96_25⟩)))))))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col105_1, col90_24⟩))))))) blue
  | true =>
    cases col90_28 : c 90 with
    | false =>
      cases col96_29 : c 96 with
      | false =>
        cases col98_30 : c 98 with
        | false =>
          cases col84_31 : c 84 with
          | false =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col90_28, col96_29, col98_30, col84_31⟩)))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col81_0, col90_28, col96_29, col98_30, col84_31⟩))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col81_0, col90_28, col96_29, col98_30⟩)))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inl (⟨col81_0, col90_28, col96_29⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨col81_0, col90_28⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1
