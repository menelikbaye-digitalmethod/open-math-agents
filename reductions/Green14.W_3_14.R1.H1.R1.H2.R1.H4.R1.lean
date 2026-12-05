import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 99 = true →
    ((c 89 = true ∧ c 88 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = false) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = false ∧ c 88 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = false ∧ c 88 = false)) →
    (∀ q : Nat, 91 < q → q < 99 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 99 = true →
    ((c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = true ∧ c 80 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = true ∧ c 80 = false) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = false ∧ c 80 = true ∧ c 110 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = false ∧ c 80 = true ∧ c 110 = false) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = false ∧ c 80 = false ∧ c 77 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = false ∧ c 104 = false ∧ c 80 = false ∧ c 77 = false)) →
    (∀ q : Nat, 91 < q → q < 99 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 100 = true →
    ((c 90 = true ∧ c 86 = true) ∨ (c 90 = true ∧ c 86 = false ∧ c 83 = true) ∨ (c 90 = true ∧ c 86 = false ∧ c 83 = false ∧ c 101 = true) ∨ (c 90 = true ∧ c 86 = false ∧ c 83 = false ∧ c 101 = false) ∨ (c 90 = false ∧ c 88 = true ∧ c 101 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 101 = false ∧ c 103 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 101 = false ∧ c 103 = false ∧ c 105 = true) ∨ (c 90 = false ∧ c 88 = true ∧ c 101 = false ∧ c 103 = false ∧ c 105 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 87 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 87 = false ∧ c 84 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = true ∧ c 87 = false ∧ c 84 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 89 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true ∧ c 89 = false)) →
    (∀ q : Nat, 91 < q → q < 100 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 100 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = false ∧ c 101 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = false ∧ c 101 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false ∧ c 74 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false ∧ c 74 = false)) →
    (∀ q : Nat, 91 < q → q < 100 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 c p hp anchor red blue
  rcases hp with rfl | rfl
  · cases col89_0 : c 89 with
    | false =>
      cases col86_1 : c 86 with
      | false =>
        cases col101_2 : c 101 with
        | false =>
          cases col104_3 : c 104 with
          | false =>
            cases col80_4 : c 80 with
            | false =>
              cases col77_5 : c 77 with
              | false =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col86_1, col101_2, col104_3, col80_4, col77_5⟩)))))) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col104_3, col80_4, col77_5⟩)))))) blue
            | true =>
              cases col110_6 : c 110 with
              | false =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col104_3, col80_4, col110_6⟩))))) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col104_3, col80_4, col110_6⟩)))) blue
          | true =>
            cases col80_7 : c 80 with
            | false =>
              exact h2 c anchor red (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col104_3, col80_7⟩))) blue
            | true =>
              exact h2 c anchor red (Or.inl (⟨col89_0, col86_1, col101_2, col104_3, col80_7⟩)) blue
        | true =>
          cases col90_8 : c 90 with
          | false =>
            cases col88_9 : c 88 with
            | false =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col86_1, col101_2, col90_8, col88_9⟩))))))))))) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col90_8, col88_9⟩))))))))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col101_2, col90_8⟩)))))))))) blue
      | true =>
        cases col85_10 : c 85 with
        | false =>
          cases col77_11 : c 77 with
          | false =>
            cases col101_12 : c 101 with
            | false =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col85_10, col77_11, col101_12⟩))))))))) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col85_10, col77_11, col101_12⟩)))))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col85_10, col77_11⟩))))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col86_1, col85_10⟩)))))) blue
    | true =>
      cases col88_13 : c 88 with
      | false =>
        cases col86_14 : c 86 with
        | false =>
          cases col84_15 : c 84 with
          | false =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_13, col86_14, col84_15⟩))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_13, col86_14, col84_15⟩)))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inl (⟨col89_0, col88_13, col86_14⟩))) blue
      | true =>
        exact h1 c anchor red (Or.inl (⟨col89_0, col88_13⟩)) blue
  · cases col90_16 : c 90 with
    | false =>
      cases col88_17 : c 88 with
      | false =>
        cases col86_18 : c 86 with
        | false =>
          cases col84_19 : c 84 with
          | false =>
            cases col80_20 : c 80 with
            | false =>
              cases col78_21 : c 78 with
              | false =>
                cases col76_22 : c 76 with
                | false =>
                  cases col74_23 : c 74 with
                  | false =>
                    exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col76_22, col74_23⟩)))))))) blue
                  | true =>
                    exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col76_22, col74_23⟩)))))))) blue
                | true =>
                  exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col76_22⟩))))))) blue
              | true =>
                cases col83_24 : c 83 with
                | false =>
                  cases col101_25 : c 101 with
                  | false =>
                    exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col83_24, col101_25⟩)))))) blue
                  | true =>
                    exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col83_24, col101_25⟩))))) blue
                | true =>
                  exact h4 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col78_21, col83_24⟩)))) blue
            | true =>
              cases col87_26 : c 87 with
              | false =>
                exact h4 c anchor red (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col87_26⟩))) blue
              | true =>
                exact h4 c anchor red (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col80_20, col87_26⟩)) blue
          | true =>
            cases col89_27 : c 89 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_16, col88_17, col86_18, col84_19, col89_27⟩))))))))))))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col84_19, col89_27⟩))))))))))))) blue
        | true =>
          cases col87_28 : c 87 with
          | false =>
            cases col84_29 : c 84 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col87_28, col84_29⟩)))))))))))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col87_28, col84_29⟩))))))))))) blue
          | true =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col86_18, col87_28⟩)))))))))) blue
      | true =>
        cases col101_30 : c 101 with
        | false =>
          cases col103_31 : c 103 with
          | false =>
            cases col105_32 : c 105 with
            | false =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col101_30, col103_31, col105_32⟩))))))))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col101_30, col103_31, col105_32⟩)))))))) blue
          | true =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col101_30, col103_31⟩))))))) blue
        | true =>
          exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col88_17, col101_30⟩)))))) blue
    | true =>
      cases col86_33 : c 86 with
      | false =>
        cases col83_34 : c 83 with
        | false =>
          cases col101_35 : c 101 with
          | false =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_16, col86_33, col83_34, col101_35⟩))))) blue
          | true =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_16, col86_33, col83_34, col101_35⟩)))) blue
        | true =>
          exact h3 c anchor red (Or.inr (Or.inl (⟨col90_16, col86_33, col83_34⟩))) blue
      | true =>
        exact h3 c anchor red (Or.inl (⟨col90_16, col86_33⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1
