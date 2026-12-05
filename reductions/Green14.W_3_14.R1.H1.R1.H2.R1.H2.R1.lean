import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = true ∧ c 88 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 84 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 84 = false ∧ c 80 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = true)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = false)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = true ∧ c 104 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = true ∧ c 104 = false ∧ c 107 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = true ∧ c 77 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = true ∧ c 77 = false ∧ c 74 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = true ∧ c 77 = false ∧ c 74 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = true)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = false ∧ c 110 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = false)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c anchor red blue
  cases col89_0 : c 89 with
  | false =>
    cases col98_1 : c 98 with
    | false =>
      cases col83_2 : c 83 with
      | false =>
        cases col80_3 : c 80 with
        | false =>
          cases col104_4 : c 104 with
          | false =>
            cases col77_5 : c 77 with
            | false =>
              cases col107_6 : c 107 with
              | false =>
                cases col74_7 : c 74 with
                | false =>
                  exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_6, col74_7⟩))))) blue
                | true =>
                  exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_6, col74_7⟩))))) blue
              | true =>
                exact h4 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_6⟩)))) blue
            | true =>
              cases col107_8 : c 107 with
              | false =>
                cases col110_9 : c 110 with
                | false =>
                  exact h4 c anchor red (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_8, col110_9⟩))) blue
                | true =>
                  exact h4 c anchor red (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_8, col110_9⟩)) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_5, col107_8⟩)))))))) blue
          | true =>
            cases col77_10 : c 77 with
            | false =>
              cases col74_11 : c 74 with
              | false =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_10, col74_11⟩)))))))) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_10, col74_11⟩))))))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_4, col77_10⟩)))))) blue
        | true =>
          cases col104_12 : c 104 with
          | false =>
            cases col107_13 : c 107 with
            | false =>
              cases col110_14 : c 110 with
              | false =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_12, col107_13, col110_14⟩))))) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_12, col107_13, col110_14⟩)))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_12, col107_13⟩))) blue
          | true =>
            exact h3 c anchor red (Or.inl (⟨col89_0, col98_1, col83_2, col80_3, col104_12⟩)) blue
      | true =>
        cases col104_15 : c 104 with
        | false =>
          cases col107_16 : c 107 with
          | false =>
            cases col110_17 : c 110 with
            | false =>
              cases col113_18 : c 113 with
              | false =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col98_1, col83_2, col104_15, col107_16, col110_17, col113_18⟩))))))))) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col104_15, col107_16, col110_17, col113_18⟩))))))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col104_15, col107_16, col110_17⟩)))))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col104_15, col107_16⟩))))))) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col83_2, col104_15⟩)))))) blue
    | true =>
      cases col109_19 : c 109 with
      | false =>
        cases col113_20 : c 113 with
        | false =>
          cases col117_21 : c 117 with
          | false =>
            cases col85_22 : c 85 with
            | false =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col109_19, col113_20, col117_21, col85_22⟩))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col98_1, col109_19, col113_20, col117_21, col85_22⟩)))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inl (⟨col89_0, col98_1, col109_19, col113_20, col117_21⟩))) blue
        | true =>
          exact h2 c anchor red (Or.inl (⟨col89_0, col98_1, col109_19, col113_20⟩)) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col89_0, col98_1, col109_19⟩))))))) blue
  | true =>
    cases col88_23 : c 88 with
    | false =>
      cases col84_24 : c 84 with
      | false =>
        cases col80_25 : c 80 with
        | false =>
          cases col78_26 : c 78 with
          | false =>
            cases col76_27 : c 76 with
            | false =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_23, col84_24, col80_25, col78_26, col76_27⟩))))))) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_23, col84_24, col80_25, col78_26, col76_27⟩)))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_23, col84_24, col80_25, col78_26⟩))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col89_0, col88_23, col84_24, col80_25⟩)))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inl (⟨col89_0, col88_23, col84_24⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨col89_0, col88_23⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1
