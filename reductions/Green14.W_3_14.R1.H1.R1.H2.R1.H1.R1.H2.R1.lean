import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = false ∧ c 88 = false ∧ c 86 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = false ∧ c 88 = false ∧ c 86 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = false ∧ c 84 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = false ∧ c 84 = false ∧ c 102 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = false ∧ c 84 = false ∧ c 102 = false ∧ c 108 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = true ∧ c 111 = false ∧ c 117 = false ∧ c 90 = false ∧ c 96 = false ∧ c 84 = false ∧ c 102 = false ∧ c 108 = false) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = false ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = false ∧ c 75 = false ∧ c 111 = true ∧ c 69 = false ∧ c 90 = false ∧ c 96 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5⟩ | ⟨e1_0, e1_1, e1_2, e1_3⟩ | ⟨e2_0, e2_1, e2_2, e2_3, e2_4⟩ | ⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5⟩ | ⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6⟩ | ⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6⟩ | ⟨e6_0, e6_1, e6_2, e6_3, e6_4⟩ | ⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5⟩ | ⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6⟩
  · cases col86_0 : c 86 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inl (⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5, col86_0⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5, col86_0⟩)) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3⟩)))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3, e2_4⟩))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5⟩)))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6⟩)))))) blue
  · cases col84_1 : c 84 with
    | false =>
      cases col102_2 : c 102 with
      | false =>
        cases col108_3 : c 108 with
        | false =>
          exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6, col84_1, col102_2, col108_3⟩))))) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6, col84_1, col102_2, col108_3⟩)))) blue
      | true =>
        exact h2 c anchor red (Or.inr (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6, col84_1, col102_2⟩))) blue
    | true =>
      exact h2 c anchor red (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6, col84_1⟩)) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e6_0, e6_1, e6_2, e6_3, e6_4⟩)))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5⟩))))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6⟩))))))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1_H2_R1
