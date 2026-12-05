import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = false ∧ c 81 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = false ∧ c 81 = false ∧ c 77 = true) ∨ (c 89 = false ∧ c 98 = true ∧ c 109 = false ∧ c 113 = false ∧ c 117 = false ∧ c 85 = false ∧ c 81 = false ∧ c 77 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = true)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = false ∧ c 116 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = false ∧ c 116 = false ∧ c 119 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = true ∧ c 104 = false ∧ c 107 = false ∧ c 110 = false ∧ c 113 = false ∧ c 116 = false ∧ c 119 = false)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1, e0_2, e0_3⟩ | ⟨e1_0, e1_1, e1_2, e1_3, e1_4⟩ | ⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5⟩ | ⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5⟩ | ⟨e4_0, e4_1, e4_2, e4_3⟩ | ⟨e5_0, e5_1, e5_2, e5_3, e5_4⟩ | ⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5⟩ | ⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5, e7_6⟩ | ⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6⟩
  · exact h1 c anchor red (Or.inl (⟨e0_0, e0_1, e0_2, e0_3⟩)) blue
  · exact h1 c anchor red (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4⟩))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5⟩)))) blue
  · cases col81_0 : c 81 with
    | false =>
      cases col77_1 : c 77 with
      | false =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, col81_0, col77_1⟩))))))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, col81_0, col77_1⟩)))))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, col81_0⟩))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e4_0, e4_1, e4_2, e4_3⟩))))))) blue
  · exact h2 c anchor red (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4⟩)) blue
  · exact h2 c anchor red (Or.inr (Or.inl (⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5⟩))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5, e7_6⟩)))) blue
  · cases col116_2 : c 116 with
    | false =>
      cases col119_3 : c 119 with
      | false =>
        exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6, col116_2, col119_3⟩)))))) blue
      | true =>
        exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6, col116_2, col119_3⟩)))))) blue
    | true =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5, e8_6, col116_2⟩))))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1_H2_R1
