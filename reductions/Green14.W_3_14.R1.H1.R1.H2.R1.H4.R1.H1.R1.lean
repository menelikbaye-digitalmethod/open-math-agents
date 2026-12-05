import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 99 = true →
    ((c 89 = true ∧ c 88 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 100 = true) ∨ (c 89 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 100 = false) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = true)) →
    (∀ q : Nat, 91 < q → q < 99 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 99 = true →
    ((c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = false ∧ c 105 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = false ∧ c 105 = false ∧ c 109 = true) ∨ (c 89 = false ∧ c 86 = true ∧ c 85 = false ∧ c 77 = false ∧ c 101 = false ∧ c 105 = false ∧ c 109 = false) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = false ∧ c 88 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = false ∧ c 88 = false ∧ c 84 = true) ∨ (c 89 = false ∧ c 86 = false ∧ c 101 = true ∧ c 90 = false ∧ c 88 = false ∧ c 84 = false)) →
    (∀ q : Nat, 91 < q → q < 99 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1⟩ | ⟨e1_0, e1_1, e1_2⟩ | ⟨e2_0, e2_1, e2_2, e2_3⟩ | ⟨e3_0, e3_1, e3_2, e3_3⟩ | ⟨e4_0, e4_1, e4_2⟩ | ⟨e5_0, e5_1, e5_2, e5_3⟩ | ⟨e6_0, e6_1, e6_2, e6_3, e6_4⟩ | ⟨e7_0, e7_1, e7_2, e7_3, e7_4⟩ | ⟨e8_0, e8_1, e8_2, e8_3⟩ | ⟨e9_0, e9_1, e9_2, e9_3, e9_4⟩ | ⟨e10_0, e10_1, e10_2, e10_3, e10_4⟩
  · exact h1 c anchor red (Or.inl (⟨e0_0, e0_1⟩)) blue
  · exact h1 c anchor red (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2⟩))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3⟩)))) blue
  · cases col100_0 : c 100 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, col100_0⟩)))))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, col100_0⟩))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e4_0, e4_1, e4_2⟩))))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e5_0, e5_1, e5_2, e5_3⟩))))))) blue
  · exact h2 c anchor red (Or.inl (⟨e6_0, e6_1, e6_2, e6_3, e6_4⟩)) blue
  · cases col105_1 : c 105 with
    | false =>
      cases col109_2 : c 109 with
      | false =>
        exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4, col105_1, col109_2⟩))))) blue
      | true =>
        exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4, col105_1, col109_2⟩)))) blue
    | true =>
      exact h2 c anchor red (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4, col105_1⟩))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e8_0, e8_1, e8_2, e8_3⟩)))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e9_0, e9_1, e9_2, e9_3, e9_4⟩))))))) blue
  · cases col84_3 : c 84 with
    | false =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e10_0, e10_1, e10_2, e10_3, e10_4, col84_3⟩)))))))) blue
    | true =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e10_0, e10_1, e10_2, e10_3, e10_4, col84_3⟩)))))))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1_H1_R1
