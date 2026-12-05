import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 100 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = false ∧ c 81 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = false ∧ c 81 = false ∧ c 78 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = true ∧ c 87 = false ∧ c 81 = false ∧ c 78 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = false ∧ c 101 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = false ∧ c 101 = false ∧ c 77 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = true ∧ c 83 = false ∧ c 101 = false ∧ c 77 = false)) →
    (∀ q : Nat, 91 < q → q < 100 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 100 = true →
    ((c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false ∧ c 74 = true ∧ c 81 = true) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false ∧ c 74 = true ∧ c 81 = false) ∨ (c 90 = false ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 80 = false ∧ c 78 = false ∧ c 76 = false ∧ c 74 = false)) →
    (∀ q : Nat, 91 < q → q < 100 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5⟩ | ⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5⟩ | ⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6⟩ | ⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7⟩ | ⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7⟩ | ⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6⟩ | ⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5, e6_6, e6_7⟩ | ⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5, e7_6, e7_7⟩
  · exact h1 c anchor red (Or.inl (⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5⟩)) blue
  · cases col81_0 : c 81 with
    | false =>
      cases col78_1 : c 78 with
      | false =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, col81_0, col78_1⟩))))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, col81_0, col78_1⟩)))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, col81_0⟩))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6⟩)))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7⟩))))))) blue
  · cases col77_2 : c 77 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7, col77_2⟩)))))))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7, col77_2⟩)))))))) blue
  · exact h2 c anchor red (Or.inl (⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6⟩)) blue
  · cases col81_3 : c 81 with
    | false =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5, e6_6, e6_7, col81_3⟩)))) blue
    | true =>
      exact h2 c anchor red (Or.inr (Or.inl (⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5, e6_6, e6_7, col81_3⟩))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (⟨e7_0, e7_1, e7_2, e7_3, e7_4, e7_5, e7_6, e7_7⟩)))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H4_R1_H4_R1
