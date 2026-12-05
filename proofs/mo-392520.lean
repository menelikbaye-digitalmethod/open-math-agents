import OMAStatements.S_mo_392520

-- Pointwise order, plus a < b whenever a 0 < b 0 and b 0 >= 2; grind checks the order laws and additivity.
def R {n} (a b : Fin (n+2) → ℕ) := (∀ i, a i ≤ b i) ∨ a 0 < b 0 ∧ 1 < b 0

theorem OMA.solution : type_of% @OMA.S_mo_392520.main := fun n => ⟨{ le := R, lt := fun a b => R a b ∧ ¬R b a, le_refl := by simp [R], le_trans := by grind [R], le_antisymm := by grind [R] }, fun _ => .inl (by simp), fun a b c d => (by grind [R, Pi.add_apply] : R a b → R c d → R (a+c) (b+d)), (↑), (1 - ·), 1, .inr (by simp), (Or.elim · (fun g => by simpa using g 1) (by simp))⟩
