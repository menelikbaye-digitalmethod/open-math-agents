import OMAStatements.S_mo_188392
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_188392
theorem OMA.solution : type_of% @OMA.S_mo_188392.main := by
  constructor
  · intro m x y u v h
    induction h with
    | nil => simp
    | step w e ih =>
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast <;> omega
  · intro k
    induction k with
    | zero => intro l r;cases l <;> cases r <;> decide
    | succ k ih =>
      have p := ih false false;have q := ih false true
      have r := ih true false;have s := ih true true
      simp only [Bool.and_self,Bool.or_self,Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or,
        Bool.false_eq_true,if_false,if_true] at p q r s
      intro l t
      cases l <;> cases t <;> simp [Nat.mul_succ,cost,p.2,q.2,r.2,s.2] <;> omega
