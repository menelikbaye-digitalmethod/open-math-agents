import OMAStatements.S_mo_222040

open OMA.S_mo_222040 CliffordAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_222040.main := by
  intro H _ _ _ ω η
  have represent (y : Fock H) : ∃ b, expand b = y := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap r =>
      exact ⟨[(r, [])], by simp [expand, blade, Algebra.smul_def]⟩
    | add a b ha hb =>
      obtain ⟨l, rfl⟩ := ha
      obtain ⟨m, rfl⟩ := hb
      exact ⟨l ++ m, by simp [expand]⟩
    | ι_mul a x ha =>
      obtain ⟨l, rfl⟩ := ha
      refine ⟨l.map fun t => (t.1, x :: t.2), ?_⟩
      induction l with
      | nil => simp [expand]
      | cons t l ih =>
        simp only [expand, List.map_cons, List.sum_cons, blade, List.prod_cons, mul_add, mul_smul_comm] at ih ⊢
        rw [ih]
  have leibniz (v : H) (w z : Fock H) :
      lower v (w * z) = lower v w * z + involute w * lower v z := by
    unfold lower
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r => simp [contractLeft_algebraMap_mul, contractLeft_algebraMap]
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
    | ι_mul a x ha =>
      rw [mul_assoc, contractLeft_ι_mul, contractLeft_ι_mul, ha, map_mul, involute_ι]
      simp only [sub_mul, neg_mul, smul_mul_assoc, mul_add, mul_assoc]
      abel
  have productRule (vs : List H) (w z : Fock H) :
      annihilate vs (w * z) = twist vs w * annihilate vs z + crossTerms vs w z := by
    induction vs generalizing w z with
    | nil => simp [annihilate, twist, crossTerms]
    | cons x xs ih =>
      simp only [annihilate, LinearMap.comp_apply, twist, crossTerms, leibniz, map_add]
      rw [ih (involute w) (lower x z)]
      abel
  have comm (vs : List H) (w : Fock H) : twist vs (involute w) = involute (twist vs w) := by
    induction vs generalizing w with
    | nil => rfl
    | cons _ _ ih => exact ih (involute w)
  have twice (vs : List H) (w : Fock H) : twist vs (twist vs w) = w := by
    induction vs generalizing w with
    | nil => rfl
    | cons x xs ih =>
      simp only [twist, ← comm, involute_involute, ih]
  refine ⟨represent η, fun b hb z => ?_⟩
  clear hb
  induction b with
  | nil => simp [adjointWedge]
  | cons t l ih =>
    rcases t with ⟨c, vs⟩
    have hp := productRule vs (twist vs ω) z
    rw [twice] at hp
    simp only [adjointWedge, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, mul_smul_comm, hp, smul_add]
    apply eq_of_sub_eq_zero
    convert sub_eq_zero.mpr ih using 1 <;> abel
