import OMAStatements.S_mo_484868

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_mo_484868 in
theorem OMA.gen (n : ℕ) : ∀ (A B C : ℕ) (i j k : Bool),
    (∑ x : Word n, ∑ y : Word n,
      if A + i.toNat ≤ value n x ∧ B + j.toNat ≤ value n y ∧ C + k.toNat ≤ sumValue n x y then 1 else 0)
    = get (digits n A B C) i j k := by
  induction n with
  | zero =>
    intro A B C i j k
    show (∑ x : Unit, ∑ y : Unit, if A + i.toNat ≤ 0 ∧ B + j.toNat ≤ 0 ∧ C + k.toNat ≤ 0 then 1 else 0) = _
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.le_zero]
    cases i <;> cases j <;> cases k <;> rfl
  | succ n ih =>
    intro A B C i j k
    have key : ∀ (A v : ℕ) (i b : Bool),
        (A + i.toNat ≤ 2 * v + b.toNat) ↔ (A/2 + (borrow A i b).toNat ≤ v) := by
      intro A v i b
      unfold borrow
      have := b.toNat_le
      have := i.toNat_le
      by_cases h : b.toNat < A % 2 + i.toNat <;> simp only [h, decide_true, decide_false,
        Bool.toNat_true, Bool.toNat_false] <;> omega
    have gt : ∀ (f : Bool → Bool → Bool → ℕ), get (tab f) i j k = f i j k := by
      intro f
      cases i <;> cases j <;> cases k <;> rfl
    simp only [digits, gt, ← ih]
    change (∑ x : Bool × Word n, ∑ y : Bool × Word n,
      if A + i.toNat ≤ 2 * value n x.2 + x.1.toNat ∧ B + j.toNat ≤ 2 * value n y.2 + y.1.toNat ∧
        C + k.toNat ≤ 2 * sumValue n x.2 y.2 + (xor x.1 y.1).toNat then 1 else 0) = _
    simp only [Fintype.sum_prod_type, key]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_484868.main := by
  intro n s t _ _ _ _
  rw [← OMA.gen]
  simp [OMA.S_mo_484868.count]
