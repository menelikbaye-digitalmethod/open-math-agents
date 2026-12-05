import OMAStatements.S_oeis_a237495

open OMA.S_oeis_a237495

/-- The shift by 1 makes natural subtraction in the chain exact over the integers. -/
private theorem castChainTerm (p i : ℕ) :
    (chainTerm p i : ℤ) = (2 : ℤ) ^ i * ((p : ℤ) + 1) - 1 := by
  have h : 0 < (2 : ℕ) ^ i * (p + 1) := by positivity
  unfold chainTerm
  rw [Nat.cast_sub h]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a237495.main := by
  intro dickson
  let a (j : Fin 5 × Bool) : ℤ := 2 ^ (j.1 : ℕ)
  let b (j : Fin 5 × Bool) : ℤ := a j + if j.2 then 1 else -1
  have evalForms (p : ℕ) (j : Fin 5 × Bool) :
      a j * (p : ℤ) + b j = a j * ((p : ℤ) + 1) + (if j.2 then 1 else -1) := by
    dsimp [b]
    ring
  have positive (j : Fin 5 × Bool) : 0 < a j := by
    dsimp [a]
    positivity
  -- At p = q - 1, every form is congruent to 1 or -1 modulo q.
  have admissible (q : ℕ) (hq : q.Prime) :
      ∃ n : ℕ, 0 < n ∧ ∀ j, ¬ (q : ℤ) ∣ a j * (n : ℤ) + b j := by
    have hqOne : 1 < q := hq.one_lt
    refine ⟨q - 1, by omega, ?_⟩
    intro j hd
    have hshift : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by omega
    rw [evalForms, hshift] at hd
    have hmul : (q : ℤ) ∣ a j * (q : ℤ) := dvd_mul_left _ _
    have hsign : (q : ℤ) ∣ (if j.2 then 1 else -1) := (dvd_add_right hmul).mp hd
    have hnot : ¬ (q : ℤ) ∣ (1 : ℤ) := by
      exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hqOne)
    cases hj : j.2 <;> simp [hj, hnot] at hsign
  refine (dickson (Fin 5 × Bool) a b positive admissible).mono ?_
  intro p hp i
  have hminus := hp.2 (i, false)
  have hplus := hp.2 (i, true)
  have lower : a (i, false) * (p : ℤ) + b (i, false) = (chainTerm p i : ℤ) := by
    rw [evalForms, castChainTerm]
    simp [a, sub_eq_add_neg]
  have upper : a (i, true) * (p : ℤ) + b (i, true) = ((chainTerm p i + 2 : ℕ) : ℤ) := by
    rw [evalForms, Nat.cast_add, castChainTerm]
    simp [a]
    ring
  rw [lower, Int.toNat_natCast] at hminus
  rw [upper, Int.toNat_natCast] at hplus
  exact ⟨hminus, hplus⟩
