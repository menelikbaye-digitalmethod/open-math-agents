import OMAStatements.S_mo_402230

open OMA.S_mo_402230

private theorem factorize {n a b c d : ℕ} :
    form a b c d = n ↔ (c + (a+b)) * (d + (a+b)) = shifted n a b := by
  unfold form shifted
  constructor <;> intro h <;> nlinarith only [h]

theorem OMA.solution : type_of% @OMA.S_mo_402230.main := by
  intro n hn
  constructor
  · intro a b c d ha hb hc hd h
    have hab := Nat.le_mul_of_pos_right a hb
    have hba := Nat.le_mul_of_pos_left b ha
    unfold form at h
    omega
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    let S := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ form a b p.1 p.2 = n}
    let T := ↥(factors n a b)
    have hpos : shifted n a b ≠ 0 := by unfold shifted; omega
    have hf (p : S) := factorize.mp p.property.2.2
    have hdiv (p : S) : shifted n a b / (p.val.1 + (a+b)) = p.val.2 + (a+b) := by
      rw [← hf p, Nat.mul_div_cancel_left]
      have := p.property.1
      omega
    let f : S → T := fun p => ⟨p.val.1 + (a+b), by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨⟨p.val.2 + (a+b), (hf p).symm⟩, hpos⟩, ?_⟩
      rw [hdiv p]
      exact ⟨by have := p.property.1; omega, by have := p.property.2.1; omega⟩⟩
    have he (e : T) := Finset.mem_filter.mp e.property
    let g : T → S := fun e => ⟨(e.val - (a+b), shifted n a b / e.val - (a+b)), by
      obtain ⟨hm, hl, hr⟩ := he e
      change 0 < e.val - (a+b) ∧ 0 < shifted n a b / e.val - (a+b) ∧ _
      refine ⟨by omega, by omega, factorize.mpr ?_⟩
      dsimp
      rw [Nat.sub_add_cancel hl.le, Nat.sub_add_cancel hr.le, Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1]⟩
    have E : S ≃ T := {
      toFun := f
      invFun := g
      left_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · change p.val.1 + (a+b) - (a+b) = _
          omega
        · change shifted n a b / (p.val.1 + (a+b)) - (a+b) = _
          rw [hdiv]
          omega
      right_inv := by
        intro e
        apply Subtype.ext
        exact Nat.sub_add_cancel (he e).2.1.le }
    simpa [T, Nat.card_eq_fintype_card] using Nat.card_congr E
