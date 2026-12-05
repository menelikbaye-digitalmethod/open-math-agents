import OMAStatements.S_oeis_a251724

open OMA.S_oeis_a251724

theorem OMA.solution : type_of% @OMA.S_oeis_a251724.main := by
  intro hyp
  apply monotone_nat_of_le_succ
  intro i
  let p := primeAt i
  let q := primeAt (i+1)
  have hprime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have hnext {r : ℕ} (hr : r.Prime) (hpr : p < r) : q ≤ r := by
    by_contra! h
    have hle : r ≤ p := Nat.le_nth_of_lt_nth_succ h hr
    omega
  have hw : ∃ r : ℕ, r.Prime ∧ p^2 < r ∧ r < q^2 := by
    rcases hyp with hl | hb
    · obtain ⟨r, hr, h1, h2⟩ := hl p hprime.pos
      exact ⟨r, hr, h1, h2.trans_le (Nat.pow_le_pow_left hlt 2)⟩
    · by_cases hz : i = 0
      · subst i
        exact ⟨5, by decide, by norm_num [p, primeAt], by norm_num [q, primeAt]⟩
      · have hc := hb i (Nat.pos_of_ne_zero hz)
        obtain ⟨r, hm⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hc)
        obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hm
        exact ⟨r, hr, (Finset.mem_Ioo.mp hI).1, (Finset.mem_Ioo.mp hI).2⟩
  obtain ⟨r, hr, hpr, hrq⟩ := hw
  change ((Finset.Icc p (p^2)).filter Nat.Prime).card ≤
    ((Finset.Icc q (q^2)).filter Nat.Prime).card
  apply Finset.card_le_card_of_injOn (fun x => if x = p then r else x)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    have := hprime.two_le
    have := Nat.pow_le_pow_left hlt.le 2
    split_ifs
    · exact ⟨⟨hnext hr (by nlinarith), hrq.le⟩, hr⟩
    · exact ⟨⟨hnext hx.2 (by omega), by omega⟩, hx.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy hxy
    split_ifs at hxy <;> omega
