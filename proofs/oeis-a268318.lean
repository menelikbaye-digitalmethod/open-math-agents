import OMAStatements.S_oeis_a268318

open OMA.S_oeis_a268318

private theorem count_grid {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (hc : w.Coprime h) :
    total h w = h+w-1 := by
  have hf : (Finset.Ioo 0 w).filter (fun j => ¬ w ∣ j*h) = Finset.Ioo 0 w := by
    apply Finset.filter_true_of_mem
    intro j hj hd
    obtain ⟨hp,hl⟩ := Finset.mem_Ioo.mp hj
    exact (Nat.not_le_of_lt hl) (Nat.le_of_dvd hp (hc.dvd_of_dvd_mul_right hd))
  have maps : ((Finset.Ioo 0 w : Finset ℕ) : Set ℕ).MapsTo (fun j => j*h/w) (Finset.range h) := by
    intro j hj
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [mul_comm h w]
    exact Nat.mul_lt_mul_of_pos_right (Finset.mem_Ioo.mp hj).2 hh
  simp only [total, diagonalRow, if_neg (Nat.ne_of_gt hw), hf, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    ← Finset.card_eq_sum_card_fiberwise maps, Nat.card_Ioo]
  omega

private theorem totals (n : ℕ) :
    total (Nat.fib (n+1)) (Nat.fib n) = Nat.fib (n+2)-1 ∧
    total (Nat.fib n) (Nat.fib (n+1)) = Nat.fib (n+2)-1 := by
  cases n with
  | zero => decide
  | succ n =>
    have hc := Nat.fib_coprime_fib_succ (n+1)
    have h₁ : 0 < Nat.fib (n+1) := Nat.fib_pos.mpr (by omega)
    have h₂ : 0 < Nat.fib (n+1+1) := Nat.fib_pos.mpr (by omega)
    rw [count_grid h₂ h₁ hc, count_grid h₁ h₂ hc.symm, Nat.fib_add_two (n := n+1)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a268318.main := by
  intro n
  refine ⟨(totals n).1, (totals n).2, ?_⟩
  cases n with
  | zero => decide
  | succ n =>
    let a := Nat.fib (n+1)
    let b := Nat.fib (n+1+1)
    have ha : 0 < a := Nat.fib_pos.mpr (by omega)
    have hb : 0 < b := Nat.fib_pos.mpr (by omega)
    unfold voids
    rw [(totals (n+1+1)).1, (totals (n+1)).1, Nat.fib_add_two (n := n+1+1),
      Nat.fib_add_two (n := n+1)]
    change (a+b)*b - (b+(a+b)-1) = b*a-(a+b-1) + 2*b.choose 2
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have htwo : 2 * b.choose 2 = b*(b-1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one b)]
    rw [htwo,hu,hv]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [show (u+1)+(v+1)-1 = u+v+1 by omega,
      show (v+1)+((u+1)+(v+1))-1 = u+2*v+2 by omega]
    apply Nat.sub_eq_of_eq_add
    have hab : (v+1)*(u+1) = u*v + (u+v+1) := by ring
    rw [hab, Nat.add_sub_cancel]
    ring
