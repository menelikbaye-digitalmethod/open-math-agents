import OMAReductions.R_oeis_a336744_R1

-- Credit: @eltociear
-- Each base-b digit is < b, so Ssq b m ≤ (log_b m + 1)(b-1)² while m ≥ b^(log_b m); hence Ssq b m < m for m ≥ 4 in base 2 and for m ≥ 64 in base 4. Ssq b m ≥ 1 for m ≥ 1 (the leading digit is nonzero). The finitely many smaller m reach 1 within a few iterations (checked by decide), and strong induction gives that every m ≥ 1 reaches 1; Ssq b 1 = 1 directly.

namespace EltQ_oeis_a336744_R1

open OMA.S_oeis_a336744

theorem small4 : ∀ m < 64, 1 ≤ m → ∃ t < 12, (Ssq 4)^[t] m = 1 := by decide +kernel
theorem small2 : ∀ m < 4, 1 ≤ m → ∃ t < 4, (Ssq 2)^[t] m = 1 := by decide +kernel

theorem ssq_le (b m : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0) :
    Ssq b m ≤ (Nat.log b m + 1) * (b - 1) ^ 2 := by
  unfold Ssq
  rw [← Nat.digits_len b m (by omega) hm]
  have := List.sum_le_card_nsmul ((Nat.digits b m).map (· ^ 2)) ((b - 1) ^ 2) (by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have := Nat.digits_lt_base (by omega) hd
    exact Nat.pow_le_pow_left (by omega) 2)
  simpa using this

theorem ssq_pos (b m : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0) : 1 ≤ Ssq b m := by
  unfold Ssq
  have hne : Nat.digits b m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hl := Nat.getLast_digit_ne_zero b hm
  have hmem : (Nat.digits b m).getLast hne ^ 2 ∈ (Nat.digits b m).map (· ^ 2) :=
    List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩
  have h1 := List.le_sum_of_mem hmem
  have h2 : 1 ≤ (Nat.digits b m).getLast hne ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hl)
  omega

theorem desc (b B L0 : ℕ) (hb : 2 ≤ b) (hB : b ^ L0 ≤ B)
    (hgrow : ∀ L, L0 ≤ L → (L + 1) * (b - 1) ^ 2 < b ^ L) :
    ∀ m, B ≤ m → Ssq b m < m := by
  intro m hm
  have hm0 : m ≠ 0 := by have := Nat.one_le_pow L0 b (by omega); omega
  have hL : L0 ≤ Nat.log b m := Nat.le_log_of_pow_le (by omega) (le_trans hB hm)
  have h1 := ssq_le b m hb hm0
  have h2 := Nat.pow_log_le_self b hm0
  have h3 := hgrow _ hL
  omega

theorem reach (b B : ℕ) (hb : 2 ≤ b) (hdesc : ∀ m, B ≤ m → Ssq b m < m)
    (hsmall : ∀ m < B, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1) :
    ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hmB : m < B
    · exact hsmall m hmB hm
    · have hlt := hdesc m (by omega)
      obtain ⟨t, ht⟩ := ih (Ssq b m) hlt (ssq_pos b m hb (by omega))
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem keyH : ∀ b : ℕ, b = 2 ∨ b = 4 → Ssq b 1 = 1 ∧ ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq b)^[t] m = 1 := by
  rintro b (rfl | rfl)
  · refine ⟨by decide, reach 2 4 le_rfl (desc 2 4 2 le_rfl le_rfl ?_) ?_⟩
    · intro L hL
      induction L, hL using Nat.le_induction with
      | base => norm_num
      | succ L _ ih => rw [pow_succ]; omega
    · intro m hm h1; obtain ⟨t, -, ht⟩ := small2 m hm h1; exact ⟨t, ht⟩
  · refine ⟨by decide, reach 4 64 (by norm_num) (desc 4 64 3 (by norm_num) le_rfl ?_) ?_⟩
    · intro L hL
      induction L, hL using Nat.le_induction with
      | base => norm_num
      | succ L _ ih => rw [pow_succ]; omega
    · intro m hm h1; obtain ⟨t, -, ht⟩ := small4 m hm h1; exact ⟨t, ht⟩

end EltQ_oeis_a336744_R1

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := EltQ_oeis_a336744_R1.keyH
