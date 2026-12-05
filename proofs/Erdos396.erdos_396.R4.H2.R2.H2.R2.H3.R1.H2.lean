import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1.H2 := by
  intro p q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro e i hp hi
    by_cases hq : q = 0
    · subst q
      exact ⟨∅, by simp, by simp⟩
    have hp0 : 0 < p := by omega
    have hpow : 0 < p ^ e := pow_pos hp0 e
    let low := i + p ^ e * (q % p)
    have hlow : low < p ^ (e + 1) := calc
      low < p ^ e + p ^ e * (q % p) := Nat.add_lt_add_right hi _
      _ = p ^ e * (q % p + 1) := by ring
      _ ≤ p ^ (e + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt q hp0))
    have hval : i + p ^ e * q = low + p ^ (e + 1) * (q / p) := calc
      i + p ^ e * q = i + p ^ e * (q % p + p * (q / p)) :=
        congrArg (fun t => i + p ^ e * t) (Nat.mod_add_div q p).symm
      _ = _ := by dsimp [low]; rw [pow_succ]; ring
    have hdiv : q / p < q := Nat.div_lt_self (Nat.pos_of_ne_zero hq) (by omega)
    obtain ⟨J, hcard, hJ⟩ := ih (q / p) hdiv (e + 1) low hp hlow
    have htail : ∀ r ∈ J, e + 1 ≤ r ∧ p ≤ 2 * (((i + p ^ e * q) / p ^ (r - 1)) % p) := by
      intro r hr
      obtain ⟨hrange, hdigit⟩ := hJ r hr
      exact ⟨by omega, by simpa only [hval] using hdigit⟩
    rw [Nat.digits_eq_cons_digits_div (by omega) hq]
    by_cases hd : p ≤ 2 * (q % p)
    · have hnot : e + 1 ∉ J := by
        intro hin
        have := (hJ _ hin).1
        omega
      refine ⟨insert (e + 1) J, ?_, ?_⟩
      · simpa [hd, Finset.card_insert_of_notMem hnot] using Nat.succ_le_succ hcard
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · refine ⟨le_rfl, ?_⟩
          rw [Nat.add_sub_cancel, add_comm i, Nat.mul_add_div hpow, Nat.div_eq_of_lt hi, add_zero]
          exact hd
        · exact htail r hr
    · exact ⟨J, by simpa [hd] using hcard, htail⟩
