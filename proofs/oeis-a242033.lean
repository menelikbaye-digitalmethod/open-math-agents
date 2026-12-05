import OMAStatements.S_oeis_a242033

open OMA.S_oeis_a242033 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a242033.main := by
  intro p hp hp2
  classical
  have h := hp.two_le
  have hF : ∀ r, r.Prime → r < p → r ∣ (p - 1)! ^ 3 := fun r hr h =>
    dvd_pow (dvd_factorial hr.pos (by omega)) three_ne_zero
  have hw : p ∣ (p - 1)! ^ 3 + 1 := by norm_num [← ZMod.natCast_eq_zero_iff, @ZMod.wilsons_lemma _ ⟨hp⟩]
  have h8 : 3 < (p - 1)! ^ 3 := Nat.lt_pow_self (one_lt_factorial.2 (by omega))
  have h2 := hF 2 prime_two (by omega)
  generalize (p - 1)! ^ 3 = Y at *
  rcases Y with _ | X
  · omega
  have hm : minFac (X + 2) = p := le_antisymm (minFac_le_of_dvd h hw) ((le_minFac.2 fun r hr hd =>
    not_lt.1 fun hl => hr.not_dvd_one ((Nat.dvd_add_right (hF _ hr hl)).1 hd)).resolve_left (by omega))
  have hT : IsTerm (X + 3) := by
    refine ⟨⟨X / 2 + 2, by omega⟩, by omega, hm.trans_lt (not_le.1 fun hl => ?_)⟩
    have hr := minFac_prime (by omega : X ≠ 1)
    obtain hl | rfl := hl.lt_or_eq
    · exact hr.not_dvd_one ((Nat.dvd_add_right (minFac_dvd _)).1 (hF _ hr hl))
    · have := Nat.le_of_dvd two_pos ((Nat.dvd_add_right (minFac_dvd _)).1 hw)
      omega
  exact ⟨count IsTerm (X + 3) + 1, le_add_self, by simp [a, seq, nth_count hT, hm]⟩
