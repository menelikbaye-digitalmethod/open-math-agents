import OMAReductions.R_oeis_a338272_R1

theorem OMA.solution : OMA.R_oeis_a338272_R1.H1 := by
  refine fun n hn hn4 => or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨s, d, hs, -, rfl, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have H : ∀ m, Squarefree m → ¬IsSquare (-1 : ZMod m) → ∃ p, p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ p % 4 = 3 :=
    fun m hm h => by simpa using (ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hm).not.1 h
  obtain ⟨p, hp, ⟨t, rfl⟩, -, hp4⟩ := H s hsq fun h' => h (Nat.eq_sq_add_sq_iff_eq_sq_mul.2 ⟨d, _, rfl, h'⟩)
  have h4 : p * t % 4 = 1 := by rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩ <;> ring_nf at hn4 ⊢ <;> omega
  obtain ⟨q, hq, hqt, -, hq4⟩ := H t hsq.of_mul_right fun h' => (ZMod.isSquare_neg_one_iff' hsq.of_mul_right).1 h' dvd_rfl (by rw [Nat.mul_mod, hp4] at h4; omega)
  exact ⟨_, d, hs, h4, hsq, rfl, p, q, hp, hq, fun e => hp.ne_one (Nat.isUnit_iff.1 (hsq _ (mul_dvd_mul_left p (e ▸ hqt)))), hp4, hq4, mul_dvd_mul_left p hqt⟩
