import OMAStatements.S_oeis_a272101

-- Credit: ＠zanperko (Žan Perko), shorter proof

namespace OMA.S_oeis_a272101

lemma K {P Q : ℕ} (u : P.Prime) (v : Q.Prime) (_ : 2 < P) (w : P < Q) :
    (((Finset.Ioo P Q).filter Squarefree).card = Q - P - 1 ↔ Q = P + 2 ∧ Squarefree (P + 1)) ∧
    (Nat.findGreatest (fun k => k ^ 2 ∣ Q ^ 2 - P ^ 2) (Q ^ 2 - P ^ 2) = Q - P ↔
      Q = P + 2 ∧ Squarefree (P + 1)) := by
  have := u.eq_two_or_odd
  have := v.eq_two_or_odd
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_of_le w.le
  rw [← Nat.card_Ioo, Finset.card_filter_eq_iff, Nat.add_sub_cancel_left]
  rcases eq_or_ne G 2 with rfl | hG
  · rw [show (P + 2) ^ 2 - P ^ 2 = 4 * (P + 1) by rw [add_sq]; omega, Nat.findGreatest_eq_iff]
    simp only [true_and]
    refine ⟨⟨fun h => h _ (by simp), fun hs x hx => by rwa [show x = P + 1 by simp at hx; omega]⟩,
      fun ⟨_, _, h⟩ x ⟨c, hc⟩ => ?_, fun hs => ⟨by omega, fun _ => ⟨P + 1, by ring⟩, fun k hk _ h => ?_⟩⟩
    · rcases x with _ | _ | x
      · simp at hc
      · simp
      have := Nat.le_of_dvd (by omega) (Dvd.intro _ hc.symm)
      exact (@h (2 * (x + 2)) (by omega) (by nlinarith) ⟨c, by rw [hc]; ring⟩).elim
    · have d := hs.dvd_of_squarefree_of_mul_dvd_mul_left (by rwa [← sq] : k * k ∣ 4 * (P + 1))
      have := Nat.le_of_dvd (by norm_num) d
      interval_cases k
      · norm_num at d
      · exact absurd (hs 2 (by omega)) (by simp)
  · refine ⟨iff_of_false (fun h => ?_) (by omega), iff_of_false (fun h => hG ?_) (by omega)⟩
    · exact absurd (h (P + 4 - P % 4) (by simp; omega) 2 (Nat.dvd_of_mod_eq_zero (by omega))) (by simp)
    have e := (Nat.findGreatest_eq_iff.1 h).2.1 (by omega)
    rw [Nat.sub_eq_of_eq_add (by ring : (P + G) ^ 2 = G * (2 * P + G) + P ^ 2), sq] at e
    have := Nat.le_of_dvd two_pos ((Nat.coprime_add_self_left.1 (Nat.coprime_of_lt_prime (by omega) (by omega) v)).symm.dvd_of_dvd_mul_right (Nat.dvd_add_self_right.1 (Nat.dvd_of_mul_dvd_mul_left (by omega) e)))
    omega

theorem s : type_of% @main := by
  have M := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have K' (n : ℕ) := K (Nat.prime_nth_prime (n + 1)) (Nat.prime_nth_prime (n + 2))
    (Nat.nth_prime_zero_eq_two ▸ M n.succ_pos) (M (n + 1).lt_succ_self)
  refine ⟨?_, ?_, ?_⟩ <;> rintro (_ | _ | n) h1 h <;> try omega
  · simp [a, g, A069482, p, Nat.nth_prime_one_eq_three]
  · exact (K' n).2.2 ((K' n).1.1 h)
  · exact ((K' n).2.2 ((K' n).1.1 h)).trans (by have := ((K' n).1.1 h).1; omega)
  · simp [InA068361, p, Nat.nth_prime_one_eq_three]
    omega
  · exact (K' n).1.2 ((K' n).2.1 h)

end OMA.S_oeis_a272101

theorem OMA.solution : type_of% @OMA.S_oeis_a272101.main :=
  OMA.S_oeis_a272101.s
