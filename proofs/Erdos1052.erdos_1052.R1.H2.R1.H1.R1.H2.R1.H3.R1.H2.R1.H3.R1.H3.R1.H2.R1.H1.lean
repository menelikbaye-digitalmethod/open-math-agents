import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

private theorem liftFactor (t k : ℕ) (hp : (2*t+1).Prime) (hne : 2*t+1 ≠ 2)
    (hm : (2*t+1) % 3 = 2) (hd : 2*t+1 ∣ 5 ^ t + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + 5 ^ (t * (2*k+1)) ∧ q % 3 = 2 := by
  refine ⟨2*t+1, hp, hne, ?_, hm⟩
  have ho : Odd (2*k+1) := ⟨k, rfl⟩
  rw [Nat.add_comm 1, pow_mul]
  exact hd.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (5^t) 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact liftFactor _ k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
