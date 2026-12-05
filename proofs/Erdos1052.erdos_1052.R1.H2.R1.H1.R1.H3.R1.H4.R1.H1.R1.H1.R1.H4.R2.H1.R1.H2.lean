import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1

/- References:
Left to Solve contributors, parent reduction and its forced_member lemma (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R2.H1.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src)

private theorem repeated_prime_factor {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hp : p ∈ S) : p ∈ n.primeFactors := by
  obtain ⟨hprime, _, hsq⟩ := (hS p).mp hp
  exact Nat.mem_primeFactors.mpr
    ⟨hprime, (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn.2.ne'⟩

private theorem forced_member {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q % 3 = 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ S := by
  have hqn : q ∣ n := (cop2 hq h2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)
  have hqf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hne : n.factorization q ≠ 1 := by
    intro h1
    have := hsimple q hqf h2 h1
    omega
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  exact (hS q).2 ⟨hq, h2, (hq.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩

private theorem dvd_at_residue {q e : ℕ}
    (hperiod : (q : ZMod 41) ^ 40 = 1) (hd : 41 ∣ 1 + q ^ e) :
    41 ∣ 1 + q ^ (e % 40) := by
  have hz : (1 : ZMod 41) + (q : ZMod 41) ^ e = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (1 + q ^ e) 41).mpr hd
  have hpow : (q : ZMod 41) ^ (e % 40) = (q : ZMod 41) ^ e := by
    calc
      (q : ZMod 41) ^ (e % 40) =
          (q : ZMod 41) ^ (e % 40) * ((q : ZMod 41) ^ 40) ^ (e / 40) := by
            rw [hperiod, one_pow, mul_one]
      _ = (q : ZMod 41) ^ e := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  apply (ZMod.natCast_eq_zero_iff _ 41).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hpow] using hz

private theorem residue_641 :
    ∀ r : Fin 40, 41 ∣ 1 + (641 : ℕ) ^ r.val → r.val = 20 := by decide

private theorem residue_75068993 :
    ∀ r : Fin 40, 41 ∣ 1 + (75068993 : ℕ) ^ r.val → r.val % 20 = 10 := by decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS _ _ _ _ hsimple _ _ _ _ _ h5 h41 _ hsource hcard _ hexp h641
  have h5d : 1 + (5 : ℕ) ^ 32 ∣ 1 + 5 ^ n.factorization 5 :=
    one_add_pow_dvd_of_odd_mul hexp
  have h75068993 : 75068993 ∈ S :=
    forced_member hn hS hsimple (repeated_prime_factor hn hS h5)
      (by norm_num) (by decide) (by decide)
      ((by decide : 75068993 ∣ 1 + (5 : ℕ) ^ 32).trans h5d)
  have hsubset : ({5, 41, 641, 75068993} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hfull : ({5, 41, 641, 75068993} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsubset (hcard.trans (by decide))
  obtain ⟨q, hq, hq5, hq41, hd, _⟩ := hsource
  rw [← hfull] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  exfalso
  rcases hq with h | h | h | h
  · exact hq5 h
  · exact hq41 h
  · subst q
    have hr : n.factorization 641 % 40 = 20 :=
      residue_641 ⟨_, Nat.mod_lt _ (by decide)⟩
        (dvd_at_residue (by decide : (641 : ZMod 41) ^ 40 = 1) hd)
    have hbase : 1 + (641 : ℕ) ^ 20 ∣ 1 + 641 ^ n.factorization 641 :=
      one_add_pow_dvd_of_odd_mul hr
    have hm : 81569 ∈ S :=
      forced_member hn hS hsimple (repeated_prime_factor hn hS h641)
        (by norm_num) (by decide) (by decide)
        ((by decide : 81569 ∣ 1 + (641 : ℕ) ^ 20).trans hbase)
    rw [← hfull] at hm
    exact (by decide : 81569 ∉ ({5, 41, 641, 75068993} : Finset ℕ)) hm
  · subst q
    have hr : (n.factorization 75068993 % 40) % 20 = 10 :=
      residue_75068993 ⟨_, Nat.mod_lt _ (by decide)⟩
        (dvd_at_residue (by decide : (75068993 : ZMod 41) ^ 40 = 1) hd)
    have hexp20 : n.factorization 75068993 % 20 = 10 := by omega
    have hbase : 1 + (75068993 : ℕ) ^ 10 ∣ 1 + 75068993 ^ n.factorization 75068993 :=
      one_add_pow_dvd_of_odd_mul hexp20
    have hm : 486641 ∈ S :=
      forced_member hn hS hsimple (repeated_prime_factor hn hS h75068993)
        (by norm_num) (by decide) (by decide)
        ((by decide : 486641 ∣ 1 + (75068993 : ℕ) ^ 10).trans hbase)
    rw [← hfull] at hm
    exact (by decide : 486641 ∉ ({5, 41, 641, 75068993} : Finset ℕ)) hm
