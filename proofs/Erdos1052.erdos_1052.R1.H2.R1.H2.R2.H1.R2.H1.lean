import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R2
-- Credit: @Oceanswave

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private lemma two_dvd_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hodd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  have heven_fac : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact (hpo.pow).add_one)
  by_cases hc : n.primeFactors.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [hempty, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hmem : p ∈ n.primeFactors := by rw [hp]; simp
      have hpp := Nat.prime_of_mem_primeFactors hmem
      have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem)
      have hpeq : n = p ^ n.factorization p := by
        have hfp := prod_primeFactors_pow_self hn0
        rw [hp, Finset.prod_singleton] at hfp
        exact hfp.symm
      rw [hp, Finset.prod_singleton] at hprod
      have hge : 2 ≤ p ^ n.factorization p := by
        calc 2 ≤ p := hpp.two_le
          _ ≤ p ^ n.factorization p := Nat.le_self_pow hpos.ne' p
      omega
  · have h2le : 2 ≤ n.primeFactors.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
    have hpair : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hd4 : (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
      rw [← hprod]
      have hsub := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
        (fun r => 1 + r ^ n.factorization r) hpair
      rwa [Finset.prod_pair hpq] at hsub
    have h4 : 2 * 2 ∣ 2 * n := (mul_dvd_mul (heven_fac p hp) (heven_fac q hq)).trans hd4
    exact hodd (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h4)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2.H1 := by
  intro n hn h4a
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_unitary_perfect hn
  have hpos2 : 0 < padicValNat 2 n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_padicValNat_of_dvd hn0 h2n
  have ha4 : 4 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := h4a
    have : 1 ≤ k := by omega
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hval_eq : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have h := congrArg (fun x : ℕ => x.factorization 2) hprod
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.factorization_prod (fun _ _ => by positivity),
      Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      ← Finset.add_sum_erase _ _ h2mem,
      Nat.factorization_def n Nat.prime_two] at h
    have h2odd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      intro hd
      have h1 := (Nat.dvd_add_iff_left h2pow).mpr hd
      exact absurd h1 (by decide)
    rw [Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add] at h
    omega
  refine ⟨ha4, hval_eq, ?_⟩
  intro p hp
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpmem
  have hpo : Odd p := hpp.odd_of_ne_two hp2
  have hev : 2 ∣ 1 + p ^ n.factorization p :=
    even_iff_two_dvd.mp (by rw [add_comm]; exact (hpo.pow).add_one)
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hev
