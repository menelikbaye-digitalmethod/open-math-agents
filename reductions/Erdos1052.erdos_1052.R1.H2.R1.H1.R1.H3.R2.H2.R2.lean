import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

/-!
Split the exponent bound on the least repeated odd prime p according to whether
its valuation sources lie in the non-simple structure (2^a and other repeated
odd prime powers S.erase p) or in simple odd primes q == -1 (mod 2p).
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2

theorem self_factorization_zero {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ^ 2 ∣ n) :
    (1 + p ^ n.factorization p).factorization p = 0 := by
  have h2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  have hp_pow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left hp_pow).mpr hd)

theorem simple_odd_factorization_eq_one {n q : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hq : q ∈ (n.primeFactors.erase 2) \ S) : n.factorization q = 1 := by
  obtain ⟨hqE, hqnS⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqE
  have hqp := Nat.prime_of_mem_primeFactors hqn
  have hpos := hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqn)
  by_contra hne
  have hge2 : 2 ≤ n.factorization q := by omega
  have hdvd : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn).mpr hge2
  exact hqnS ((hS q).mpr ⟨hqp, hq2, hdvd⟩)

theorem least_prime_valuation_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) {S : Finset ℕ} (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hpS : p ∈ S) :
    n.factorization p ≤
      (1 + 2 ^ n.factorization 2).factorization p +
      (∑ q ∈ S.erase p, (1 + q ^ n.factorization q).factorization p) +
      (∑ q ∈ ((n.primeFactors.erase 2) \ S).filter (fun q => 2 * p ∣ 1 + q),
        (1 + q).factorization p) := by
  classical
  have hpspec := (hS p).mp hpS
  have hp2 : p ≠ 2 := hpspec.2.1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpspec.2.2, hn0⟩
  have hbal := congrArg (fun t : ℕ => t.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
    (2 * n).factorization p at hbal
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply] at hbal
  have htwo : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  rw [htwo, zero_add] at hbal
  let f := fun q : ℕ => (1 + q ^ n.factorization q).factorization p
  let T := (n.primeFactors.erase 2) \ S
  have hself : f p = 0 := self_factorization_zero hn0 hp hpspec.2.2
  have hsub : n.primeFactors.erase p ⊆ insert 2 (S.erase p ∪ T) := by
    intro q hq
    obtain ⟨hqp, hqn⟩ := Finset.mem_erase.mp hq
    by_cases hq2 : q = 2
    · subst q; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      by_cases hqS : q ∈ S
      · exact Or.inl (Finset.mem_erase.mpr ⟨hqp, hqS⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hqn⟩, hqS⟩)
  have hdisj : Disjoint (S.erase p) T := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_sdiff.mp hq2).2 (Finset.mem_of_mem_erase hq1)
  have hnot2 : 2 ∉ S.erase p ∪ T := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact ((hS 2).mp (Finset.mem_of_mem_erase h1)).2.1 rfl
    · exact (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp h2).1) rfl
  have hsum_le : n.factorization p ≤
      f 2 + (∑ q ∈ S.erase p, f q) + ∑ q ∈ T, f q := by
    calc n.factorization p = ∑ q ∈ n.primeFactors, f q := hbal.symm
      _ = f p + ∑ q ∈ n.primeFactors.erase p, f q := (Finset.add_sum_erase _ f hpmem).symm
      _ = ∑ q ∈ n.primeFactors.erase p, f q := by rw [hself, zero_add]
      _ ≤ ∑ q ∈ insert 2 (S.erase p ∪ T), f q := Finset.sum_le_sum_of_subset hsub
      _ = f 2 + (∑ q ∈ S.erase p, f q) + ∑ q ∈ T, f q := by
        rw [Finset.sum_insert hnot2, Finset.sum_union hdisj, ← add_assoc]
  have hTzero : ∑ q ∈ T.filter (fun q => ¬ 2 * p ∣ 1 + q), f q = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨hqT, hnd⟩ := Finset.mem_filter.mp hq
    have he1 := simple_odd_factorization_eq_one hn0 hS hqT
    have hqE := (Finset.mem_sdiff.mp hqT).1
    have hq2 := (Finset.mem_erase.mp hqE).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqE)
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have h2d : 2 ∣ 1 + q := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have hnp : ¬ p ∣ 1 + q := by
      intro hpq
      have hcop : Nat.Coprime 2 p :=
        (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
      exact hnd (hcop.mul_dvd_of_dvd_of_dvd h2d hpq)
    dsimp [f]
    rw [he1, pow_one]
    exact Nat.factorization_eq_zero_of_not_dvd hnp
  have hTfilt : ∑ q ∈ T, f q =
      ∑ q ∈ T.filter (fun q => 2 * p ∣ 1 + q), (1 + q).factorization p := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun q => 2 * p ∣ 1 + q) f, hTzero, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp [f]
    rw [simple_odd_factorization_eq_one hn0 hS (Finset.mem_filter.mp hq).1, pow_one]
  rw [hTfilt] at hsum_le
  exact hsum_le

/-- Non-simple contribution from 2^a and the remaining repeated odd primes S.erase p to v_p(2n). -/
def H1 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    (1 + 2 ^ n.factorization 2).factorization p +
      ∑ q ∈ S.erase p, (1 + q ^ n.factorization q).factorization p ≤ A

/-- Simple odd contribution from primes q == -1 (mod 2p) to v_p(2n). -/
def H2 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    ∑ q ∈ ((n.primeFactors.erase 2) \ S).filter (fun q => 2 * p ∣ 1 + q),
      (1 + q).factorization p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2 K p hp
  obtain ⟨A1, hA1⟩ := h1 K p hp
  obtain ⟨A2, hA2⟩ := h2 K p hp
  refine ⟨A1 + A2, ?_⟩
  intro n hn S hS hk hbad hK hpS hmin
  have hnon := hA1 n hn S hS hk hbad hK hpS hmin
  have hsim := hA2 n hn S hS hk hbad hK hpS hmin
  have hle := least_prime_valuation_le hn hp hS hpS
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2
