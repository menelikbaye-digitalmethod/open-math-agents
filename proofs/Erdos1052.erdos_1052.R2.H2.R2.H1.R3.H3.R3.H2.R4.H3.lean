import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4.H3 := by
  intro c a p r S hc ha
  dsimp only
  intro hS hbal hpS hrS hpr
  have hp := (hS p hpS).1
  have hr := (hS r hrS).1
  have hpd : p ∣ 2 ^ a + 1 := dvd_trans (dvd_mul_right p r) hpr
  have hrd : r ∣ 2 ^ a + 1 := dvd_trans (dvd_mul_left r p) hpr
  have hp2 : p ≠ 2 := fun h => (hS 2 (h ▸ hpS)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hp_nc : ¬ p ∣ c := fun hc' => (hS p hpS).2 (dvd_mul_of_dvd_right hc' (2 ^ a))
  have hp_rhs : ((2 * (2 ^ a * c)) * ∏ s ∈ S, s).factorization p = 1 := by
    have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
    have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
    have hprodS0 : ∏ s ∈ S, s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s hs => (hS s hs).1.ne_zero)
    have h2b0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero h2pow0 hc0)
    rw [Nat.factorization_mul h2b0 hprodS0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero h2pow0 hc0), Finsupp.add_apply,
      Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2),
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2),
      Nat.factorization_eq_zero_of_not_dvd hp_nc, zero_add, zero_add, zero_add,
      Nat.factorization_prod (fun s hs => (hS s hs).1.ne_zero), Finsupp.finsetSum_apply]
    have hsum_eq : ∑ s ∈ S, s.factorization p = ∑ s ∈ S, (if s = p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [(hS s hs).1.factorization, Finsupp.single_apply]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [hpS]
  have hp_lhs : (1 + 2 ^ a).factorization p +
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization p +
      (∏ s ∈ S, (1 + s)).factorization p = 1 := by
    have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
    have h2nc : ¬ 2 ∣ c := by rcases hc with ⟨k, rfl⟩; omega
    have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
    have hpf_b : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
      rw [Nat.primeFactors_mul h2pow0 hc0, Nat.primeFactors_pow 2 (by omega),
        Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
    have h2notc : 2 ∉ c.primeFactors := fun hm => h2nc (Nat.dvd_of_mem_primeFactors hm)
    have hfac2_b : (2 ^ a * c).factorization 2 = a := by
      rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
    have hfacq_b : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
      intro q hq
      have hq2 : q ≠ 2 := fun h => h2notc (h ▸ hq)
      rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add]
    have hu_eq : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) =
        (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
      rw [hpf_b, Finset.prod_insert h2notc, hfac2_b]
      congr 1
      exact Finset.prod_congr rfl (fun q hq => by rw [hfacq_b q hq])
    have hprodc0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
    have hprod1S0 : ∏ s ∈ S, (1 + s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun s _ => by positivity)
    have hu0 : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) ≠ 0 := by
      rw [hu_eq]; exact mul_ne_zero (by positivity) hprodc0
    have hv := congrArg (fun m : ℕ => m.factorization p) hbal
    rw [hp_rhs, Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hu_eq,
      Nat.factorization_mul (by positivity) hprodc0, Finsupp.add_apply] at hv
    exact hv
  have hp_v1 : 1 ≤ (1 + 2 ^ a).factorization p :=
    hp.factorization_pos_of_dvd (by positivity) (by rwa [Nat.add_comm])
  have hp_nsq : ¬ p ^ 2 ∣ 2 ^ a + 1 := by
    intro hsq
    have h2le : 2 ≤ (1 + 2 ^ a).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by positivity)).mp (by rwa [Nat.add_comm])
    omega
  have hp_ncore : ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    intro hd
    have hprodc0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
    have hpos := hp.factorization_pos_of_dvd hprodc0 hd
    omega
  have hp_nS : ∀ q ∈ S, ¬ p ∣ 1 + q := by
    intro q hq hd
    have hprod1S0 : ∏ s ∈ S, (1 + s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun s _ => by positivity)
    have hdprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hd (Finset.dvd_prod_of_mem (fun s => 1 + s) hq)
    have hpos := hp.factorization_pos_of_dvd hprod1S0 hdprod
    omega
  have hr2 : r ≠ 2 := fun h => (hS 2 (h ▸ hrS)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hr_nc : ¬ r ∣ c := fun hc' => (hS r hrS).2 (dvd_mul_of_dvd_right hc' (2 ^ a))
  have hr_rhs : ((2 * (2 ^ a * c)) * ∏ s ∈ S, s).factorization r = 1 := by
    have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
    have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
    have hprodS0 : ∏ s ∈ S, s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s hs => (hS s hs).1.ne_zero)
    have h2b0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero h2pow0 hc0)
    rw [Nat.factorization_mul h2b0 hprodS0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero h2pow0 hc0), Finsupp.add_apply,
      Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2),
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2),
      Nat.factorization_eq_zero_of_not_dvd hr_nc, zero_add, zero_add, zero_add,
      Nat.factorization_prod (fun s hs => (hS s hs).1.ne_zero), Finsupp.finsetSum_apply]
    have hsum_eq : ∑ s ∈ S, s.factorization r = ∑ s ∈ S, (if s = r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [(hS s hs).1.factorization, Finsupp.single_apply]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [hrS]
  have hr_lhs : (1 + 2 ^ a).factorization r +
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization r +
      (∏ s ∈ S, (1 + s)).factorization r = 1 := by
    have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
    have h2nc : ¬ 2 ∣ c := by rcases hc with ⟨k, rfl⟩; omega
    have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
    have hpf_b : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
      rw [Nat.primeFactors_mul h2pow0 hc0, Nat.primeFactors_pow 2 (by omega),
        Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
    have h2notc : 2 ∉ c.primeFactors := fun hm => h2nc (Nat.dvd_of_mem_primeFactors hm)
    have hfac2_b : (2 ^ a * c).factorization 2 = a := by
      rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
    have hfacq_b : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
      intro q hq
      have hq2 : q ≠ 2 := fun h => h2notc (h ▸ hq)
      rw [Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add]
    have hu_eq : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) =
        (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
      rw [hpf_b, Finset.prod_insert h2notc, hfac2_b]
      congr 1
      exact Finset.prod_congr rfl (fun q hq => by rw [hfacq_b q hq])
    have hprodc0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
    have hprod1S0 : ∏ s ∈ S, (1 + s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun s _ => by positivity)
    have hu0 : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) ≠ 0 := by
      rw [hu_eq]; exact mul_ne_zero (by positivity) hprodc0
    have hv := congrArg (fun m : ℕ => m.factorization r) hbal
    rw [hr_rhs, Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hu_eq,
      Nat.factorization_mul (by positivity) hprodc0, Finsupp.add_apply] at hv
    exact hv
  have hr_v1 : 1 ≤ (1 + 2 ^ a).factorization r :=
    hr.factorization_pos_of_dvd (by positivity) (by rwa [Nat.add_comm])
  have hr_nsq : ¬ r ^ 2 ∣ 2 ^ a + 1 := by
    intro hsq
    have h2le : 2 ≤ (1 + 2 ^ a).factorization r :=
      (hr.pow_dvd_iff_le_factorization (by positivity)).mp (by rwa [Nat.add_comm])
    omega
  have hr_ncore : ¬ r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    intro hd
    have hprodc0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
    have hpos := hr.factorization_pos_of_dvd hprodc0 hd
    omega
  have hr_nS : ∀ q ∈ S, ¬ r ∣ 1 + q := by
    intro q hq hd
    have hprod1S0 : ∏ s ∈ S, (1 + s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun s _ => by positivity)
    have hdprod : r ∣ ∏ s ∈ S, (1 + s) := dvd_trans hd (Finset.dvd_prod_of_mem (fun s => 1 + s) hq)
    have hpos := hr.factorization_pos_of_dvd hprod1S0 hdprod
    omega
  have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
  have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hprodS0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hprod1S0 : ∏ p ∈ S, (1 + p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hval := congrArg (fun m : ℕ => m.factorization 3) hbal
  have h2b0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero h2pow0 hc0)
  have hprod1_v3 : (∏ p ∈ S, (1 + p)).factorization 3 = ∑ p ∈ S, (1 + p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hprod1_v3,
    Nat.factorization_mul h2b0 hprodS0, Finsupp.add_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero h2pow0 hc0), Finsupp.add_apply,
    Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (by decide : (2 : ℕ) ≠ 3),
    zero_add, zero_add,
    Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply] at hval
  have hfilt_le : (S.filter (fun p => p % 3 = 2)).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    calc (S.filter (fun p => p % 3 = 2)).card
        = ∑ _p ∈ S.filter (fun p => p % 3 = 2), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => p % 3 = 2), (1 + p).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hmod := (Finset.mem_filter.mp hp).2
          exact Nat.prime_three.factorization_pos_of_dvd (by positivity) ⟨(1 + p) / 3, by omega⟩
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hS3_le : ∑ p ∈ S, p.factorization 3 ≤ 1 := by
    have hsum_eq : ∑ p ∈ S, p.factorization 3 = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [hsum_eq, Finset.sum_ite_eq']
    split_ifs <;> omega
  have hmod3_bound : (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 := by omega
  exact ⟨hp_nsq, hr_nsq, hp_ncore, hr_ncore, hmod3_bound⟩
