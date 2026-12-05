import OMAStatements.S_oeis_a372864

namespace A372864Aux
open OMA.S_oeis_a372864

theorem rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_dvd (k : ℕ) : rad k ∣ k := Nat.prod_primeFactors_dvd k

theorem rad_dvd_of_pf {k m : ℕ} (h : m.primeFactors = k.primeFactors) : rad k ∣ m := by
  unfold rad; rw [← h]; exact Nat.prod_primeFactors_dvd m

theorem minFac_mem {k : ℕ} (hk : 1 < k) : k.minFac ∈ k.primeFactors :=
  Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩

theorem rad_gt_one {k : ℕ} (hk : 1 < k) : 1 < rad k := by
  have h1 : k.minFac ∣ rad k := Finset.dvd_prod_of_mem _ (minFac_mem hk)
  have h2 := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have h3 := Nat.le_of_dvd (rad_pos k) h1
  omega

theorem f_le_div (k : ℕ) : f k ≤ k / rad k := by
  unfold f
  calc ((Finset.Icc 1 k).filter (fun m => m.primeFactors = k.primeFactors)).card
      ≤ ((Finset.Ioc 0 k).filter (fun m => rad k ∣ m)).card := by
        apply Finset.card_le_card
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, hm.1.2⟩, rad_dvd_of_pf hm.2⟩
    _ = k / rad k := Nat.Ioc_filter_dvd_card_eq_div k (rad k)

theorem pow_form {k n : ℕ} (hk : 1 < k) (hn : n ≠ 0)
    (hc : ∀ q ∈ k.primeFactors, q ≤ k / rad k → q = k.minFac)
    (hle : n ≤ k / rad k) (hpf : ∀ q, q.Prime → q ∣ n → q ∈ k.primeFactors) :
    n = k.minFac ^ n.primeFactorsList.length := by
  apply Nat.eq_prime_pow_of_unique_prime_dvd hn
  intro d hd hdn
  exact hc d (hpf d hd hdn) (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hle)

theorem f_le_tau {k : ℕ} (hk : 1 < k)
    (hc : ∀ q ∈ k.primeFactors, q ≤ k / rad k → q = k.minFac) :
    f k ≤ (k / rad k).divisors.card := by
  set K := k / rad k with hK
  have hkK : k = rad k * K := (Nat.mul_div_cancel' (rad_dvd k)).symm
  have hK0 : K ≠ 0 := by
    intro h; rw [h, mul_zero] at hkK; omega
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  have hKform := pow_form hk hK0 hc le_rfl (fun q hq hqK =>
    Nat.mem_primeFactors.2 ⟨hq, dvd_trans hqK (Dvd.intro_left _ hkK.symm), by omega⟩)
  unfold f
  apply Finset.card_le_card_of_injOn (fun m => m / rad k)
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hm
    have hrm := rad_dvd_of_pf hm.2
    have hj0 : m / rad k ≠ 0 := by
      intro h
      have := Nat.div_mul_cancel hrm
      rw [h, zero_mul] at this; omega
    have hjle : m / rad k ≤ K := Nat.div_le_div_right hm.1.2
    have hjform := pow_form hk hj0 hc hjle (fun q hq hqj => by
      rw [← hm.2]
      exact Nat.mem_primeFactors.2 ⟨hq, dvd_trans hqj (Nat.div_dvd_of_dvd hrm), by omega⟩)
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hK0⟩
    show m / rad k ∣ K
    rw [hjform, hKform]
    apply pow_dvd_pow
    have h2 : k.minFac ^ (m / rad k).primeFactorsList.length ≤
        k.minFac ^ K.primeFactorsList.length := by
      rw [← hjform, ← hKform]; exact hjle
    exact (Nat.pow_le_pow_iff_right hp.two_le).1 h2
  · intro m1 hm1 m2 hm2 h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hm1 hm2
    exact (Nat.div_left_inj (rad_dvd_of_pf hm1.2) (rad_dvd_of_pf hm2.2)).1 h

theorem tau_lt {k : ℕ} (hk : 1 < k) : (k / rad k).divisors.card < k.divisors.card := by
  apply Finset.card_lt_card
  have hdvd : k / rad k ∣ k := Nat.div_dvd_of_dvd (rad_dvd k)
  have hlt : k / rad k < k := Nat.div_lt_self (by omega) (rad_gt_one hk)
  refine Finset.ssubset_iff_subset_ne.2 ⟨Nat.divisors_subset_of_dvd (by omega) hdvd, ?_⟩
  intro h
  have : k ∈ (k / rad k).divisors := by rw [h]; exact Nat.mem_divisors_self k (by omega)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.1 this).2) (Nat.mem_divisors.1 this).1
  omega

theorem g_ne {k : ℕ} (hk : 1 < k)
    (hc : ∀ q ∈ k.primeFactors, q ≤ k / rad k → q = k.minFac) : g k ≠ 0 := by
  have h1 := f_le_tau hk hc
  have h2 := tau_lt hk
  unfold g; omega

theorem count_succ_ge {m p : ℕ} (hmp : m < p) (hp : p.Prime) :
    Nat.count Nat.Prime (m + 1) + 1 ≤ Nat.count Nat.Prime (p + 1) := by
  have hs := Nat.count_succ Nat.Prime p
  rw [if_pos hp] at hs
  rw [hs]
  have := Nat.count_monotone Nat.Prime (show m + 1 ≤ p by omega)
  omega

theorem pi_bound : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) < 3 * 2 ^ (Nat.count Nat.Prime (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h8 : n < 8
    · interval_cases n <;> decide
    · set m := n / 2 with hm
      have hm4 : 4 ≤ m := by omega
      obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have ihm := ih m (by omega) hm4
      have h1 := count_succ_ge hmp hp
      have h2 := Nat.count_monotone Nat.Prime (show p + 1 ≤ n + 1 by omega)
      have h3 : 2 ^ (Nat.count Nat.Prime (m + 1) + 1) ≤ 2 ^ (Nat.count Nat.Prime (n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h3
      omega

theorem spnd_mem (k : ℕ) (hk : 0 < k) : (spnd k).Prime ∧ ¬ spnd k ∣ k := by
  have hne : ({p : ℕ | p.Prime ∧ ¬ p ∣ k} : Set ℕ).Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
    exact ⟨p, hp2, fun h => by have := Nat.le_of_dvd hk h; omega⟩
  exact Nat.sInf_mem hne

theorem lt_spnd_dvd {k q : ℕ} (hq : q.Prime) (hlt : q < spnd k) : q ∣ k := by
  by_contra h
  have := Nat.sInf_le (show q ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ k} from ⟨hq, h⟩)
  unfold spnd at hlt; omega

theorem omega_ge_two {k : ℕ} (hk : 1 < k) (hpp : ¬ IsPrimePow k) : 2 ≤ k.primeFactors.card := by
  by_contra h
  have hmem := minFac_mem hk
  have hc1 : k.primeFactors.card = 1 := by
    have := Finset.card_pos.2 ⟨_, hmem⟩; omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hc1
  have hpm : k.minFac = p := by rw [hp] at hmem; simpa using hmem
  have hform : k = k.minFac ^ k.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd hdk
    have : d ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hd, hdk, by omega⟩
    rw [hp] at this; rw [hpm]; simpa using this
  apply hpp
  refine ⟨k.minFac, k.primeFactorsList.length, (Nat.minFac_prime (by omega)).prime, ?_, hform.symm⟩
  by_contra h0
  push Not at h0
  have : k.primeFactorsList.length = 0 := by omega
  rw [this, pow_zero] at hform; omega

theorem tau_ge {k : ℕ} (hk : 1 < k) (hsq : ¬ Squarefree k) :
    3 * 2 ^ k.primeFactors.card ≤ 2 * k.divisors.card := by
  rw [Nat.card_divisors (by omega)]
  rw [Nat.squarefree_iff_factorization_le_one (by omega)] at hsq
  push Not at hsq
  obtain ⟨p, hp⟩ := hsq
  have hpmem : p ∈ k.primeFactors := by
    rw [← Nat.support_factorization]; rw [Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase _ _ hpmem]
  have hge : 2 ^ (k.primeFactors.erase p).card ≤
      ∏ x ∈ k.primeFactors.erase p, (k.factorization x + 1) := by
    apply Finset.pow_card_le_prod
    intro x hx
    have hx' := Finset.mem_of_mem_erase hx
    have := (Nat.prime_of_mem_primeFactors hx').factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hx')
    omega
  rw [Finset.card_erase_of_mem hpmem] at hge
  have hc : 1 ≤ k.primeFactors.card := Finset.card_pos.2 ⟨p, hpmem⟩
  have : 2 ^ k.primeFactors.card = 2 * 2 ^ (k.primeFactors.card - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  have := Nat.mul_le_mul (show 3 ≤ k.factorization p + 1 by omega) hge
  nlinarith

theorem part1 (k : ℕ) (hk : 1 < k) (hg : g k = 0) : InA361098 k := by
  have hkK : k = rad k * (k / rad k) := (Nat.mul_div_cancel' (rad_dvd k)).symm
  have hpp : ¬ IsPrimePow k := by
    rintro ⟨p, e, hp, he, rfl⟩
    have hp' := Nat.prime_iff.2 hp
    apply g_ne hk _ hg
    intro q hq _
    have hpf := Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp'
    have h1 := minFac_mem hk
    rw [hpf] at hq h1
    simp at hq h1; rw [hq, h1]
  have hsq : ¬ Squarefree k := by
    intro hs
    have hr : rad k = k := Nat.prod_primeFactors_of_squarefree hs
    apply g_ne hk _ hg
    intro q hq hqK
    rw [hr, Nat.div_self (by omega)] at hqK
    have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  refine ⟨hpp, hsq, ?_, ?_⟩
  · by_contra hcon
    have hKs : k / rad k ≤ spnd k := by
      by_contra h'
      apply hcon
      exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (by omega) (rad_pos k)) hkK.symm
    obtain ⟨hsp, _⟩ := spnd_mem k (by omega)
    have hsub : (Finset.range (spnd k)).filter Nat.Prime ⊆ k.primeFactors := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      exact Nat.mem_primeFactors.2 ⟨hq.2, lt_spnd_dvd hq.2 hq.1, by omega⟩
    have hcnt : Nat.count Nat.Prime (spnd k) ≤ k.primeFactors.card := by
      rw [Nat.count_eq_card_filter_range]; exact Finset.card_le_card hsub
    have hw2 := omega_ge_two hk hpp
    have ht := tau_ge hk hsq
    have hf := f_le_div k
    have hst : 2 * spnd k < 3 * 2 ^ k.primeFactors.card := by
      by_cases h5 : 5 ≤ spnd k
      · have := pi_bound (spnd k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hcnt
        omega
      · have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw2
        have : spnd k ≠ 4 := by rintro h; rw [h] at hsp; norm_num at hsp
        omega
    unfold g at hg
    omega
  · by_contra hcon
    push Not at hcon
    apply g_ne hk _ hg
    intro q hq hqK
    by_contra hne
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hle : k.minFac ≤ q := Nat.minFac_le_of_dvd hq'.two_le (Nat.dvd_of_mem_primeFactors hq)
    have := Nat.sInf_le (show q ∈ {q : ℕ | q.Prime ∧ q ∣ k ∧ k.minFac < q} from
      ⟨hq', Nat.dvd_of_mem_primeFactors hq, by omega⟩)
    unfold secondPF at hcon
    omega

theorem pf36 : (36 : ℕ).primeFactors = {2, 3} := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  rfl

theorem part2 : InA361098 36 ∧ g 36 ≠ 0 := by
  have hr : rad 36 = 6 := by unfold rad; rw [pf36]; rfl
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_⟩
  · have := Nat.sInf_le (show 5 ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ 36} from ⟨by norm_num, by norm_num⟩)
    unfold spnd; rw [hr]; omega
  · have h2 : (36 : ℕ).minFac = 2 := by norm_num
    have := Nat.sInf_le (show 3 ∈ {q : ℕ | q.Prime ∧ q ∣ 36 ∧ (36:ℕ).minFac < q} from
      ⟨by norm_num, by norm_num, by rw [h2]; norm_num⟩)
    unfold secondPF; rw [hr]; omega
  · have hf := f_le_div 36
    rw [hr] at hf
    have ht : (36 : ℕ).divisors.card = 9 := by decide
    unfold g; rw [ht]; omega

end A372864Aux

open OMA.S_oeis_a372864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372864.main :=
  ⟨A372864Aux.part1, ⟨36, A372864Aux.part2⟩⟩

-- The statement statements/oeis-a372864.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
