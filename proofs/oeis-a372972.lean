import OMAStatements.S_oeis_a372972
import Mathlib

/-!
OEIS A372972, both parts of the conjecture.

Write `P` for the prime factors of `k`, `rad k` for their product and `K = k / rad k`. Every `m ≤ k`
with prime factors exactly `P` is `rad k * d` with `1 ≤ d ≤ K` and the prime factors of `d` in `P`,
so `m ↦ m / rad k` injects the set counted by A008479 into any set containing those `d`.

* If every such `d` divides `K`, then A008479(k) ≤ tau(K) ≤ tau(k). This covers squarefree `k`
  (`K = 1`), prime powers `p^e` (`d = p^i ≤ p^(e-1)`), and `K < A119288(k)` (then the only prime
  below the second smallest prime factor is `minFac k`, so `d` and `K` are powers of it).
* If `K ≤ q`, with `q` the least prime not dividing `k`, every such `d` lies in `[1, q-1]`, and every
  prime below `q` divides `k`, so tau(k) ≥ 2^|P| ≥ 2^(pi(q-1)) ≥ q - 1 (the last by Bertrand's
  postulate and induction).

So a negative A372720(k) forces all four conditions of A361098. For the second part, `48` is in
A361098 (rad = 6, q = 5, K = 8, second prime 3) but tau(48) = 10 ≥ 8 ≥ A008479(48).
-/

namespace V34A372972

open OMA.S_oeis_a372972

lemma rad_dvd (k : ℕ) : rad k ∣ k := Nat.prod_primeFactors_dvd k

lemma rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd_of_same {k m : ℕ} (h : m.primeFactors = k.primeFactors) : rad k ∣ m := by
  unfold rad
  rw [← h]
  exact Nat.prod_primeFactors_dvd m

lemma count_le (k : ℕ) (T : Finset ℕ)
    (hT : ∀ d, 1 ≤ d → d ≤ k / rad k → d.primeFactors ⊆ k.primeFactors → d ∈ T) :
    A008479 k ≤ T.card := by
  unfold A008479
  apply Finset.card_le_card_of_injOn (fun m => m / rad k)
  · intro m hm
    have hm' := Finset.mem_coe.1 hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm'
    have hd := rad_dvd_of_same h3
    have hmul : m / rad k * rad k = m := Nat.div_mul_cancel hd
    apply Finset.mem_coe.2
    apply hT
    · rcases Nat.eq_zero_or_pos (m / rad k) with h0 | h0
      · rw [h0, zero_mul] at hmul
        omega
      · exact h0
    · exact Nat.div_le_div_right h2
    · rw [← h3]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)
  · intro m1 hm1 m2 hm2 heq
    have hm1' := Finset.mem_coe.1 hm1
    have hm2' := Finset.mem_coe.1 hm2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm1' hm2'
    simp only at heq
    exact (Nat.div_left_inj (rad_dvd_of_same hm1'.2) (rad_dvd_of_same hm2'.2)).1 heq

lemma count_le_tau (k : ℕ) (hk : 0 < k)
    (hU : ∀ d, 1 ≤ d → d ≤ k / rad k → d.primeFactors ⊆ k.primeFactors → d ∣ k / rad k) :
    A008479 k ≤ k.divisors.card := by
  have hK : 0 < k / rad k := Nat.div_pos (Nat.le_of_dvd hk (rad_dvd k)) (rad_pos k)
  have h1 := count_le k (k / rad k).divisors (fun d h1 h2 h3 =>
    Nat.mem_divisors.2 ⟨hU d h1 h2 h3, by omega⟩)
  have h2 := Finset.card_le_card
    (Nat.divisors_subset_of_dvd (by omega : k ≠ 0) (Nat.div_dvd_of_dvd (rad_dvd k)))
  omega

/-- number of primes `≤ n` -/
def pc (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter Nat.Prime).card

lemma pc_step {m n p : ℕ} (hp : p.Prime) (hmp : m < p) (hpn : p ≤ n) : pc m + 1 ≤ pc n := by
  unfold pc
  have hsub : insert p ((Finset.range (m + 1)).filter Nat.Prime) ⊆
      (Finset.range (n + 1)).filter Nat.Prime := by
    intro x hx
    rw [Finset.mem_insert] at hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨by omega, hp⟩
    · exact ⟨by omega, h2⟩
  have hnot : p ∉ (Finset.range (m + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at this
  exact this

lemma pc_bound : ∀ n, n ≤ 2 ^ pc n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · have : 0 < 2 ^ pc n := by positivity
      omega
    · obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) / 2 := ⟨_, rfl⟩
      have hm0 : m ≠ 0 := by omega
      obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
      have hpn : p ≤ n := by
        by_contra hc
        have h2 : 2 ∣ p := ⟨m, by omega⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
        omega
      have hstep := pc_step hp hmp hpn
      have hih := ih m (by omega)
      have : 2 ^ (pc m + 1) ≤ 2 ^ pc n := Nat.pow_le_pow_right (by norm_num) hstep
      rw [pow_succ] at this
      omega

lemma tau_ge (k : ℕ) (hk : k ≠ 0) : 2 ^ k.primeFactors.card ≤ k.divisors.card := by
  rw [Nat.card_divisors hk]
  calc 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i _
        norm_num
      · intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk
          (Nat.dvd_of_mem_primeFactors hp)
        omega

lemma pow_of_small (k p2 x : ℕ) (hx : x ≠ 0) (hxp : x < p2)
    (hfac : ∀ r, r.Prime → r ∣ x → r ∣ k)
    (hp2 : ∀ r, r.Prime → r ∣ k → k.minFac < r → p2 ≤ r) :
    ∃ i, x = k.minFac ^ i := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hx (fun {r} hr hrx => ?_)⟩
  have hrk := hfac r hr hrx
  have h1 : k.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrk
  have h2 : r ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hrx
  by_contra hne
  have := hp2 r hr hrk (by omega)
  omega

theorem part1 (k : ℕ) (hk : inA372972 k) : inA361098 k := by
  obtain ⟨hk0, hg⟩ := hk
  have hlt : k.divisors.card < A008479 k := by
    unfold g at hg
    omega
  have hnsq : ¬ Squarefree k := by
    intro hsq
    have hr : rad k = k := Nat.prod_primeFactors_of_squarefree hsq
    have := count_le_tau k hk0 (fun d h1 h2 _ => by
      rw [hr, Nat.div_self hk0] at h2 ⊢
      have : d = 1 := by omega
      rw [this])
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnsq squarefree_one
  have hnpp : ¬ IsPrimePow k := by
    intro hpp
    obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff _).1 hpp
    have hPF : k.primeFactors = {p} := by
      rw [← hpn]
      exact Nat.primeFactors_prime_pow (by omega) hp
    have hr : rad k = p := by
      unfold rad
      rw [hPF, Finset.prod_singleton]
    have hK : k / rad k = p ^ (n - 1) := by
      rw [hr, ← hpn]
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    have := count_le_tau k hk0 (fun d h1 h2 h3 => by
      rw [hK] at h2 ⊢
      rw [hPF] at h3
      obtain ⟨i, hi⟩ : ∃ i, d = p ^ i := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        (fun {r} hr hrd => by
          have : r ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrd, by omega⟩
          simpa using h3 this)⟩
      subst hi
      exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ hp.one_lt).1 h2))
    omega
  refine ⟨hnpp, hnsq, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨q, hqdef⟩ : ∃ q, q = A053669 k := ⟨_, rfl⟩
    rw [← hqdef] at hc
    have hne : ∃ p, p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ k} := by
      obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
      exact ⟨p, hp2, fun h => by have := Nat.le_of_dvd hk0 h; omega⟩
    have hq : q.Prime ∧ ¬ q ∣ k := by
      rw [hqdef]
      exact Nat.sInf_mem hne
    have hsmall : ∀ p, p.Prime → p < q → p ∣ k := by
      intro p hp hpq
      by_contra hpk
      have : q ≤ p := by
        rw [hqdef]
        exact Nat.sInf_le ⟨hp, hpk⟩
      omega
    have hq2 : 2 ≤ q := hq.1.two_le
    have hK : k / rad k ≤ q := Nat.div_le_of_le_mul hc
    have hA : A008479 k ≤ (Finset.Icc 1 (q - 1)).card := count_le k _ (fun d h1 h2 h3 => by
      have hdq : d ≠ q := by
        intro hdq
        rw [hdq] at h3
        have : q ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hq.1, dvd_refl q, by omega⟩
        exact hq.2 (Nat.dvd_of_mem_primeFactors (h3 this))
      rw [Finset.mem_Icc]
      omega)
    have hsub : (Finset.range (q - 1 + 1)).filter Nat.Prime ⊆ k.primeFactors := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact Nat.mem_primeFactors.2 ⟨hp.2, hsmall p hp.2 (by omega), by omega⟩
    have h1 := Finset.card_le_card hsub
    have h2 := pc_bound (q - 1)
    unfold pc at h2
    have h3 := tau_ge k (by omega)
    have h4 : 2 ^ ((Finset.range (q - 1 + 1)).filter Nat.Prime).card ≤ 2 ^ k.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) h1
    rw [Nat.card_Icc] at hA
    omega
  · by_contra hc
    push_neg at hc
    have hKpos : 0 < k / rad k := Nat.div_pos (Nat.le_of_dvd hk0 (rad_dvd k)) (rad_pos k)
    unfold A119288 A003557 at hc
    split_ifs at hc with hcond
    · omega
    · obtain ⟨p2, hp2def⟩ : ∃ p2, p2 = sInf {p : ℕ | p.Prime ∧ p ∣ k ∧ k.minFac < p} := ⟨_, rfl⟩
      rw [← hp2def] at hc
      have hp2le : ∀ r, r.Prime → r ∣ k → k.minFac < r → p2 ≤ r := by
        intro r hr hrk hlt'
        rw [hp2def]
        exact Nat.sInf_le ⟨hr, hrk, hlt'⟩
      obtain ⟨c, hc'⟩ := pow_of_small k p2 (k / rad k) (by omega) hc
        (fun r _ hr => dvd_trans hr (Nat.div_dvd_of_dvd (rad_dvd k))) hp2le
      have hmin := Nat.minFac_prime hk1
      have := count_le_tau k hk0 (fun d h1 h2 h3 => by
        obtain ⟨i, hi⟩ := pow_of_small k p2 d (by omega) (by omega)
          (fun r hr hrd => Nat.dvd_of_mem_primeFactors
            (h3 (Nat.mem_primeFactors.2 ⟨hr, hrd, by omega⟩))) hp2le
        rw [hc'] at h2 ⊢
        subst hi
        exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ hmin.one_lt).1 h2))
      omega

lemma pf48 : Nat.primeFactors 48 = {2, 3} := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors]
  decide

lemma rad48 : rad 48 = 6 := by
  unfold rad
  rw [pf48, Finset.prod_pair (by norm_num)]
  norm_num

theorem part2 : inA361098 48 ∧ ¬ inA372972 48 := by
  have hK : 48 / rad 48 = 8 := by rw [rad48]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff _).1 h
    have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ n by rw [hpn]; norm_num)
    have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p ^ n by rw [hpn]; norm_num)
    have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    omega
  · intro h
    have := Nat.isUnit_iff.1 (h 2 ⟨12, by norm_num⟩)
    omega
  · have : A053669 48 ≤ 5 := Nat.sInf_le ⟨Nat.prime_five, by norm_num⟩
    rw [rad48]
    omega
  · unfold A003557
    rw [hK]
    unfold A119288
    split_ifs
    · norm_num
    · have hmin : Nat.minFac 48 = 2 := (Nat.minFac_eq_two_iff 48).2 (by norm_num)
      have : sInf {p : ℕ | p.Prime ∧ p ∣ 48 ∧ Nat.minFac 48 < p} ≤ 3 :=
        Nat.sInf_le ⟨Nat.prime_three, by norm_num, by rw [hmin]; norm_num⟩
      omega
  · rintro ⟨_, hg⟩
    have hA : A008479 48 ≤ (Finset.Icc 1 (48 / rad 48)).card :=
      count_le 48 _ (fun d h1 h2 _ => Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [hK, Nat.card_Icc] at hA
    have hd : (Nat.divisors 48).card = 10 := by decide
    unfold g at hg
    rw [hd] at hg
    omega

end V34A372972

open V34A372972 OMA.S_oeis_a372972 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372972.main := by
  exact ⟨part1, ⟨48, part2⟩⟩
