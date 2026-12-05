import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2

/-!
Mersenne vs. internal-shift decomposition for unitary perfect numbers with a single odd prime power core c = r^e != 9.
Splits Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1 unconditionally by charging all shifts divisible by the core prime r to e = c.factorization r, leaving only pure Mersenne primes 1 + p = 2^k (H1) and non-donor internal shifts whose smallest odd prime factor q lies in S with unique parent p (H2).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3

-- A single odd prime power core c satisfies c.primeFactors = {r} with r prime, r != 2, and r ∣ c.
private theorem single_prime_core {c : ℕ} (hc : Odd c) (hcard : c.primeFactors.card = 1) :
    ∃ r : ℕ, c.primeFactors = {r} ∧ r.Prime ∧ r ≠ 2 ∧ r ∣ c := by
  obtain ⟨r, hr_pf⟩ := Finset.card_eq_one.mp hcard
  have hr_mem : r ∈ c.primeFactors := hr_pf ▸ Finset.mem_singleton_self r
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd : r ∣ c := Nat.dvd_of_mem_primeFactors hr_mem
  have hr2 : r ≠ 2 := by
    intro h
    obtain ⟨k, hk⟩ := hc
    have h2 : 2 ∣ c := h ▸ hr_dvd
    omega
  exact ⟨r, hr_pf, hr_prime, hr2, hr_dvd⟩

-- At most c.factorization r simple odd primes p in S can have r dividing 1 + p.
private theorem core_donor_card_le {a c r : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hr_prime : r.Prime) (hr2 : r ≠ 2) (hr_dvd : r ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (S.filter (fun p => r ∣ 1 + p)).card ≤ c.factorization r := by
  classical
  let T := S.filter (fun p => r ∣ 1 + p)
  have hpow : r ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (fun _ => r) (fun p => 1 + p)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hdvd_S : ∏ p ∈ T, (1 + p) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) (Finset.filter_subset _ _)
  have hdvd_bal : r ^ T.card ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← heq]
    exact (hpow.trans hdvd_S).trans (dvd_mul_left _ _)
  have hrew : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = (2 ^ (a + 1) * ∏ p ∈ S, p) * c := by
    rw [pow_succ]
    ring
  rw [hrew] at hdvd_bal
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr_prime Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopS : Nat.Coprime r (∏ p ∈ S, p) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    exact hr_prime.coprime_iff_not_dvd.mpr fun h => by
      have he := (Nat.prime_dvd_prime_iff_eq hr_prime (hS p hp).1).mp h
      exact (hS p hp).2 (he ▸ hr_dvd.trans (dvd_mul_left c (2 ^ a)))
  have hcop : Nat.Coprime (r ^ T.card) (2 ^ (a + 1) * ∏ p ∈ S, p) :=
    (hcop2.mul_right hcopS).pow_left T.card
  have hdvd_c : r ^ T.card ∣ c := hcop.dvd_of_dvd_mul_left hdvd_bal
  exact (hr_prime.pow_dvd_iff_le_factorization hc.pos.ne').mp hdvd_c

-- An odd prime p with ordCompl[2] (1 + p) = 1 satisfies 1 + p = 2 ^ ((1 + p).factorization 2).
private theorem mersenne_of_ordCompl_eq_one {p : ℕ}
    (hord : ordCompl[2] (1 + p) = 1) : 1 + p = 2 ^ (1 + p).factorization 2 := by
  have hmul : 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  rw [hord, mul_one] at hmul
  exact hmul.symm

-- If p in S does not trigger r | 1 + p and 1 + p is not a power of 2, its smallest odd prime factor q lies in S with unique parent p.
private theorem internal_child_exists {a c r p : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c) (hr_pf : c.primeFactors = {r})
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hpS : p ∈ S) (hnr : ¬ r ∣ 1 + p) (hord : ordCompl[2] (1 + p) ≠ 1) :
    (ordCompl[2] (1 + p)).minFac ∈ S ∧
      2 * (ordCompl[2] (1 + p)).minFac ≤ 1 + p ∧
      ∀ s ∈ S.erase p, ¬ (ordCompl[2] (1 + p)).minFac ∣ 1 + s := by
  let d := ordCompl[2] (1 + p)
  have hp_prime : p.Prime := (hS p hpS).1
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp2 : p ≠ 2 := fun h => (hS p hpS).2 (h ▸ h2b)
  have hd_ne1 : d ≠ 1 := hord
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd_ne1
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hq_p1 : q ∣ 1 + p := hqd.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hq2 : q ≠ 2 := by
    intro h
    apply Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
    change 2 ∣ d
    rwa [← h]
  have hq_ne_r : q ≠ r := fun h => hnr (h ▸ hq_p1)
  have hq_nc : ¬ q ∣ c := by
    intro h
    have hmem : q ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, h, hc.pos.ne'⟩
    rw [hr_pf, Finset.mem_singleton] at hmem
    exact hq_ne_r hmem
  have hcop_bal : Nat.Coprime q (2 * (2 ^ a * c)) := by
    have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have hcopc : Nat.Coprime q c := hq.coprime_iff_not_dvd.mpr hq_nc
    exact hcop2.mul_right ((hcop2.pow_right a).mul_right hcopc)
  have hq_nb : ¬ q ∣ 2 * (2 ^ a * c) := hq.coprime_iff_not_dvd.mp hcop_bal
  have hq_dvd_bal : q ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
    rw [← heq]
    exact hq_p1.trans ((Finset.dvd_prod_of_mem (fun s => 1 + s) hpS).trans (dvd_mul_left _ _))
  have hq_dvd_S : q ∣ ∏ s ∈ S, s :=
    (hq.dvd_mul.mp hq_dvd_bal).resolve_left hq_nb
  have hqS : q ∈ S := by
    obtain ⟨s, hsS, hqs⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hq_dvd_S
    have he := (Nat.prime_dvd_prime_iff_eq hq (hS s hsS).1).mp hqs
    exact he.symm ▸ hsS
  have h2q : 2 * q ≤ 1 + p := by
    have hp_mod : p % 2 = 1 := (hp_prime.eq_two_or_odd).resolve_left hp2
    have h2p1 : 2 ∣ 1 + p := by omega
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
    exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p1 hq_p1)
  refine ⟨hqS, h2q, fun s hs hqs => ?_⟩
  have hs_ne : s ≠ p := (Finset.mem_erase.mp hs).1
  have hsS : s ∈ S := (Finset.mem_erase.mp hs).2
  have hsub : ({p, s} : Finset ℕ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hpS, Finset.singleton_subset_iff.mpr hsS⟩
  have hqq : q * q ∣ (2 * (2 ^ a * c)) * ∏ t ∈ S, t := by
    rw [← heq]
    have hmul : q * q ∣ (1 + p) * (1 + s) := mul_dvd_mul hq_p1 hqs
    rw [← Finset.prod_pair hs_ne.symm] at hmul
    exact (hmul.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)).trans (dvd_mul_left _ _)
  rw [← Finset.mul_prod_erase S (fun t : ℕ => t) hqS] at hqq
  have hqq' : q * q ∣ q * ((2 * (2 ^ a * c)) * ∏ t ∈ S.erase q, t) := by
    simpa only [mul_left_comm] using hqq
  have hrest : q ∣ (2 * (2 ^ a * c)) * ∏ t ∈ S.erase q, t :=
    Nat.dvd_of_mul_dvd_mul_left hq.pos hqq'
  have hq_erase : q ∣ ∏ t ∈ S.erase q, t := (hq.dvd_mul.mp hrest).resolve_left hq_nb
  obtain ⟨t, ht, hqt⟩ := (hq.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hq_erase
  have htS : t ∈ S := Finset.mem_of_mem_erase ht
  have he := (Nat.prime_dvd_prime_iff_eq hq (hS t htS).1).mp hqt
  exact (Finset.mem_erase.mp ht).1 he.symm

-- Case 1: Uniform bound on the number of Mersenne primes (1 + p = 2^v) in the simple support S.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2)).card ≤ M

-- Case 2: Uniform bound on non-donor simple primes p in S whose smallest odd shifted prime q lies in S with unique parent p.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ c.primeFactors,
        (S.filter (fun p => ¬ r ∣ 1 + p ∧ ordCompl[2] (1 + p) ≠ 1 ∧
          (ordCompl[2] (1 + p)).minFac ∈ S ∧
          2 * (ordCompl[2] (1 + p)).minFac ≤ 1 + p ∧
          ∀ s ∈ S.erase p, ¬ (ordCompl[2] (1 + p)).minFac ∣ 1 + s)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc_ne9
  obtain ⟨r, hr_pf, hr_prime, hr2, hr_dvd⟩ := single_prime_core hc_odd hc_card
  have hr_mem : r ∈ c.primeFactors := hr_pf ▸ Finset.mem_singleton_self r
  obtain ⟨M1, hM1⟩ := h1 c hc_odd hc_pow hc_card hc_ne9
  obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hc_ne9
  refine ⟨c.factorization r + M1 + M2, ?_⟩
  intro a S b u ha5 hScard hSsub hS heq
  let Tdonor := S.filter (fun p => r ∣ 1 + p)
  let Tmers := S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2)
  let Tint := S.filter (fun p => ¬ r ∣ 1 + p ∧ ordCompl[2] (1 + p) ≠ 1 ∧
    (ordCompl[2] (1 + p)).minFac ∈ S ∧
    2 * (ordCompl[2] (1 + p)).minFac ≤ 1 + p ∧
    ∀ s ∈ S.erase p, ¬ (ordCompl[2] (1 + p)).minFac ∣ 1 + s)
  have hcover : S ⊆ Tdonor ∪ (Tmers ∪ Tint) := by
    intro p hpS
    by_cases hrp : r ∣ 1 + p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hrp⟩)
    · apply Finset.mem_union_right
      by_cases hord : ordCompl[2] (1 + p) = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hpS, mersenne_of_ordCompl_eq_one hord⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hpS, hrp, hord, internal_child_exists ha5 hc_odd hr_pf hS heq hpS hrp hord⟩)
  have hd : Tdonor.card ≤ c.factorization r :=
    core_donor_card_le hc_odd hr_prime hr2 hr_dvd hS heq
  have hm : Tmers.card ≤ M1 := hM1 a S ha5 hScard hSsub hS heq
  have hi : Tint.card ≤ M2 := hM2 a S ha5 hScard hSsub hS heq r hr_mem
  have hcu : S.card ≤ Tdonor.card + (Tmers.card + Tint.card) :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3
