import OMAReductions.R_oeis_a265402_R1_H1_R1

-- Reduction oeis-a265402.R1.H1.R1.H2.R1 of step oeis-a265402.R1.H1.R1.H2
-- Credit: @q1003107576-commits
--
-- Structural reduction for r = |primeFactors n| >= 4:
-- 1. Proves n is odd, squarefree, and has at most one prime factor p = 3 (mod 4)
--    (via mod 4 parity of s and quadratic residue (-1 mod q) when another q = 3 mod 4 divides 2n).
-- 2. Completely eliminates r = 4 (exponents s1 > s2 > s3 > s4 >= 2: s4 >= 5 and s4 = 4 fail by growth,
--    s4 = 3 bounds n < 2^19 leaving 7 finite checks, s4 = 2 forces p3 | 2*p1*p2 + 1 with congruence contradiction).
-- 3. For r = 5, forces the largest prime factor to have exponent s5 in {2, 3}.
-- H1: residual r = 5 with s_max in {2, 3}.
-- H2: residual r >= 6.

namespace OMA.R_oeis_a265402_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n.primeFactors.card = 5 → Odd n → Squarefree n →
    (n.primeFactors.filter fun p => p % 4 = 3).card ≤ 1 →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) →
    (∃ p ∈ n.primeFactors, 2 * n = p + p ^ 2 ∨ 2 * n = p + p ^ 3) →
    IsPrimePow (2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n.primeFactors.card → Odd n → Squarefree n →
    (n.primeFactors.filter fun p => p % 4 = 3).card ≤ 1 →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) →
    IsPrimePow (2 * n - 1)

lemma odd_of_cond {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) : Odd n := by
  by_contra hn
  rw [Nat.not_odd_iff_even] at hn
  obtain ⟨m, hm⟩ := hn
  have h2 : 2 ∣ n := ⟨m, by omega⟩
  obtain ⟨s, hs, hps⟩ := h 2 Nat.prime_two h2
  have h2sq : 2 ^ 2 ∣ 2 * n := ⟨m, by omega⟩
  exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd Nat.prime_two hs hps h2sq

lemma squarefree_of_cond {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpsq : p ^ 2 ∣ n := by rwa [sq]
  obtain ⟨s, hs, hps⟩ := h p hp (dvd_trans (dvd_pow_self p (by norm_num)) hpsq)
  exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd hp hs hps (Dvd.dvd.mul_left hpsq 2)

lemma mod4_three_implies_odd_exp {n p s : ℕ} (hodd : Odd n) (hp4 : p % 4 = 3)
    (hps : 2 * n = p + p ^ s) : Odd s := by
  by_contra hs
  rw [Nat.not_odd_iff_even] at hs
  obtain ⟨k, rfl⟩ := hs
  have hsqmod : (p ^ 2) % 4 = 1 := by
    rw [sq, Nat.mul_mod, hp4]
  have hpowmod : (p ^ (k + k)) % 4 = 1 := by
    rw [show k + k = 2 * k by ring, pow_mul, Nat.pow_mod, hsqmod, one_pow]
    norm_num
  have hsummod : (p + p ^ (k + k)) % 4 = 0 := by
    rw [Nat.add_mod, hp4, hpowmod]
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have h2n : (2 * n) % 4 = 2 := by omega
  omega

lemma at_most_one_mod4_three {n : ℕ} (hodd : Odd n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) :
    (n.primeFactors.filter fun p => p % 4 = 3).card ≤ 1 := by
  by_contra hlt
  have h1lt : 1 < (n.primeFactors.filter fun p => p % 4 = 3).card := by omega
  obtain ⟨p, hpF, q, hqF, hpq⟩ := Finset.one_lt_card.mp h1lt
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hpF hqF
  rcases hpF with ⟨⟨hp, hpn, _⟩, hp4⟩
  rcases hqF with ⟨⟨hq, hqn, _⟩, hq4⟩
  obtain ⟨s, hs, hps⟩ := h p hp hpn
  have hsodd : Odd s := mod4_three_implies_odd_exp hodd hp4 hps
  obtain ⟨k, hk⟩ := hsodd
  have hfact : 2 * n = p * (1 + (p ^ k) ^ 2) := by
    rw [hps, hk, pow_add, pow_one, show p ^ (2 * k) = (p ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  have hqdvd2n : q ∣ 2 * n := Dvd.dvd.mul_left hqn 2
  rw [hfact] at hqdvd2n
  have hqnotp : ¬ q ∣ p := by
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  have hqdvd : q ∣ 1 + (p ^ k) ^ 2 := (hq.dvd_mul.mp hqdvd2n).resolve_left hqnotp
  have : Fact q.Prime := ⟨hq⟩
  have hneg1 : IsSquare (-1 : ZMod q) := by
    refine ⟨((p ^ k : ℕ) : ZMod q), ?_⟩
    have hz : ((1 + (p ^ k) ^ 2 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + (p ^ k) ^ 2) q).mpr hqdvd
    push_cast at hz ⊢
    linear_combination -hz
  rw [ZMod.exists_sq_eq_neg_one_iff] at hneg1
  omega

lemma exp_strict_anti {p q s t : ℕ} (hp2 : 2 ≤ p) (hpq : p < q) (hs : 2 ≤ s) (_ht : 2 ≤ t)
    (heq : p + p ^ s = q + q ^ t) : t < s := by
  by_contra hst
  have hst' : s ≤ t := by omega
  have h1 : p ^ s < q ^ s := Nat.pow_lt_pow_left hpq (by omega)
  have h2 : q ^ s ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst'
  omega

lemma four_case_step2 {p1 p2 p3 p4 s3 : ℕ} (hp3_prime : p3.Prime) (hp3_odd : Odd p3)
    (hp1_pos : 0 < p1) (hp2_pos : 0 < p2) (hp13 : p1 < p3) (hp23 : p2 < p3) (hp3_ge : 7 ≤ p3)
    (hs3 : 3 ≤ s3) (heq4 : p4 + 1 = 2 * p1 * p2 * p3) (heq3 : p3 + p3 ^ s3 = p4 * (2 * p1 * p2 * p3)) :
    False := by
  obtain ⟨r, rfl⟩ : ∃ r, s3 = r + 2 := ⟨s3 - 2, by omega⟩
  have hr1 : 1 ≤ r := by omega
  set m := 2 * p1 * p2
  have hm_ge1 : 1 ≤ m := by
    simp only [m]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hp1_pos) hp2_pos
  have h1 : 1 + p3 ^ (r + 1) = p4 * m := by
    apply Nat.eq_of_mul_eq_mul_left hp3_prime.pos
    have hmul : p3 * (1 + p3 ^ (r + 1)) = p3 * (p4 * m) := by
      calc p3 * (1 + p3 ^ (r + 1))
          = p3 + p3 ^ (r + 2) := by rw [pow_succ']; ring
        _ = p4 * (2 * p1 * p2 * p3) := heq3
        _ = p3 * (p4 * m) := by simp [m]; ring
    exact hmul
  have h2 : (m + 1) + p3 * p3 ^ r = p3 * m ^ 2 := by
    have h41 : p4 * m + m = (p4 + 1) * m := by ring
    rw [heq4] at h41
    have h42 : (2 * p1 * p2 * p3) * m = p3 * m ^ 2 := by simp [m]; ring
    rw [h42] at h41
    have h1' : p3 * p3 ^ r = p3 ^ (r + 1) := by rw [pow_succ']
    omega
  have hp3_dvd_m1 : p3 ∣ m + 1 := by
    have hdsum : p3 ∣ (m + 1) + p3 * p3 ^ r := ⟨m ^ 2, by rw [h2]⟩
    exact (Nat.dvd_add_left (dvd_mul_right p3 (p3 ^ r))).mp hdsum
  obtain ⟨k, hk⟩ := hp3_dvd_m1
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have hk_eq : k + p3 ^ r = m ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp3_prime.pos
    calc p3 * (k + p3 ^ r) = p3 * k + p3 * p3 ^ r := by ring
      _ = (m + 1) + p3 * p3 ^ r := by rw [← hk]
      _ = p3 * m ^ 2 := h2
  have hk_sub : (k - 1) + p3 ^ r = (m - 1) * (m + 1) := by
    zify [hk1, hm_ge1]
    have : (k : ℤ) + (p3 : ℤ) ^ r = (m : ℤ) ^ 2 := by exact_mod_cast hk_eq
    linarith
  have hp3_dvd_k1 : p3 ∣ k - 1 := by
    have hdprod : p3 ∣ (m - 1) * (m + 1) := dvd_mul_of_dvd_right ⟨k, hk⟩ (m - 1)
    rw [← hk_sub] at hdprod
    exact (Nat.dvd_add_left (dvd_pow_self p3 (by omega))).mp hdprod
  obtain ⟨q, hq⟩ := hp3_dvd_k1
  have hkq : k = 1 + p3 * q := by omega
  rcases q with _ | _ | q
  · simp at hkq
    subst hkq
    have hm_eq : m + 1 = p3 := by simpa using hk
    have hr_eq : p3 ^ r = p3 * (p3 - 2) := by
      have hm_n : m + 1 = p3 := hm_eq
      zify [hm_ge1, show 2 ≤ p3 by omega]
      have hm_z : (m : ℤ) = (p3 : ℤ) - 1 := by
        have : (m : ℤ) + 1 = p3 := by exact_mod_cast hm_n
        linarith
      have hk_z : 1 + (p3 : ℤ) ^ r = (m : ℤ) ^ 2 := by exact_mod_cast hk_eq
      rw [hm_z] at hk_z
      linarith
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have : r = 1 := by omega
      subst this
      rw [pow_one] at hr_eq
      have : p3 * 1 = p3 * (p3 - 2) := by omega
      have := Nat.eq_of_mul_eq_mul_left hp3_prime.pos this
      omega
    · have hp3_sq : p3 ^ 2 ∣ p3 ^ r := pow_dvd_pow p3 hr2
      rw [hr_eq, sq] at hp3_sq
      have hd2 : p3 ∣ p3 - 2 := Nat.dvd_of_mul_dvd_mul_left hp3_prime.pos hp3_sq
      have hle := Nat.le_of_dvd (by omega) hd2
      omega
  · simp at hkq
    rw [hkq] at hk
    obtain ⟨t, ht⟩ := hp3_odd
    have hm1_odd : 2 * (p1 * p2) + 1 = m + 1 := by simp [m]; ring
    have hrhs_even : p3 * (1 + p3) = 2 * (p3 * (t + 1)) := by rw [ht]; ring
    rw [← hm1_odd, hrhs_even] at hk
    omega
  · have hp12 : p1 * p2 < p3 * p3 := Nat.mul_lt_mul'' hp13 hp23
    have hbound1 : m + 2 ≤ 2 * p3 ^ 2 := by
      have hm2 : m = 2 * (p1 * p2) := by simp [m]; ring
      nlinarith
    have hbound2 : 2 * p3 ^ 2 + p3 ≤ m + 1 := by
      calc 2 * p3 ^ 2 + p3 = p3 * (1 + p3 * 2) := by ring
        _ ≤ p3 * k := by
          rw [hkq]
          exact Nat.mul_le_mul_left p3 (Nat.add_le_add_left (Nat.mul_le_mul_left p3 (by omega)) 1)
        _ = m + 1 := hk.symm
    omega

lemma four_case_false {n : ℕ} (h4 : n.primeFactors.card = 4) (hodd : Odd n) (hsq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) : False := by
  have hn0 : n ≠ 0 := by
    intro hz
    simp [hz] at h4
  have hlen : (n.primeFactors.sort (· ≤ ·)).length = 4 := by
    rw [Finset.length_sort, h4]
  rcases hL : n.primeFactors.sort (· ≤ ·) with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp only [hL, List.length_cons] at hlen
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst ht
    have hle : [p1, p2, p3, p4].Pairwise (· ≤ ·) := by
      rw [← hL]
      apply Finset.pairwise_sort
    have hnodup : [p1, p2, p3, p4].Nodup := by
      rw [← hL]
      apply Finset.sort_nodup
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hle
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnodup
    rcases hle with ⟨⟨hp12_le, _, _⟩, ⟨hp23_le, _⟩, hp34_le, -⟩
    rcases hnodup with ⟨⟨hp12_ne, hp13_ne, hp14_ne⟩, ⟨hp23_ne, hp24_ne⟩, hp34_ne⟩
    have hp12 : p1 < p2 := lt_of_le_of_ne hp12_le hp12_ne
    have hp23 : p2 < p3 := lt_of_le_of_ne hp23_le hp23_ne
    have hp34 : p3 < p4 := lt_of_le_of_ne hp34_le hp34_ne
    have hpf : n.primeFactors = {p1, p2, p3, p4} := by
      ext x
      rw [← Finset.mem_sort (· ≤ ·), hL]
      simp
    have hprod : n = p1 * p2 * p3 * p4 := by
      have hp := Nat.prod_primeFactors_of_squarefree hsq
      rw [hpf, Finset.prod_insert (by simp [hp12_ne, hp13_ne, hp14_ne]),
        Finset.prod_insert (by simp [hp23_ne, hp24_ne]),
        Finset.prod_insert (by simp [hp34_ne]), Finset.prod_singleton] at hp
      linarith [hp]
    have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp1_odd : Odd p1 := hodd.of_dvd_nat (by rw [hprod]; exact ⟨p2 * p3 * p4, by ring⟩)
    have hp2_odd : Odd p2 := hodd.of_dvd_nat (by rw [hprod]; exact ⟨p1 * p3 * p4, by ring⟩)
    have hp3_odd : Odd p3 := hodd.of_dvd_nat (by rw [hprod]; exact ⟨p1 * p2 * p4, by ring⟩)
    have hp4_odd : Odd p4 := hodd.of_dvd_nat (by rw [hprod]; exact ⟨p1 * p2 * p3, by ring⟩)
    have hp1_ge3 : 3 ≤ p1 := by have := hp1.two_le; obtain ⟨k, hk⟩ := hp1_odd; omega
    have hp2_ge5 : 5 ≤ p2 := by obtain ⟨k, hk⟩ := hp2_odd; omega
    have hp3_ge7 : 7 ≤ p3 := by obtain ⟨k, hk⟩ := hp3_odd; omega
    have hp4_ne9 : p4 ≠ 9 := by rintro rfl; exact absurd hp4 (by norm_num)
    have hp4_ge11 : 11 ≤ p4 := by obtain ⟨k, hk⟩ := hp4_odd; omega
    obtain ⟨s1, hs1, hE1⟩ := h p1 hp1 (by rw [hprod]; exact ⟨p2 * p3 * p4, by ring⟩)
    obtain ⟨s2, hs2, hE2⟩ := h p2 hp2 (by rw [hprod]; exact ⟨p1 * p3 * p4, by ring⟩)
    obtain ⟨s3, hs3, hE3⟩ := h p3 hp3 (by rw [hprod]; exact ⟨p1 * p2 * p4, by ring⟩)
    obtain ⟨s4, hs4, hE4⟩ := h p4 hp4 (by rw [hprod]; exact ⟨p1 * p2 * p3, by ring⟩)
    have hs43 : s4 < s3 := exp_strict_anti hp3.two_le hp34 hs3 hs4 (by rw [← hE3, ← hE4])
    have hs32 : s3 < s2 := exp_strict_anti hp2.two_le hp23 hs2 hs3 (by rw [← hE2, ← hE3])
    have hs21 : s2 < s1 := exp_strict_anti hp1.two_le hp12 hs1 hs2 (by rw [← hE1, ← hE2])
    rcases Nat.lt_or_ge s4 5 with hs4_lt5 | hs4_ge5
    · interval_cases s4
      · -- s4 = 2
        have hmul4 : p4 * (p4 + 1) = p4 * (2 * p1 * p2 * p3) := by
          calc p4 * (p4 + 1) = p4 + p4 ^ 2 := by ring
            _ = 2 * n := hE4.symm
            _ = p4 * (2 * p1 * p2 * p3) := by rw [hprod]; ring
        have heq4 : p4 + 1 = 2 * p1 * p2 * p3 := Nat.eq_of_mul_eq_mul_left hp4.pos hmul4
        have heq3 : p3 + p3 ^ s3 = p4 * (2 * p1 * p2 * p3) := by
          calc p3 + p3 ^ s3 = 2 * n := hE3.symm
            _ = p4 * (2 * p1 * p2 * p3) := by rw [hprod]; ring
        exact four_case_step2 hp3 hp3_odd hp1.pos hp2.pos (lt_trans hp12 hp23) hp23 hp3_ge7 (by omega) heq4 heq3
      · -- s4 = 3
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hp1_lt : p1 ^ 6 < 2 * n := by
          have := Nat.pow_le_pow_right hp1.pos (by omega : 6 ≤ s1)
          omega
        have hp2_lt : p2 ^ 5 < 2 * n := by
          have := Nat.pow_le_pow_right hp2.pos (by omega : 5 ≤ s2)
          omega
        have hp3_lt : p3 ^ 4 < 2 * n := by
          have := Nat.pow_le_pow_right hp3.pos (by omega : 4 ≤ s3)
          omega
        have hp4_lt : p4 ^ 3 < 2 * n := by omega
        have hpow1 : (p1 ^ 6) ^ 10 < (2 * n) ^ 10 := Nat.pow_lt_pow_left hp1_lt (by norm_num)
        have hpow2 : (p2 ^ 5) ^ 12 < (2 * n) ^ 12 := Nat.pow_lt_pow_left hp2_lt (by norm_num)
        have hpow3 : (p3 ^ 4) ^ 15 < (2 * n) ^ 15 := Nat.pow_lt_pow_left hp3_lt (by norm_num)
        have hpow4 : (p4 ^ 3) ^ 20 < (2 * n) ^ 20 := Nat.pow_lt_pow_left hp4_lt (by norm_num)
        have hcomb : n ^ 60 < (2 * n) ^ 57 := by
          have hl : n ^ 60 = (p1 ^ 6) ^ 10 * (p2 ^ 5) ^ 12 * (p3 ^ 4) ^ 15 * (p4 ^ 3) ^ 20 := by
            rw [hprod]
            ring
          have hr : (2 * n) ^ 57 = (2 * n) ^ 10 * (2 * n) ^ 12 * (2 * n) ^ 15 * (2 * n) ^ 20 := by
            ring
          rw [hl, hr]
          exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hpow1 hpow2) hpow3) hpow4
        have hn3_lt : n ^ 3 < (2 ^ 19) ^ 3 := by
          have hl : n ^ 57 * n ^ 3 = n ^ 60 := by ring
          have hr : n ^ 57 * (2 ^ 19) ^ 3 = (2 * n) ^ 57 := by ring
          have hn57 : n ^ 57 * n ^ 3 < n ^ 57 * (2 ^ 19) ^ 3 := by
            rw [hl, hr]
            exact hcomb
          exact Nat.lt_of_mul_lt_mul_left hn57
        have hn_lt : n < 2 ^ 19 := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hn3_lt
        have h2n_lt : 2 * n < 1048576 := by
          have : 2 ^ 19 = 524288 := by norm_num
          omega
        have hp1_lt11 : p1 < 11 := by
          by_contra hp1_ge11
          have h11 : 11 ^ 6 ≤ p1 ^ 6 := Nat.pow_le_pow_left (by omega) 6
          have : (11 : ℕ) ^ 6 = 1771561 := by norm_num
          omega
        have hp1_ne9 : p1 ≠ 9 := by rintro rfl; exact absurd hp1 (by norm_num)
        have hp1_mod : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
        have hp1_cases : p1 = 3 ∨ p1 = 5 ∨ p1 = 7 := by omega
        rcases hp1_cases with hp1_eq | hp1_eq | hp1_eq
        · rw [hp1_eq] at hE1
          have hs1_odd : Odd s1 := mod4_three_implies_odd_exp hodd (by norm_num) hE1
          have hs1_lt13 : s1 < 13 := by
            by_contra hs1_ge13
            have h3pow : 3 ^ 13 ≤ 3 ^ s1 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : (3 : ℕ) ^ 13 = 1594323 := by norm_num
            omega
          have hs1_cases : s1 = 7 ∨ s1 = 9 ∨ s1 = 11 := by
            obtain ⟨k, hk⟩ := hs1_odd
            omega
          rcases hs1_cases with hs1_eq | hs1_eq | hs1_eq
          · rw [hs1_eq] at hE1
            have hn_eq : n = 1095 := by omega
            have h73 : 73 ∣ n := ⟨15, by omega⟩
            obtain ⟨t73, ht73, hE73⟩ := h 73 (by norm_num) h73
            have : 73 ^ 2 ≤ 73 ^ t73 := Nat.pow_le_pow_right (by norm_num) ht73
            have : (73 : ℕ) ^ 2 = 5329 := by norm_num
            omega
          · rw [hs1_eq] at hE1
            have hn_eq : n = 9843 := by omega
            have h193 : 193 ∣ n := ⟨51, by omega⟩
            obtain ⟨t193, ht193, hE193⟩ := h 193 (by norm_num) h193
            have : 193 ^ 2 ≤ 193 ^ t193 := Nat.pow_le_pow_right (by norm_num) ht193
            have : (193 : ℕ) ^ 2 = 37249 := by norm_num
            omega
          · rw [hs1_eq] at hE1
            have hn_eq : n = 88575 := by omega
            have h5sq : 5 * 5 ∣ n := ⟨3543, by omega⟩
            exact (Nat.squarefree_iff_prime_squarefree.mp hsq 5 (by norm_num)) h5sq
        · rw [hp1_eq] at hE1
          have hs1_lt9 : s1 < 9 := by
            by_contra hs1_ge9
            have h5pow : 5 ^ 9 ≤ 5 ^ s1 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : (5 : ℕ) ^ 9 = 1953125 := by norm_num
            omega
          have hs1_cases : s1 = 6 ∨ s1 = 7 ∨ s1 = 8 := by omega
          rcases hs1_cases with hs1_eq | hs1_eq | hs1_eq
          · rw [hs1_eq] at hE1
            have hn_eq : n = 7815 := by omega
            have h3mem : 3 ∈ n.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨by norm_num, ⟨2605, by omega⟩, hn0⟩
            rw [hpf] at h3mem
            simp at h3mem
            omega
          · rw [hs1_eq] at hE1
            have hn_eq : n = 39065 := by omega
            have h601 : 601 ∣ n := ⟨65, by omega⟩
            obtain ⟨t601, ht601, hE601⟩ := h 601 (by norm_num) h601
            have : 601 ^ 2 ≤ 601 ^ t601 := Nat.pow_le_pow_right (by norm_num) ht601
            have : (601 : ℕ) ^ 2 = 361201 := by norm_num
            omega
          · rw [hs1_eq] at hE1
            have hn_eq : n = 195315 := by omega
            have h3mem : 3 ∈ n.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨by norm_num, ⟨65105, by omega⟩, hn0⟩
            rw [hpf] at h3mem
            simp at h3mem
            omega
        · rw [hp1_eq] at hE1
          have hs1_odd : Odd s1 := mod4_three_implies_odd_exp hodd (by norm_num) hE1
          have hs1_lt9 : s1 < 9 := by
            by_contra hs1_ge9
            have h7pow : 7 ^ 9 ≤ 7 ^ s1 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : (7 : ℕ) ^ 9 = 40353607 := by norm_num
            omega
          have hs1_eq : s1 = 7 := by
            obtain ⟨k, hk⟩ := hs1_odd
            omega
          rw [hs1_eq] at hE1
          have hn_eq : n = 411775 := by omega
          have h5mem : 5 ∈ n.primeFactors := by
            rw [Nat.mem_primeFactors]
            exact ⟨by norm_num, ⟨82355, by omega⟩, hn0⟩
          rw [hpf] at h5mem
          simp at h5mem
          omega
      · -- s4 = 4
        have hm4 : p4 * (1 + p4 ^ 3) = p4 * (2 * p1 * p2 * p3) := by
          calc p4 * (1 + p4 ^ 3) = p4 + p4 ^ 4 := by ring
            _ = 2 * n := hE4.symm
            _ = p4 * (2 * p1 * p2 * p3) := by rw [hprod]; ring
        have h4eq : 1 + p4 ^ 3 = 2 * p1 * p2 * p3 := Nat.eq_of_mul_eq_mul_left hp4.pos hm4
        have hp12_lt : p1 * p2 < p3 ^ 2 := by
          have := Nat.mul_lt_mul'' (lt_trans hp12 hp23) hp23
          nlinarith
        have hp4_cub : p4 ^ 3 < 2 * p3 ^ 3 := by nlinarith
        have hp3_s3 : p3 ^ 5 ≤ p3 ^ s3 := Nat.pow_le_pow_right hp3.pos (by omega : 5 ≤ s3)
        have hp3_pow : p3 * p3 ^ 4 < p3 * (2 * p1 * p2 * p4) := by
          calc p3 * p3 ^ 4 = p3 ^ 5 := by ring
            _ ≤ p3 ^ s3 := hp3_s3
            _ < p3 + p3 ^ s3 := by omega
            _ = 2 * n := hE3.symm
            _ = p3 * (2 * p1 * p2 * p4) := by rw [hprod]; ring
        have hp3_lt4 : p3 ^ 4 < 2 * p1 * p2 * p4 := Nat.lt_of_mul_lt_mul_left hp3_pow
        have hp3_lt4' : p3 ^ 2 * p3 ^ 2 < p3 ^ 2 * (2 * p4) := by nlinarith
        have hp3_sq : p3 ^ 2 < 2 * p4 := Nat.lt_of_mul_lt_mul_left hp3_lt4'
        have hp3_cub6 : (p3 ^ 2) ^ 3 < (2 * p4) ^ 3 := Nat.pow_lt_pow_left hp3_sq (by norm_num)
        have hp3_lt16 : p3 ^ 3 * p3 ^ 3 < p3 ^ 3 * 16 := by
          calc p3 ^ 3 * p3 ^ 3 = (p3 ^ 2) ^ 3 := by ring
            _ < (2 * p4) ^ 3 := hp3_cub6
            _ = 8 * p4 ^ 3 := by ring
            _ < 8 * (2 * p3 ^ 3) := by omega
            _ = p3 ^ 3 * 16 := by ring
        have hp3_cub_lt : p3 ^ 3 < 16 := Nat.lt_of_mul_lt_mul_left hp3_lt16
        have hp3_cub_ge : 5 ^ 3 ≤ p3 ^ 3 := Nat.pow_le_pow_left (by omega : 5 ≤ p3) 3
        omega
    · -- s4 >= 5
      have hp4_pow5 : p4 ^ 5 ≤ p4 ^ s4 := Nat.pow_le_pow_right hp4.pos hs4_ge5
      have hp4_lt_rhs : p4 * p4 ^ 4 < p4 * (2 * p4 ^ 3) := by
        calc p4 * p4 ^ 4 = p4 ^ 5 := by ring
          _ ≤ p4 ^ s4 := hp4_pow5
          _ < p4 + p4 ^ s4 := by omega
          _ = 2 * n := hE4.symm
          _ = p4 * (2 * p1 * p2 * p3) := by rw [hprod]; ring
          _ < p4 * (2 * p4 ^ 3) := by
            apply Nat.mul_lt_mul_of_pos_left _ hp4.pos
            have : p1 * p2 * p3 < p4 * p4 * p4 :=
              Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (lt_trans (lt_trans hp12 hp23) hp34) (lt_trans hp23 hp34)) hp34
            linarith [show p4 * p4 * p4 = p4 ^ 3 by ring]
      have hp4_lt4 : p4 ^ 4 < 2 * p4 ^ 3 := Nat.lt_of_mul_lt_mul_left hp4_lt_rhs
      rw [show p4 ^ 4 = p4 ^ 3 * p4 by ring, mul_comm 2 (p4 ^ 3)] at hp4_lt4
      have hp4_lt2 : p4 < 2 := Nat.lt_of_mul_lt_mul_left hp4_lt4
      omega

lemma five_case_exp_le_three {n : ℕ} (h5 : n.primeFactors.card = 5) (hsq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) :
    ∃ p ∈ n.primeFactors, 2 * n = p + p ^ 2 ∨ 2 * n = p + p ^ 3 := by
  have hn0 : n ≠ 0 := by
    intro hz
    simp [hz] at h5
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hlen : (n.primeFactors.sort (· ≤ ·)).length = 5 := by
    rw [Finset.length_sort, h5]
  rcases hL : n.primeFactors.sort (· ≤ ·) with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, t⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp only [hL, List.length_cons] at hlen
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst ht
    have hle : [p1, p2, p3, p4, p5].Pairwise (· ≤ ·) := by
      rw [← hL]
      apply Finset.pairwise_sort
    have hnodup : [p1, p2, p3, p4, p5].Nodup := by
      rw [← hL]
      apply Finset.sort_nodup
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hle
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnodup
    rcases hle with ⟨⟨hp12_le, _, _, _⟩, ⟨hp23_le, _, _⟩, ⟨hp34_le, _⟩, hp45_le, -⟩
    rcases hnodup with ⟨⟨hp12_ne, hp13_ne, hp14_ne, hp15_ne⟩,
      ⟨hp23_ne, hp24_ne, hp25_ne⟩, ⟨hp34_ne, hp35_ne⟩, hp45_ne⟩
    have hp12 : p1 < p2 := lt_of_le_of_ne hp12_le hp12_ne
    have hp23 : p2 < p3 := lt_of_le_of_ne hp23_le hp23_ne
    have hp34 : p3 < p4 := lt_of_le_of_ne hp34_le hp34_ne
    have hp45 : p4 < p5 := lt_of_le_of_ne hp45_le hp45_ne
    have hpf : n.primeFactors = {p1, p2, p3, p4, p5} := by
      ext x
      rw [← Finset.mem_sort (· ≤ ·), hL]
      simp
    have hprod : n = p1 * p2 * p3 * p4 * p5 := by
      have hp := Nat.prod_primeFactors_of_squarefree hsq
      rw [hpf, Finset.prod_insert (by simp [hp12_ne, hp13_ne, hp14_ne, hp15_ne]),
        Finset.prod_insert (by simp [hp23_ne, hp24_ne, hp25_ne]),
        Finset.prod_insert (by simp [hp34_ne, hp35_ne]),
        Finset.prod_insert (by simp [hp45_ne]), Finset.prod_singleton] at hp
      linarith [hp]
    have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp1_pos := hp1.pos
    have hp2_pos := hp2.pos
    have hp3_pos := hp3.pos
    have hp4_pos := hp4.pos
    have hp5_pos := hp5.pos
    obtain ⟨s1, hs1, hE1⟩ := h p1 hp1 (by rw [hprod]; exact ⟨p2 * p3 * p4 * p5, by ring⟩)
    obtain ⟨s2, hs2, hE2⟩ := h p2 hp2 (by rw [hprod]; exact ⟨p1 * p3 * p4 * p5, by ring⟩)
    obtain ⟨s3, hs3, hE3⟩ := h p3 hp3 (by rw [hprod]; exact ⟨p1 * p2 * p4 * p5, by ring⟩)
    obtain ⟨s4, hs4, hE4⟩ := h p4 hp4 (by rw [hprod]; exact ⟨p1 * p2 * p3 * p5, by ring⟩)
    obtain ⟨s5, hs5, hE5⟩ := h p5 hp5 (by rw [hprod]; exact ⟨p1 * p2 * p3 * p4, by ring⟩)
    have hs54 : s5 < s4 := exp_strict_anti hp4.two_le hp45 hs4 hs5 (by rw [← hE4, ← hE5])
    have hs43 : s4 < s3 := exp_strict_anti hp3.two_le hp34 hs3 hs4 (by rw [← hE3, ← hE4])
    have hs32 : s3 < s2 := exp_strict_anti hp2.two_le hp23 hs2 hs3 (by rw [← hE2, ← hE3])
    have hs21 : s2 < s1 := exp_strict_anti hp1.two_le hp12 hs1 hs2 (by rw [← hE1, ← hE2])
    by_cases hs5_le3 : s5 ≤ 3
    · refine ⟨p5, by rw [hpf]; simp, ?_⟩
      have : s5 = 2 ∨ s5 = 3 := by omega
      rcases this with rfl | rfl
      · exact Or.inl hE5
      · exact Or.inr hE5
    · exfalso
      have hs5_ge4 : 4 ≤ s5 := by omega
      have hp5_lt : p5 ^ 4 < 2 * n := by
        have := Nat.pow_le_pow_right hp5_pos hs5_ge4
        omega
      have hp4_lt : p4 ^ 5 < 2 * n := by
        have := Nat.pow_le_pow_right hp4_pos (by omega : 5 ≤ s4)
        omega
      have hp3_lt : p3 ^ 6 < 2 * n := by
        have := Nat.pow_le_pow_right hp3_pos (by omega : 6 ≤ s3)
        omega
      have hp2_lt : p2 ^ 6 < 2 * n := by
        have := Nat.pow_le_pow_right hp2_pos (by omega : 6 ≤ s2)
        omega
      have hp1_lt : p1 ^ 8 < 2 * n := by
        have := Nat.pow_le_pow_right hp1_pos (by omega : 8 ≤ s1)
        omega
      have hpow5 : (p5 ^ 4) ^ 30 < (2 * n) ^ 30 := Nat.pow_lt_pow_left hp5_lt (by norm_num)
      have hpow4 : (p4 ^ 5) ^ 24 < (2 * n) ^ 24 := Nat.pow_lt_pow_left hp4_lt (by norm_num)
      have hpow3 : (p3 ^ 6) ^ 20 < (2 * n) ^ 20 := Nat.pow_lt_pow_left hp3_lt (by norm_num)
      have hpow2 : (p2 ^ 6) ^ 20 < (2 * n) ^ 20 := Nat.pow_lt_pow_left hp2_lt (by norm_num)
      have hpow1 : (p1 ^ 8) ^ 15 < (2 * n) ^ 15 := Nat.pow_lt_pow_left hp1_lt (by norm_num)
      have hcomb : n ^ 120 < (2 * n) ^ 109 := by
        have hl : n ^ 120 =
            (p1 ^ 8) ^ 15 * (p2 ^ 6) ^ 20 * (p3 ^ 6) ^ 20 * (p4 ^ 5) ^ 24 * (p5 ^ 4) ^ 30 := by
          rw [hprod, mul_pow, mul_pow, mul_pow, mul_pow,
            ← pow_mul p1 8 15, ← pow_mul p2 6 20, ← pow_mul p3 6 20,
            ← pow_mul p4 5 24, ← pow_mul p5 4 30]
        have hr : (2 * n) ^ 109 =
            (2 * n) ^ 15 * (2 * n) ^ 20 * (2 * n) ^ 20 * (2 * n) ^ 24 * (2 * n) ^ 30 := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        rw [hl, hr]
        exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
          (Nat.mul_lt_mul'' hpow1 hpow2) hpow3) hpow4) hpow5
      have hn11_lt : n ^ 11 < 2 ^ 109 := by
        have hl : n ^ 109 * n ^ 11 = n ^ 120 := (pow_add n 109 11).symm
        have hr : n ^ 109 * 2 ^ 109 = (2 * n) ^ 109 := by rw [← mul_pow, mul_comm n 2]
        have hmul : n ^ 109 * n ^ 11 < n ^ 109 * 2 ^ 109 := by
          rw [hl, hr]
          exact hcomb
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp1_ge3 : 3 ≤ p1 := by
        have := hp1.two_le
        by_contra hp1_lt3
        have hp1_eq2 : p1 = 2 := by omega
        rw [hp1_eq2] at hE1
        have h2sq : 2 ^ 2 ∣ 2 * n := by rw [hprod, hp1_eq2]; exact ⟨p2 * p3 * p4 * p5, by ring⟩
        exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd Nat.prime_two hs1 hE1 h2sq
      have hn_ge2pow13 : 2 ^ 13 ≤ n := by
        have hp2_ne4 : p2 ≠ 4 := by rintro rfl; exact absurd hp2 (by norm_num)
        have hp3_ne6 : p3 ≠ 6 := by rintro rfl; exact absurd hp3 (by norm_num)
        have hp4_ne8 : p4 ≠ 8 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : 3 * 5 * 7 * 9 * 10 ≤ p1 * p2 * p3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            (by omega)) (by omega)) (by omega)
        rw [hprod]
        omega
      have hn11_ge : 2 ^ 143 ≤ n ^ 11 := by
        have h1 : (2 ^ 13) ^ 11 ≤ n ^ 11 := Nat.pow_le_pow_left hn_ge2pow13 11
        rw [← pow_mul] at h1
        exact h1
      have h2pow : (2 : ℕ) ^ 109 < 2 ^ 143 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      exact absurd (lt_trans (lt_of_le_of_lt hn11_ge hn11_lt) h2pow) (lt_irrefl _)

theorem main : H1 → H2 → OMA.R_oeis_a265402_R1_H1_R1.H2 := by
  intro h1 h2 n hcard h
  have hodd : Odd n := odd_of_cond h
  have hsq : Squarefree n := squarefree_of_cond h
  have hflt : (n.primeFactors.filter fun p => p % 4 = 3).card ≤ 1 := at_most_one_mod4_three hodd h
  rcases Nat.lt_or_ge n.primeFactors.card 5 with hlt5 | hge5
  · exfalso
    exact four_case_false (by omega) hodd hsq h
  · rcases Nat.lt_or_ge n.primeFactors.card 6 with hlt6 | hge6
    · have h5 : n.primeFactors.card = 5 := by omega
      exact h1 n h5 hodd hsq hflt h (five_case_exp_le_three h5 hsq h)
    · exact h2 n hge6 hodd hsq hflt h

end OMA.R_oeis_a265402_R1_H1_R1_H2_R1
