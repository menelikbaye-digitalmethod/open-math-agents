import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H1.R1.H2
-- Credit: @i-kacba

/-!
Here q is supplied by a repeated prime p and by no other prime, so q is a root of the forest of
simple primes and Graham's pressure argument (master_gen) applies with weight 1 + 1/q at q and
(4/3)(1 + 1/q) on the path 3 <- q, as in the sibling sparse_root_bound. For q at least 29 the
weights at 13 and 7 are sharpened. Every simple prime other than 3 and q is 1 mod 3 by the
uniqueness clause, and 3 is simple and is the least child of q, so q is the parent of neither 7
nor 13. A simple parent of 13 (with 13 its least child) is 25 mod 78 and not 25, hence at least
103: weight (14/13)(104/102) = 56/51 at 13. A simple parent of 7 is 13, or is 13 mod 42 and not
13 or 55, hence at least 97: weight (8/7)(56/51) = 64/51 at 7. The pressure product stays below
2 up to 17/16, which proves the band below. The two hypotheses are the remaining cases: q below
29 (that is q = 5), or q at least 29 with the core outside that band.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H2_R1

set_option maxHeartbeats 1000000 in
/-- Pressure bound with weights 56/51 at 13 and 64/51 at 7, for a root q at least 29 and an
admissible core with product at most 17/16: the binary exponent is at most 9. -/
private theorem band_root_bound {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 17 / 16)
    (h3s : n.factorization 3 = 1) (hq29 : 29 ≤ q)
    (hqp : q ∈ n.primeFactors) (hq3 : q % 3 = 2)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hqsrc : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → ¬ q ∣ 1 + r ^ n.factorization r) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqp
  -- the balance equation with kernel supported on S
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzS,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ∏ z ∈ M, z ^ n.factorization z := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℕ, K' = ∏ z ∈ M, (1 + z ^ n.factorization z) := ⟨_, rfl⟩
  rw [← hKd, ← hK'd] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    rw [hKd] at hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK0 : 0 < K := by
    rw [hKd]
    exact Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  -- the weights
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = 1 / (q : ℚ) := ⟨_, rfl⟩
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hu1 : u ≤ 1 / 29 := by
    rw [hu]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hq29
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + u) else
      if p = q then 1 + u else if p = 7 then 64 / 51 else if p = 13 then 56 / 51 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hq3ne : q ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + u) := by rw [hβ, if_pos rfl]
  have bq : β q = 1 + u := by rw [hβ, if_neg hq3ne, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ q → p ≠ 7 → p ≠ 13 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 hq h7 h13 => by rw [hβ, if_neg h3, if_neg hq, if_neg h7, if_neg h13]
  have b7 : β 7 = 64 / 51 := by
    rw [hβ, if_neg (by decide : (7 : ℕ) ≠ 3), if_neg (by omega : (7 : ℕ) ≠ q), if_pos rfl]
  have b13 : β 13 = 56 / 51 := by
    rw [hβ, if_neg (by decide : (13 : ℕ) ≠ 3), if_neg (by omega : (13 : ℕ) ≠ q),
      if_neg (by decide : (13 : ℕ) ≠ 7), if_pos rfl]
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    norm_num
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpp := (hP p hp).1
    by_cases h3 : p = 3
    · rw [h3, b3]
      constructor
      · norm_num
        linarith
      · norm_num
        linarith
    · by_cases hq : p = q
      · rw [hq, bq, hu]
        exact ⟨le_rfl, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hqprime.two_le⟩
      · by_cases h7 : p = 7
        · rw [h7, b7]
          norm_num
        · by_cases h13 : p = 13
          · rw [h13, b13]
            norm_num
          · rw [bgen p h3 hq h7 h13]
            exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hpp.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hcp hmin hne
    obtain ⟨hppf, hp2, hpS⟩ := (memP p).mp hp
    have hpe : n.factorization p = 1 := hs p hppf hp2 hpS
    by_cases h3 : c = 3
    · rw [h3] at hcp ⊢
      have hpq : p = q := huniq p hppf (by omega) (by omega)
      rw [hpq, bq, b3]
      norm_num
    · by_cases hq : c = q
      · exfalso
        rw [hq] at hcp
        have hno := hqsrc p hppf hp2 hpS
        rw [hpe, pow_one, add_comm] at hno
        exact hno hcp
      · -- 3 is simple and divides q + 1, so q is the parent of neither 7 nor 13.
        have h3S : (3 : ℕ) ∉ S := fun h3in => by
          have hsq := ((hS 3).mp h3in).2.2
          have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp hsq
          omega
        have hpprime := (hP p hp).1
        have hpq : p ≠ q := fun hpq => by
          have h3d : 3 ∣ p + 1 := by rw [hpq]; omega
          have h3le := hmin 3 Nat.prime_three (by decide) h3S h3d
          have hc2 := (hP c hc).1.two_le
          have hcne2 := (hP c hc).2
          omega
        have hpmod3 : p ≠ 3 → p % 3 = 1 := fun hp3 => by
          have hn2 : p % 3 ≠ 2 := fun h => hpq (huniq p hppf h (by rw [hpe]))
          have hn0' : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
            hpprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
          omega
        have hpodd : p % 2 = 1 := by
          rcases hpprime.eq_two_or_odd with he | ho
          · exact (hp2 he).elim
          · omega
        by_cases h7 : c = 7
        · rw [h7] at hcp
          by_cases hp13 : p = 13
          · rw [h7, hp13, b7, b13]
            norm_num
          · have hp3 : p ≠ 3 := by
              rintro rfl
              omega
            have hm3 := hpmod3 hp3
            have hp55 : p ≠ 55 := fun h => by
              rw [h] at hpprime
              norm_num at hpprime
            -- p = 13 modulo 42, and the next prime of that class is 97.
            have hp97 : 97 ≤ p := by omega
            have hp97q : (97 : ℚ) ≤ p := by exact_mod_cast hp97
            have hβp : β p ≤ 49 / 48 := (hB p hp).2.trans (by
              rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
              linarith)
            rw [h7, b7]
            norm_num
            linarith
        · by_cases h13 : c = 13
          · rw [h13] at hcp
            have hp3 : p ≠ 3 := by
              rintro rfl
              omega
            have hm3 := hpmod3 hp3
            have hp25 : p ≠ 25 := fun h => by
              rw [h] at hpprime
              norm_num at hpprime
            -- p = 25 modulo 78, and the next prime of that class is 103.
            have hp103 : 103 ≤ p := by omega
            have hp103q : (103 : ℚ) ≤ p := by exact_mod_cast hp103
            have hβp : β p ≤ 52 / 51 := (hB p hp).2.trans (by
              rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
              linarith)
            rw [h13, b13]
            norm_num
            linarith
          · exact absurd (bgen c h3 hq h7 h13) hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK hK0 E β hB h4
  -- the leaves
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hbig z hz)
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have := hNq z hz
      exact div_nonneg (by linarith) (by linarith)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le)
      (fun x hx => (hB x (hLP (Finset.mem_filter.mp hx).1)).2)).trans ?_
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.nleaf_bound
      (fun z hz => ⟨((hS z).mp hz).1, (hbig z hz)⟩) _ (fun x hx => ?_)
    obtain ⟨hxL, hne⟩ := Finset.mem_filter.mp hx
    have hxP := hP x (hLP hxL)
    refine ⟨?_, hne, hLleaf x hxL⟩
    rcases hxP.1.eq_two_or_odd with h | h
    · exact absurd h hxP.2
    · omega
  have h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le
  -- the kernel ratio
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)) := by
    rw [hKd, hK'd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
        calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hzpos : (0 : ℚ) < z := by linarith
      rw [div_le_iff₀ (by linarith)]
      have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
        linarith
      nlinarith
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 17 / 16 := by
    calc (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ (∏ z ∈ S, (1 + 1 / (z : ℚ))) * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 17 / 16 := hΛ
  -- the final inequality
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2' : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2'
    norm_num at this ⊢
    linarith
  have hB0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [b3, b7, b31, b127]
    positivity
  have hBval : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) ≤
      4 / 3 * (1 + 1 / 29) * (64 / 51) * (16 / 15) * (64 / 63) * (2048 / 2047) := by
    rw [b3, b7, b31, b127]
    linarith
  have hfinal : (2 : ℚ) ≤
      1025 / 1024 * (17 / 16 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) * ∏ x ∈ L, β x := hpress
      _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
          ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT hX0) hprodL
            (Finset.prod_nonneg fun x hx => (hβpos x (hLP hx)).le)
            (mul_nonneg (by norm_num) hX0)
      _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 1025 / 1024 * (17 / 16 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hB0) (by norm_num)
  have hnum : (1025 : ℚ) / 1024 * (17 / 16 *
      (4 / 3 * (1 + 1 / 29) * (64 / 51) * (16 / 15) * (64 / 63) * (2048 / 2047))) < 2 := by
    norm_num
  linarith


-- The distinguished prime is below 29.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q < 29, q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      ¬ q ∣ 2^padicValNat 2 n+1 ∧
      (∃ c ∈ S, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2^padicValNat 2 n+1) ∧
      (∃ p ∈ S, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ¬ q ∣ n.factorization p ∧ (∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1) ∧
        ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- The distinguished prime is at least 29 and the core is outside the band proved here.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 17 / 16) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ≥ 29, q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      ¬ q ∣ 2^padicValNat 2 n+1 ∧
      (∃ c ∈ S, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2^padicValNat 2 n+1) ∧
      (∃ p ∈ S, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ¬ q ∣ n.factorization p ∧ (∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1) ∧
        ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max (max A1 A2) 9, ?_⟩
  intro n hn S hS hcard hnadm h3 hev hq hsup
  obtain ⟨q, hqfacts⟩ := hq
  by_cases hq29 : 29 ≤ q
  · by_cases hreg : (∀ z ∈ S, S.card + 3 ≤ z) ∧
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 17 / 16
    · obtain ⟨hqp, hq3, -, -, huniq, -, -, -, -, -, -, -, -, hsup'⟩ := hqfacts
      obtain ⟨p, hpS, -, -, -, -, -, hsrc⟩ := hsup'
      have hqsrc : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → ¬ q ∣ 1 + r ^ n.factorization r :=
        fun r hr _ hrS => hsrc r hr (fun hrp => hrS (hrp ▸ hpS))
      exact (band_root_bound hn hS hreg.1 hreg.2 h3 hq29 hqp hq3 huniq hqsrc).trans
        (le_max_right _ _)
    · exact (hA2 n hn S hS hcard hnadm hreg h3 hev ⟨q, hq29, hqfacts⟩ hsup).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))
  · exact (hA1 n hn S hS hcard hnadm h3 hev ⟨q, Nat.lt_of_not_ge hq29, hqfacts⟩ hsup).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H2_R1
