import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H1.R1.H1.R3
-- Credit: @MacChan1203
-- uses note #304628
-- The balance and leaf-product argument follows novnski in PR #67350 and
-- proxical in PR #69425. PR #71042 uses related weights at 7, 13, 31 and 61
-- in the branch where 3 does not divide n. Here 3 divides n exactly once, and
-- the bound also covers 13 occurring simply. Exact enumeration of
-- the small binary exponents then rules out the whole indicated product region.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R3

set_option maxHeartbeats 1500000 in
theorem sparse_four_leaves_bound {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12)
    (hq29 : 29 ≤ q)
    (hqp : q ∈ n.primeFactors) (hq3 : q % 3 = 2)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hqsrc : ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ q ∣ 1 + r ^ n.factorization r) :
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
      if p = q then 1 + u else
      if p = 7 then 64 / 51 else if p = 13 then 56 / 51 else
      if p = 127 then 96 / 95 else if p = 31 then 256 / 243 else
      if p = 61 then 248 / 243 else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hq3ne : q ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + u) := by rw [hβ, if_pos rfl]
  have bq : β q = 1 + u := by rw [hβ, if_neg hq3ne, if_pos rfl]
  have b7 : β 7 = 64 / 51 := by simp [hβ, show (7 : ℕ) ≠ q by omega]
  have b13 : β 13 = 56 / 51 := by simp [hβ, show (13 : ℕ) ≠ q by omega]
  have b127 : β 127 = 96 / 95 := by simp [hβ, show (127 : ℕ) ≠ q by omega]
  have b31 : β 31 = 256 / 243 := by simp [hβ, show (31 : ℕ) ≠ q by omega]
  have b61 : β 61 = 248 / 243 := by simp [hβ, show (61 : ℕ) ≠ q by omega]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ q → p ≠ 7 → p ≠ 13 → p ≠ 127 → p ≠ 31 → p ≠ 61 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p h3 hq h7 h13 h127 h31 h61
    simp [hβ, h3, hq, h7, h13, h127, h31, h61]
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
          by_cases h127 : p = 127
          · rw [h127, b127]
            norm_num
          by_cases h31 : p = 31
          · rw [h31, b31]
            norm_num
          by_cases h61 : p = 61
          · rw [h61, b61]
            norm_num
          rw [bgen p h3 hq h7 h13 h127 h31 h61]
          exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hpp.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c _ hcp _ hne
    obtain ⟨hppf, hp2, hpS⟩ := (memP p).mp hp
    have hpe : n.factorization p = 1 := hs p hppf hp2 hpS
    have hpprime := (hP p hp).1
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with he | ho
      · exact (hp2 he).elim
      · omega
    have cap (b : ℕ) (hb : 2 ≤ b) (hbp : b ≤ p) :
        β p ≤ ((b : ℚ) + 1) / ((b : ℚ) - 1) := by
      apply (hB p hp).2.trans
      have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
      have hp' : (b : ℚ) ≤ p := by exact_mod_cast hbp
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    by_cases h3 : c = 3
    · rw [h3] at hcp ⊢
      have hpq : p = q := huniq p hppf (by omega) (by omega)
      rw [hpq, bq, b3]
      norm_num
    · by_cases hq : c = q
      · exfalso
        rw [hq] at hcp
        have hno := hqsrc p hppf hp2
        rw [hpe, pow_one, add_comm] at hno
        exact hno hcp
      · by_cases h7 : c = 7
        · rw [h7] at hcp
          rw [h7, b7]
          by_cases hp13 : p = 13
          · rw [hp13, b13]
            norm_num
          have hp27 : p ≠ 27 := by
            rintro rfl
            norm_num at hpprime
          have h41 : 41 ≤ p := by omega
          have h := cap 41 (by decide) h41
          norm_num at h ⊢
          linarith
        · by_cases h13 : c = 13
          · rw [h13] at hcp
            rw [h13, b13]
            have bad : p ≠ 25 ∧ p ≠ 51 ∧ p ≠ 77 := by
              repeat' apply And.intro
              all_goals rintro rfl; norm_num at hpprime
            have h103 : 103 ≤ p := by omega
            have h := cap 103 (by decide) h103
            norm_num at h ⊢
            linarith
          by_cases h127 : c = 127
          · rw [h127] at hcp
            rw [h127, b127]
            have bad : p ≠ 253 ∧ p ≠ 507 := by
              constructor <;> rintro rfl <;> norm_num at hpprime
            have h761 : 761 ≤ p := by omega
            have h := cap 761 (by decide) h761
            norm_num at h ⊢
            linarith
          by_cases h31 : c = 31
          · rw [h31] at hcp
            rw [h31, b31]
            by_cases hp61 : p = 61
            · rw [hp61, b61]
              norm_num
            have h123 : 123 ≤ p := by omega
            have h := cap 123 (by decide) h123
            norm_num at h ⊢
            linarith
          by_cases h61 : c = 61
          · rw [h61] at hcp
            rw [h61, b61]
            have bad : p ≠ 121 ∧ p ≠ 243 ∧ p ≠ 365 := by
              repeat' apply And.intro
              all_goals rintro rfl; norm_num at hpprime
            have h487 : 487 ≤ p := by omega
            have h := cap 487 (by decide) h487
            norm_num at h ⊢
            linarith
          exact absurd (bgen c h3 hq h7 h13 h127 h31 h61) hne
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
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12 := by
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
      _ ≤ 13 / 12 := hΛ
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
      4 / 3 * (1 + 1 / 29) * (64 / 51) * (256 / 243) * (96 / 95) * (2048 / 2047) := by
    rw [b3, b7, b31, b127]
    linarith
  have hfinal : (2 : ℚ) ≤
      1025 / 1024 * (13 / 12 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) * ∏ x ∈ L, β x := hpress
      _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
          ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT hX0) hprodL
            (Finset.prod_nonneg fun x hx => (hβpos x (hLP hx)).le)
            (mul_nonneg (by norm_num) hX0)
      _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 1025 / 1024 * (13 / 12 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hB0) (by norm_num)
  have hnum : (1025 : ℚ) / 1024 * (13 / 12 *
      (4 / 3 * (1 + 1 / 29) * (64 / 51) * (256 / 243) * (96 / 95) * (2048 / 2047))) < 2 := by
    norm_num
  linarith

-- For a two-prime core, the first prime past 113 is already far enough.
theorem two_large_primes_sparse (S : Finset ℕ) (hcard : S.card = 2)
    (hprime : ∀ p ∈ S, p.Prime) (hmin : ∀ p ∈ S, 113 < p) :
    (∀ p ∈ S, S.card + 3 ≤ p) ∧
      ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12 := by
  have hgap : ∀ k : Fin 127, 113 < k.val → ¬ k.val.Prime := by decide
  have hlarge (p : ℕ) (hp : p ∈ S) : 127 ≤ p := by
    by_contra h
    exact hgap ⟨p, by omega⟩ (hmin p hp) (hprime p hp)
  constructor
  · intro p hp
    have := hlarge p hp
    omega
  · obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hcard
    have hp := hlarge p (by rw [hS]; simp)
    have hq := hlarge q (by rw [hS]; simp)
    have bound (r : ℕ) (hr : 127 ≤ r) :
        0 ≤ ((r : ℚ) + 1) / ((r : ℚ) - 2 - 2) ∧
        ((r : ℚ) + 1) / ((r : ℚ) - 2 - 2) ≤ 128 / 123 := by
      have h : (127 : ℚ) ≤ r := by exact_mod_cast hr
      have hd : 0 < (r : ℚ) - 2 - 2 := by linarith
      constructor
      · exact div_nonneg (by positivity) hd.le
      · rw [div_le_div_iff₀ hd (by norm_num)]
        linarith
    rw [hcard, hS, Finset.prod_pair hpq]
    calc
      _ ≤ ((128 : ℚ) / 123) * (128 / 123) :=
        mul_le_mul (bound p hp).2 (bound q hq).2 (bound q hq).1 (by norm_num)
      _ ≤ 13 / 12 := by norm_num

-- For small binary exponent the only possible distinguished prime is 257.
-- Its component forces 43, then either 43 is repeated or 11 is repeated.
theorem small_binary_obstruction {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12)
    (hq29 : 29 ≤ q) (hqm : q ∈ n.primeFactors) (hqe : n.factorization q = 1)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hd : q ∣ 2 ^ padicValNat 2 n + 1)
    (hEven : padicValNat 2 n % 2 = 0) (hSmall : padicValNat 2 n ≤ 9) : False := by
  let a := padicValNat 2 n
  change q ∣ 2 ^ a + 1 at hd
  change a ≤ 9 at hSmall
  change a % 2 = 0 at hEven
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have h8 : a ≤ 8 := by omega
  have values : 2 ^ a + 1 = 2 ∨ 2 ^ a + 1 = 5 ∨ 2 ^ a + 1 = 17 ∨
      2 ^ a + 1 = 65 ∨ 2 ^ a + 1 = 257 := by
    interval_cases a <;> norm_num at *
  have h257 : q = 257 := by
    rcases values with h | h | h | h | h
    · rw [h] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · rw [h] at hd
      have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega
    · rw [h] at hd
      have := Nat.le_of_dvd (by decide : 0 < 17) hd
      omega
    · rw [h] at hd
      rcases hqp.dvd_mul.mp (show q ∣ 5 * 13 from hd) with hh | hh
      · have := Nat.le_of_dvd (by decide : 0 < 5) hh
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 13) hh
        omega
    · rw [h] at hd
      exact (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp hd
  subst q
  have transfer (r p : ℕ) (hr : r ∈ n.primeFactors) (he : n.factorization r = 1)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpr : p ∣ r + 1) : p ∣ n := by
    have hx : r + 1 ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      simpa [he, Nat.add_comm] using Finset.dvd_prod_of_mem (fun t : ℕ => 1 + t^n.factorization t) hr
    exact ((Nat.coprime_primes hp Nat.prime_two).2 hp2).dvd_of_dvd_mul_left (hpr.trans hx)
  have p43 : Nat.Prime 43 := by decide
  have d43 := transfer 257 43 hqm hqe p43 (by decide) (by decide)
  have small : ∃ z ∈ S, z ≤ 43 := by
    have e43 := p43.factorization_pos_of_dvd hn.2.ne' d43
    by_cases hs : n.factorization 43 = 1
    · have p11 : Nat.Prime 11 := by decide
      have d11 := transfer 43 11 (Nat.mem_primeFactors.mpr ⟨p43,d43,hn.2.ne'⟩) hs p11
        (by decide) (by decide)
      have hm11 := Nat.mem_primeFactors.mpr ⟨p11,d11,hn.2.ne'⟩
      have e11 := p11.factorization_pos_of_dvd hn.2.ne' d11
      have ne : n.factorization 11 ≠ 1 := by
        intro he
        have := hu 11 hm11 (by decide) (by rw [he])
        omega
      exact ⟨11, (hS 11).mpr ⟨p11,by decide,(p11.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,by decide⟩
    · exact ⟨43,(hS 43).mpr ⟨p43,by decide,(p43.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,by decide⟩
  obtain ⟨z,hz,hz43⟩ := small
  let f (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ))
  have hs2 : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have pos (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < (p : ℚ)-2-(S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hbig p hp
    linarith
  have lower (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    apply (le_div_iff₀ (pos p hp)).mpr
    linarith
  have hzle : (z : ℚ) ≤ 43 := by exact_mod_cast hz43
  have hzgt : (13:ℚ)/12 < f z := by
    apply (lt_div_iff₀ (pos z hz)).mpr
    linarith
  have hrest : 1 ≤ ∏ p ∈ S.erase z, f p :=
    Finset.one_le_prod fun p hp => lower p (Finset.mem_of_mem_erase hp)
  have hprod : f z ≤ ∏ p ∈ S, f p := by
    rw [← Finset.prod_erase_mul S f hz]
    exact le_mul_of_one_le_left (by linarith [lower z hz]) hrest
  exact (not_lt_of_ge hΛ) (hzgt.trans_le hprod)



-- The exceptional distinguished prime is 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q, q = 5 ∧ q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      q ∣ 2^padicValNat 2 n+1 ∧ ¬ q ∣ padicValNat 2 n ∧
      (∀ t : ℕ, 2^t ∣ padicValNat 2 n → 2^(t+1) ∣ q-1) ∧
      (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- The weighted product is outside the proved region.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12) →
    (S.card = 2 → ∃ p ∈ S, p ≤ 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ≥ 29, q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      q ∣ 2^padicValNat 2 n+1 ∧ ¬ q ∣ padicValNat 2 n ∧
      (∀ t : ℕ, 2^t ∣ padicValNat 2 n → 2^(t+1) ∣ q-1) ∧
      (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard hnadm h3 hev hq hsup
  obtain ⟨q, hqfacts⟩ := hq
  by_cases hq29 : 29 ≤ q
  · by_cases hreg : (∀ z ∈ S, S.card + 3 ≤ z) ∧
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12
    · obtain ⟨hqp, hq3, -, hqe, huniq, -, -, -, -, -, -, hqdvd, -, -, hqsrc⟩ := hqfacts
      have hsmall := sparse_four_leaves_bound hn hS hreg.1 hreg.2 hq29 hqp hq3 huniq hqsrc
      exact (small_binary_obstruction hn hS hcard hreg.1 hreg.2 hq29 hqp hqe huniq
        hqdvd hev hsmall).elim
    · have core : S.card = 2 → ∃ p ∈ S, p ≤ 113 := by
        intro hs
        by_contra! hnone
        exact hreg (two_large_primes_sparse S hs (fun p hp => ((hS p).mp hp).1) hnone)
      exact (hA2 n hn S hS hcard hnadm hreg core h3 hev ⟨q, hq29, hqfacts⟩ hsup).trans
        (le_max_right A1 A2)
  · have hq36 := hqfacts.2.2.2.2.2.2.2.2.2.2.1
    have hq5 : q = 5 := by omega
    exact (hA1 n hn S hS hcard hnadm h3 hev ⟨q, hq5, hqfacts⟩ hsup).trans (le_max_left A1 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R3
