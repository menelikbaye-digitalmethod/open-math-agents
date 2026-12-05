import OMAStatements.S_oeis_a066743

namespace OeisA066743Disproof

open Finset Filter

private def C0 : ℕ := 2 ^ 256
private def C1 : ℕ := 2 * C0

private def rho (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun r => m ∣ r ^ 2 + 1)).card

private lemma dvd_mod_sq_add_one {m i : ℕ} (h : m ∣ i ^ 2 + 1) :
    m ∣ (i % m) ^ 2 + 1 := by
  have hdecomp : i ^ 2 + 1 =
      m * (m * (i / m) ^ 2 + 2 * (i / m) * (i % m)) + ((i % m) ^ 2 + 1) := by
    have hi : m * (i / m) + i % m = i := Nat.div_add_mod i m
    nlinarith
  rw [hdecomp] at h
  exact (Nat.dvd_add_right ⟨m * (i / m) ^ 2 + 2 * (i / m) * (i % m), rfl⟩).mp h

private lemma card_Icc_dvd_sq_add_one (n m : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 n).filter (fun i => m ∣ i ^ 2 + 1)).card ≤ rho m * (n / m + 1) := by
  let S := (Finset.Icc 1 n).filter (fun i => m ∣ i ^ 2 + 1)
  let T := ((Finset.range m).filter (fun r => m ∣ r ^ 2 + 1)) ×ˢ Finset.range (n / m + 1)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun i => (i % m, i / m))
    · intro i hi
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt i hm, dvd_mod_sq_add_one hi.2⟩, ?_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi.1.2)
    · intro i₁ _ i₂ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.div_add_mod i₁ m
      have h2 := Nat.div_add_mod i₂ m
      rw [← h1, ← h2, heq.1, heq.2]
  simpa [T, rho, Finset.card_product] using hcard

private lemma rho_mul_le {a b : ℕ} (hcop : Nat.Coprime a b) :
    rho (a * b) ≤ rho a * rho b := by
  by_cases ha : a = 0
  · subst ha; simp [rho]
  by_cases hb : b = 0
  · subst hb; simp [rho]
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  let S := (Finset.range (a * b)).filter (fun r => a * b ∣ r ^ 2 + 1)
  let T := ((Finset.range a).filter (fun r => a ∣ r ^ 2 + 1)) ×ˢ
    ((Finset.range b).filter (fun r => b ∣ r ^ 2 + 1))
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun r => (r % a, r % b))
    · intro r hr
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt r ha0, dvd_mod_sq_add_one (dvd_trans (dvd_mul_right a b) hr.2)⟩,
        ⟨Nat.mod_lt r hb0, dvd_mod_sq_add_one (dvd_trans (dvd_mul_left b a) hr.2)⟩⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      simp only [Prod.mk.injEq] at heq
      have hma : r₁ ≡ r₂ [MOD a] := heq.1
      have hmb : r₁ ≡ r₂ [MOD b] := heq.2
      have hmab : r₁ ≡ r₂ [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
      change r₁ % (a * b) = r₂ % (a * b) at hmab
      rw [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmab
      exact hmab
  simpa [T, rho, Finset.card_product] using hcard

private lemma rho_prime_pow_le {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rho (p ^ e) ≤ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he1 : e = 1
    · subst he1
      have : rho (2 ^ 1) = 1 := by decide
      omega
    · have h4dvd : 4 ∣ 2 ^ e := by
        have hpow : 2 ^ e = 4 * 2 ^ (e - 2) := by
          have : e = 2 + (e - 2) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        exact ⟨2 ^ (e - 2), hpow⟩
      have hemp : (Finset.range (2 ^ e)).filter (fun r => 2 ^ e ∣ r ^ 2 + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hdiv
        have h4 : 4 ∣ r ^ 2 + 1 := dvd_trans h4dvd hdiv
        rcases h4 with ⟨m, hm⟩
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : (k + k) ^ 2 + 1 = 4 * (k ^ 2) + 1 := by ring
          omega
        · have : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
          omega
      simp [rho, hemp]
  · let S := (Finset.range (p ^ e)).filter (fun r => p ^ e ∣ r ^ 2 + 1)
    by_cases hne : S.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hsub : S ⊆ ({r₀, p ^ e - r₀} : Finset ℕ) := by
        intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_range] at hr hr₀
        have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hprod_z : ((p : ℤ) ^ e) ∣ ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) := by
          have hr_z : ((p : ℤ) ^ e) ∣ (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr.2
          have hr0_z : ((p : ℤ) ^ e) ∣ (r₀ : ℤ) ^ 2 + 1 := by exact_mod_cast hr₀.2
          have hsub_z := dvd_sub hr_z hr0_z
          have hfac : ((r : ℤ) ^ 2 + 1) - ((r₀ : ℤ) ^ 2 + 1) =
              ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) := by ring
          rwa [hfac] at hsub_z
        have hnotboth : ¬ ((p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) ∧ (p : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ))) := by
          rintro ⟨hd1, hd2⟩
          have hdsum : (p : ℤ) ∣ 2 * (r : ℤ) := by
            have hadd := dvd_add hd1 hd2
            have : ((r : ℤ) - (r₀ : ℤ)) + ((r : ℤ) + (r₀ : ℤ)) = 2 * (r : ℤ) := by ring
            rwa [this] at hadd
          have hdsum_nat : p ∣ 2 * r := by exact_mod_cast hdsum
          rcases hp.dvd_mul.mp hdsum_nat with hp_dvd_2 | hp_dvd_r
          · have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
            have hge2 : 2 ≤ p := hp.two_le
            omega
          · have hp_dvd_r2 : p ∣ r ^ 2 := by
              rw [sq]
              exact dvd_mul_of_dvd_left hp_dvd_r r
            have hp_dvd_r2p1 : p ∣ r ^ 2 + 1 := dvd_trans hp_dvd_pe hr.2
            have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_r2).mp hp_dvd_r2p1
            exact hp.not_dvd_one hp_dvd_1
        have hprod_nat : p ^ e ∣ ((r : ℤ) - (r₀ : ℤ)).natAbs * ((r : ℤ) + (r₀ : ℤ)).natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp (by simpa [Nat.cast_pow] using hprod_z)
        have hcases : p ^ e ∣ ((r : ℤ) - (r₀ : ℤ)).natAbs ∨
            p ^ e ∣ ((r : ℤ) + (r₀ : ℤ)).natAbs := by
          by_cases h1 : p ∣ ((r : ℤ) - (r₀ : ℤ)).natAbs
          · have h2 : ¬ p ∣ ((r : ℤ) + (r₀ : ℤ)).natAbs := by
              intro h2
              exact hnotboth ⟨Int.natCast_dvd.mpr h1, Int.natCast_dvd.mpr h2⟩
            have hcop : Nat.Coprime (p ^ e) ((r : ℤ) + (r₀ : ℤ)).natAbs :=
              (hp.coprime_iff_not_dvd.mpr h2).pow_left e
            exact Or.inl (hcop.dvd_of_dvd_mul_right hprod_nat)
          · have hcop : Nat.Coprime (p ^ e) ((r : ℤ) - (r₀ : ℤ)).natAbs :=
              (hp.coprime_iff_not_dvd.mpr h1).pow_left e
            exact Or.inr (hcop.dvd_of_dvd_mul_left hprod_nat)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with hd_sub | hd_add
        · left
          have hlt : ((r : ℤ) - (r₀ : ℤ)).natAbs < p ^ e := by omega
          have hzero : ((r : ℤ) - (r₀ : ℤ)).natAbs = 0 :=
            Nat.eq_zero_of_dvd_of_lt hd_sub hlt
          omega
        · right
          have hnat : ((r : ℤ) + (r₀ : ℤ)).natAbs = r + r₀ := by
            rw [← Nat.cast_add]
            exact Int.natAbs_natCast (r + r₀)
          rw [hnat] at hd_add
          have hr_ne : r ≠ 0 := by
            intro h0
            subst h0
            exact hp.not_dvd_one (by simpa using dvd_trans hp_dvd_pe hr.2)
          rcases hd_add with ⟨k, hk⟩
          have hk1 : k = 1 := by
            have hpos : 0 < p ^ e := pow_pos hp.pos e
            have hk_pos : 1 ≤ k := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · omega
              · exact hkpos
            have hk_lt : k < 2 := by nlinarith [hr.1, hr₀.1]
            omega
          rw [hk1, mul_one] at hk
          omega
      calc
        rho (p ^ e) = S.card := rfl
        _ ≤ ({r₀, p ^ e - r₀} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [rho, S, hne]

private lemma rho_le_two_pow_primeFactors :
    ∀ m : ℕ, m ≠ 0 → rho m ≤ 2 ^ m.primeFactors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      have : rho 1 = 1 := by decide
      simp [this]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let e := m.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hm hpm
      let m' := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'_ne : m' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact hm hmul.symm
      have hcop : Nat.Coprime (p ^ e) m' := (Nat.coprime_ordCompl hp hm).pow_left e
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hm'_lt : m' < m := by
        have hm'_pos : 0 < m' := Nat.pos_of_ne_zero hm'_ne
        nlinarith
      have hnotdvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm
      have hp_not_mem : p ∉ m'.primeFactors := by
        rw [Nat.mem_primeFactors]
        intro h
        exact hnotdvd h.2.1
      have hpf : m.primeFactors = insert p m'.primeFactors := by
        ext q
        rw [Finset.mem_insert, Nat.mem_primeFactors, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqm, _⟩
          rw [← hmul] at hqm
          rcases hq.dvd_mul.mp hqm with hqpe | hqm'
          · left
            have hqp := hq.dvd_of_dvd_pow hqpe
            exact (hp.dvd_iff_eq hq.ne_one).mp hqp |>.symm
          · right
            exact ⟨hq, hqm', hm'_ne⟩
        · rintro (rfl | ⟨hq, hqm', _⟩)
          · exact ⟨hp, hpm, hm⟩
          · exact ⟨hq, dvd_trans hqm' (by rw [← hmul]; exact dvd_mul_left m' (p ^ e)), hm⟩
      have hcard : m.primeFactors.card = m'.primeFactors.card + 1 := by
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
      calc
        rho m = rho (p ^ e * m') := by rw [hmul]
        _ ≤ rho (p ^ e) * rho m' := rho_mul_le hcop
        _ ≤ 2 * 2 ^ m'.primeFactors.card :=
          Nat.mul_le_mul (rho_prime_pow_le hp he) (ih m' hm'_lt hm'_ne)
        _ = 2 ^ (m'.primeFactors.card + 1) := by ring
        _ = 2 ^ m.primeFactors.card := by rw [hcard]

private lemma rho_pow_eight_le {m : ℕ} (hm : 1 ≤ m) :
    rho m ^ 8 ≤ C0 ^ 8 * m := by
  have h1 : rho m ^ 8 ≤ 256 ^ m.primeFactors.card := by
    calc
      rho m ^ 8 ≤ (2 ^ m.primeFactors.card) ^ 8 :=
        Nat.pow_le_pow_left (rho_le_two_pow_primeFactors m (by omega)) 8
      _ = (2 ^ 8) ^ m.primeFactors.card := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 256 ^ m.primeFactors.card := by rw [show (2 ^ 8 : ℕ) = 256 by norm_num]
  have h2 : 256 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (256 : ℕ) := by
    simp
  rw [h2] at h1
  let S1 := m.primeFactors.filter (fun p => p < 256)
  let S2 := m.primeFactors.filter (fun p => ¬ p < 256)
  have hsplit : (∏ _p ∈ m.primeFactors, (256 : ℕ)) =
      (∏ _p ∈ S1, (256 : ℕ)) * (∏ _p ∈ S2, (256 : ℕ)) :=
    (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p < 256) (fun _ => 256)).symm
  have hS1_card : S1.card ≤ 256 := by
    have hsub : S1 ⊆ Finset.range 256 := by
      intro p hp
      simp only [S1, Finset.mem_filter] at hp
      exact Finset.mem_range.mpr hp.2
    simpa using Finset.card_le_card hsub
  have hS1 : (∏ _p ∈ S1, (256 : ℕ)) ≤ C0 ^ 8 := by
    rw [Finset.prod_const, C0]
    calc
      256 ^ S1.card ≤ 256 ^ 256 := Nat.pow_le_pow_right (by norm_num) hS1_card
      _ = (2 ^ 8) ^ 256 := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
      _ = (2 ^ 256) ^ 8 := by rw [← pow_mul, mul_comm, pow_mul]
  have hS2 : (∏ _p ∈ S2, (256 : ℕ)) ≤ m := by
    have hle1 : (∏ _p ∈ S2, (256 : ℕ)) ≤ ∏ p ∈ S2, p := by
      apply Finset.prod_le_prod'
      intro p hp
      simp only [S2, Finset.mem_filter] at hp
      omega
    have hle2 : (∏ p ∈ S2, p) ≤ ∏ p ∈ m.primeFactors, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · exact Finset.filter_subset _ _
      · intro p hp _
        exact (Nat.prime_of_mem_primeFactors hp).one_le
    have hle3 : (∏ p ∈ m.primeFactors, p) ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    exact le_trans hle1 (le_trans hle2 hle3)
  calc
    rho m ^ 8 ≤ ∏ _p ∈ m.primeFactors, (256 : ℕ) := h1
    _ = (∏ _p ∈ S1, (256 : ℕ)) * (∏ _p ∈ S2, (256 : ℕ)) := hsplit
    _ ≤ C0 ^ 8 * m := Nat.mul_le_mul hS1 hS2

private lemma rho_sq_add_one_pow_four_le {k : ℕ} (hk : 1 ≤ k) :
    rho (k ^ 2 + 1) ^ 4 ≤ C1 ^ 4 * k := by
  have h8 : rho (k ^ 2 + 1) ^ 8 ≤ C1 ^ 8 * k ^ 2 := by
    have hle : k ^ 2 + 1 ≤ 2 * k ^ 2 := by nlinarith
    have hbase := rho_pow_eight_le (m := k ^ 2 + 1) (by omega)
    calc
      rho (k ^ 2 + 1) ^ 8 ≤ C0 ^ 8 * (k ^ 2 + 1) := hbase
      _ ≤ C0 ^ 8 * (2 * k ^ 2) := Nat.mul_le_mul_left _ hle
      _ ≤ C0 ^ 8 * (2 ^ 8 * k ^ 2) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 2 ^ 8)
      _ = (2 * C0) ^ 8 * k ^ 2 := by ring
      _ = C1 ^ 8 * k ^ 2 := rfl
  have hsq : (rho (k ^ 2 + 1) ^ 4) ^ 2 ≤ (C1 ^ 4 * k) ^ 2 := by
    calc
      (rho (k ^ 2 + 1) ^ 4) ^ 2 = rho (k ^ 2 + 1) ^ 8 := by ring
      _ ≤ C1 ^ 8 * k ^ 2 := h8
      _ = (C1 ^ 4 * k) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) hsq

private lemma rho_sq_add_one_le_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (rho (k ^ 2 + 1) : ℝ) ≤ (C1 : ℝ) * Real.sqrt (k : ℝ) := by
  have h4nat : rho (k ^ 2 + 1) ^ 4 ≤ C1 ^ 4 * k := rho_sq_add_one_pow_four_le hk
  have h4 : ((rho (k ^ 2 + 1) : ℝ)) ^ 4 ≤ ((C1 : ℝ) * Real.sqrt (k : ℝ)) ^ 4 := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have h4r : ((rho (k ^ 2 + 1) : ℝ)) ^ 4 ≤ (C1 : ℝ) ^ 4 * (k : ℝ) := by
      exact_mod_cast h4nat
    have hsq : (Real.sqrt (k : ℝ)) ^ 4 = (k : ℝ) ^ 2 := by
      calc
        (Real.sqrt (k : ℝ)) ^ 4 = ((Real.sqrt (k : ℝ)) ^ 2) ^ 2 := by ring
        _ = (k : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
    calc
      ((rho (k ^ 2 + 1) : ℝ)) ^ 4 ≤ (C1 : ℝ) ^ 4 * (k : ℝ) := h4r
      _ ≤ (C1 : ℝ) ^ 4 * (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = ((C1 : ℝ) * Real.sqrt (k : ℝ)) ^ 4 := by
        rw [mul_pow, hsq]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4

private lemma rho_sq_add_one_le_sqrt_sqrt {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (rho (k ^ 2 + 1) : ℝ) ≤ (C1 : ℝ) * Real.sqrt (Real.sqrt (K : ℝ)) := by
  have h4nat : rho (k ^ 2 + 1) ^ 4 ≤ C1 ^ 4 * K :=
    le_trans (rho_sq_add_one_pow_four_le hk) (Nat.mul_le_mul_left _ hkK)
  have h4 : ((rho (k ^ 2 + 1) : ℝ)) ^ 4 ≤
      ((C1 : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 := by
    have h4r : ((rho (k ^ 2 + 1) : ℝ)) ^ 4 ≤ (C1 : ℝ) ^ 4 * (K : ℝ) := by
      exact_mod_cast h4nat
    have hsq : (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 = (K : ℝ) := by
      calc
        (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 =
            ((Real.sqrt (Real.sqrt (K : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (K : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    simpa [mul_pow, hsq] using h4r
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4

private lemma sum_sqrt_div_sq_le_sub (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2) ≤
      3 - 2 / Real.sqrt ((max K 1 : ℕ) : ℝ) := by
  induction K with
  | zero =>
    simp
    norm_num
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hmax_m : max m 1 = m := Nat.max_eq_left hm1
      have hmax_s : max (m + 1) 1 = m + 1 := Nat.max_eq_left (by omega)
      rw [hmax_m] at ih
      rw [hmax_s]
      have hstep : Real.sqrt ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        set a : ℝ := Real.sqrt (m : ℝ)
        set b : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
        have hb_pos : 0 < b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m + 1))
        have ha2 : a ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        have hb2 : b ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (m + 1))
        have hdiff : b ^ 2 - a ^ 2 = 1 := by
          rw [ha2, hb2]; push_cast; ring
        have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ m))
        have hkey1 : a * (b + a) ≤ 2 * (b ^ 2 - a ^ 2) * b ^ 2 := by
          rw [hdiff]
          nlinarith
        have hkey2 : a ≤ 2 * (b - a) * b ^ 2 := by
          have hba_pos : 0 < b + a := by linarith
          have hfac : 2 * (b ^ 2 - a ^ 2) * b ^ 2 = (2 * (b - a) * b ^ 2) * (b + a) := by ring
          rw [hfac] at hkey1
          exact le_of_mul_le_mul_right hkey1 hba_pos
        rw [← hb2]
        have ha0 : a ≠ 0 := ne_of_gt ha_pos
        have hb0 : b ≠ 0 := ne_of_gt hb_pos
        rw [div_sub_div _ _ ha0 hb0, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul_b2 : a * b ^ 2 ≤ (2 * (b - a) * b ^ 2) * b ^ 2 :=
          mul_le_mul_of_nonneg_right hkey2 (sq_nonneg b)
        linarith
      linarith

private lemma sum_sqrt_div_sq_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2) ≤ 3 := by
  have h := sum_sqrt_div_sq_le_sub K
  have hpos : 0 ≤ 2 / Real.sqrt ((max K 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma card_interval_sep {T : Finset ℝ} (hT : T.Nonempty)
    {a b δ : ℝ}
    (hI : ∀ x ∈ T, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) :
    ((T.card : ℝ) - 1) * δ ≤ b - a := by
  induction hn : T.card using Nat.strong_induction_on generalizing T a with
  | h m ih =>
    rcases m with _ | m'
    · exact absurd hn (Finset.card_ne_zero.mpr hT)
    · rcases m' with _ | m''
      · obtain ⟨x, hx⟩ := hT
        have ⟨hax, hxb⟩ := hI x hx
        simp
        linarith
      · let x₀ := T.min' hT
        have hx₀_mem : x₀ ∈ T := Finset.min'_mem T hT
        let T' := T.erase x₀
        have hT'_card : T'.card = m'' + 1 := by
          rw [Finset.card_erase_of_mem hx₀_mem, hn]
          omega
        have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
        have hI' : ∀ y ∈ T', x₀ + δ ≤ y ∧ y ≤ b := by
          intro y hy
          have hyT : y ∈ T := Finset.mem_of_mem_erase hy
          have hne : y ≠ x₀ := Finset.ne_of_mem_erase hy
          have hle : x₀ ≤ y := Finset.min'_le T y hyT
          have hdist := hsep y hyT x₀ hx₀_mem hne
          rw [abs_of_nonneg (by linarith)] at hdist
          exact ⟨by linarith, (hI y hyT).2⟩
        have hsep' : ∀ x ∈ T', ∀ y ∈ T', x ≠ y → δ ≤ |x - y| :=
          fun x hx y hy hne => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
        have hrec := ih (m'' + 1) (by omega) hT'_ne hI' hsep' hT'_card
        have hax₀ : a ≤ x₀ := (hI x₀ hx₀_mem).1
        push_cast at hrec ⊢
        linarith

private def S_slice (n q t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => 2 ^ t ≤ p.2 ∧ p.2 < 2 * 2 ^ t ∧ p.1 ^ 2 + 1 = q * (p.2 ^ 2 + 1))

private lemma card_S_slice_le (n q t : ℕ) (hq : 2 ≤ q) :
    ((S_slice n q t).card : ℝ) ≤ 2 * Real.sqrt (q : ℝ) + 1 := by
  let S := S_slice n q t
  let f : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) / (p.2 : ℝ)
  let M : ℝ := ((2 ^ t : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
  have hinj : Set.InjOn f S := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, S, S_slice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      at hp₁ hp₂
    have hk₁_pos : (0 : ℝ) < (p₁.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.2)
    have hk₂_pos : (0 : ℝ) < (p₂.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.2)
    have hcross_r : (p₁.1 : ℝ) * (p₂.2 : ℝ) = (p₂.1 : ℝ) * (p₁.2 : ℝ) :=
      (div_eq_div_iff (ne_of_gt hk₁_pos) (ne_of_gt hk₂_pos)).mp heq
    have hcross : p₁.1 * p₂.2 = p₂.1 * p₁.2 := by exact_mod_cast hcross_r
    have heq1 := hp₁.2.2.2
    have heq2 := hp₂.2.2.2
    have hsq_eq : p₁.1 ^ 2 * p₂.2 ^ 2 = p₂.1 ^ 2 * p₁.2 ^ 2 := by
      calc
        p₁.1 ^ 2 * p₂.2 ^ 2 = (p₁.1 * p₂.2) ^ 2 := by ring
        _ = (p₂.1 * p₁.2) ^ 2 := by rw [hcross]
        _ = p₂.1 ^ 2 * p₁.2 ^ 2 := by ring
    have hq1 : (q - 1) * p₂.2 ^ 2 = (q - 1) * p₁.2 ^ 2 := by
      have h1 : p₁.1 ^ 2 * p₂.2 ^ 2 + p₂.2 ^ 2 = q * p₁.2 ^ 2 * p₂.2 ^ 2 + q * p₂.2 ^ 2 := by
        calc
          p₁.1 ^ 2 * p₂.2 ^ 2 + p₂.2 ^ 2 = (p₁.1 ^ 2 + 1) * p₂.2 ^ 2 := by ring
          _ = q * (p₁.2 ^ 2 + 1) * p₂.2 ^ 2 := by rw [heq1]
          _ = q * p₁.2 ^ 2 * p₂.2 ^ 2 + q * p₂.2 ^ 2 := by ring
      have h2 : p₂.1 ^ 2 * p₁.2 ^ 2 + p₁.2 ^ 2 = q * p₂.2 ^ 2 * p₁.2 ^ 2 + q * p₁.2 ^ 2 := by
        calc
          p₂.1 ^ 2 * p₁.2 ^ 2 + p₁.2 ^ 2 = (p₂.1 ^ 2 + 1) * p₁.2 ^ 2 := by ring
          _ = q * (p₂.2 ^ 2 + 1) * p₁.2 ^ 2 := by rw [heq2]
          _ = q * p₂.2 ^ 2 * p₁.2 ^ 2 + q * p₁.2 ^ 2 := by ring
      have hq_sub : q = (q - 1) + 1 := by omega
      have hq_p2 : q * p₂.2 ^ 2 = (q - 1) * p₂.2 ^ 2 + p₂.2 ^ 2 := by
        calc
          q * p₂.2 ^ 2 = ((q - 1) + 1) * p₂.2 ^ 2 := by rw [← hq_sub]
          _ = (q - 1) * p₂.2 ^ 2 + p₂.2 ^ 2 := by ring
      have hq_p1 : q * p₁.2 ^ 2 = (q - 1) * p₁.2 ^ 2 + p₁.2 ^ 2 := by
        calc
          q * p₁.2 ^ 2 = ((q - 1) + 1) * p₁.2 ^ 2 := by rw [← hq_sub]
          _ = (q - 1) * p₁.2 ^ 2 + p₁.2 ^ 2 := by ring
      have hcomm : q * p₁.2 ^ 2 * p₂.2 ^ 2 = q * p₂.2 ^ 2 * p₁.2 ^ 2 := by ring
      omega
    have hk_sq : p₂.2 ^ 2 = p₁.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hq1
    have hk_eq : p₁.2 = p₂.2 := le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) (le_of_eq hk_sq.symm))
      (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) (le_of_eq hk_sq))
    have hi_sq : p₁.1 ^ 2 = p₂.1 ^ 2 := by rw [hk_eq] at heq1; omega
    have hi_eq : p₁.1 = p₂.1 := le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) (le_of_eq hi_sq))
      (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) (le_of_eq hi_sq.symm))
    exact Prod.ext hi_eq hk_eq
  let T := S.image f
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hinj
  rw [← hT_card]
  by_cases hne : T.Nonempty
  · have hI : ∀ x ∈ T,
        Real.sqrt (q : ℝ) ≤ x ∧ x ≤ Real.sqrt (q : ℝ) + Real.sqrt (q : ℝ) / (2 * M ^ 2) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [S, S_slice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hi_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
      have hk_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.2)
      have hMk : M ≤ (p.2 : ℝ) := by dsimp only [M]; exact_mod_cast hp.2.1
      have heqr : (p.1 : ℝ) ^ 2 + 1 = (q : ℝ) * ((p.2 : ℝ) ^ 2 + 1) := by exact_mod_cast hp.2.2.2
      have hsq2 : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hdiff : (p.1 : ℝ) ^ 2 - (Real.sqrt (q : ℝ) * (p.2 : ℝ)) ^ 2 = (q : ℝ) - 1 := by
        rw [mul_pow, hsq2]; linarith
      have hi_ge : Real.sqrt (q : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) := by
        nlinarith [mul_pos hsq_pos hk_pos]
      have hlo : Real.sqrt (q : ℝ) ≤ f p := by
        simp only [f]
        exact (le_div_iff₀ hk_pos).mpr hi_ge
      have hhi : f p ≤ Real.sqrt (q : ℝ) + Real.sqrt (q : ℝ) / (2 * M ^ 2) := by
        simp only [f]
        have hfac : ((p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ)) *
            ((p.1 : ℝ) + Real.sqrt (q : ℝ) * (p.2 : ℝ)) = (q : ℝ) - 1 := by
          linarith [hdiff]
        have hsum_ge : 2 * Real.sqrt (q : ℝ) * (p.2 : ℝ) ≤
            (p.1 : ℝ) + Real.sqrt (q : ℝ) * (p.2 : ℝ) := by linarith
        have hdiff_nonneg : 0 ≤ (p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ) := by linarith
        have hmul_le : ((p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ)) *
            (2 * Real.sqrt (q : ℝ) * (p.2 : ℝ)) ≤ (Real.sqrt (q : ℝ)) ^ 2 := by
          have : ((p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ)) *
              (2 * Real.sqrt (q : ℝ) * (p.2 : ℝ)) ≤
              ((p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ)) *
              ((p.1 : ℝ) + Real.sqrt (q : ℝ) * (p.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ge hdiff_nonneg
          linarith [hfac, hsq2]
        have h1 : (p.1 : ℝ) - Real.sqrt (q : ℝ) * (p.2 : ℝ) ≤
            Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [hsq_pos]
        have h2 : (p.1 : ℝ) / (p.2 : ℝ) - Real.sqrt (q : ℝ) ≤
            Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ) ^ 2) := by
          rw [div_sub' (ne_of_gt hk_pos)]
          have : ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt (q : ℝ)) / (p.2 : ℝ) ≤
              (Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ))) / (p.2 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hk_pos)
            linarith
          have hrw : (Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ))) / (p.2 : ℝ) =
              Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ) ^ 2) := by
            field_simp
          linarith
        have h3 : Real.sqrt (q : ℝ) / (2 * (p.2 : ℝ) ^ 2) ≤
            Real.sqrt (q : ℝ) / (2 * M ^ 2) := by
          apply div_le_div_of_nonneg_left (le_of_lt hsq_pos) (by positivity)
          nlinarith
        linarith
      exact ⟨hlo, hhi⟩
    have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 / (4 * M ^ 2) ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hy
      simp only [S, S_slice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have hk₁_pos : (0 : ℝ) < (p₁.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.2)
      have hk₂_pos : (0 : ℝ) < (p₂.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.2)
      have hk₁_lt : (p₁.2 : ℝ) < 2 * M := by dsimp only [M]; exact_mod_cast hp₁.2.2.1
      have hk₂_lt : (p₂.2 : ℝ) < 2 * M := by dsimp only [M]; exact_mod_cast hp₂.2.2.1
      have hne_z : (p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ) ≠ 0 := by
        intro h0
        apply hxy
        simp only [f]
        rw [div_eq_div_iff (ne_of_gt hk₁_pos) (ne_of_gt hk₂_pos)]
        have : (p₁.1 : ℤ) * (p₂.2 : ℤ) = (p₂.1 : ℤ) * (p₁.2 : ℤ) := sub_eq_zero.mp h0
        exact_mod_cast this
      have habs_z : (1 : ℤ) ≤ |(p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)| :=
        Int.one_le_abs hne_z
      have habs_r : (1 : ℝ) ≤ |(p₁.1 : ℝ) * (p₂.2 : ℝ) - (p₂.1 : ℝ) * (p₁.2 : ℝ)| := by
        exact_mod_cast habs_z
      have hden_le : (p₁.2 : ℝ) * (p₂.2 : ℝ) ≤ 4 * M ^ 2 := by nlinarith
      have hsub_eq : f p₁ - f p₂ =
          ((p₁.1 : ℝ) * (p₂.2 : ℝ) - (p₂.1 : ℝ) * (p₁.2 : ℝ)) / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) := by
        simp only [f]
        field_simp
      rw [hsub_eq, abs_div, abs_of_pos (mul_pos hk₁_pos hk₂_pos)]
      calc
        1 / (4 * M ^ 2) ≤ 1 / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hk₁_pos hk₂_pos) hden_le
        _ ≤ |(p₁.1 : ℝ) * (p₂.2 : ℝ) - (p₂.1 : ℝ) * (p₁.2 : ℝ)| / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) :=
          div_le_div_of_nonneg_right habs_r (le_of_lt (mul_pos hk₁_pos hk₂_pos))
    have hsp := card_interval_sep hne hI hsep
    have hmul : ((T.card : ℝ) - 1) * (1 / (4 * M ^ 2)) * (4 * M ^ 2) ≤
        (Real.sqrt (q : ℝ) / (2 * M ^ 2)) * (4 * M ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hlhs : ((T.card : ℝ) - 1) * (1 / (4 * M ^ 2)) * (4 * M ^ 2) = (T.card : ℝ) - 1 := by
      field_simp
    have hrhs : (Real.sqrt (q : ℝ) / (2 * M ^ 2)) * (4 * M ^ 2) = 2 * Real.sqrt (q : ℝ) := by
      field_simp; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma log_succ_pow_four_le (m : ℕ) : (m + 1) ^ 4 ≤ 256 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> norm_num
    · have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        let j := k - 5
        have hkj : k = j + 5 := by omega
        have hident : 2 * (k + 1) ^ 4 =
            (k + 2) ^ 4 + (j ^ 4 + 20 * j ^ 3 + 138 * j ^ 2 + 356 * j + 191) := by
          rw [hkj]; ring
        omega
      calc
        (k + 1 + 1) ^ 4 = (k + 2) ^ 4 := by ring
        _ ≤ 2 * (k + 1) ^ 4 := hstep
        _ ≤ 2 * (256 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 256 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma sum_a_eq_card_pairs (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, OMA.S_oeis_a066743.a i =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun p => p.2 ≤ p.1 ∧ (p.2 ^ 2 + 1) ∣ (p.1 ^ 2 + 1))).card := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  simp only [OMA.S_oeis_a066743.a, Finset.card_filter]
  have hsplit : ∑ k ∈ Finset.Icc 1 n,
      (if k ≤ i ∧ (k ^ 2 + 1) ∣ (i ^ 2 + 1) then (1 : ℕ) else 0) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ i),
        (if (k ^ 2 + 1) ∣ (i ^ 2 + 1) then (1 : ℕ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp_all
  rw [hsplit]
  have hfilt : (Finset.Icc 1 n).filter (fun k => k ≤ i) = Finset.Icc 1 i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]

private lemma sum_a_le_linear (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a066743.a i : ℝ)) ≤
      (1 + 4 * (C1 : ℝ) + 48) * (n : ℝ) := by
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => p.2 ≤ p.1 ∧ (p.2 ^ 2 + 1) ∣ (p.1 ^ 2 + 1))
  let s := Nat.sqrt (n ^ 3)
  let K := Nat.sqrt s
  have hK4_le : K ^ 4 ≤ n ^ 3 := by
    have h1 : K ^ 2 ≤ s := by simpa [sq] using Nat.sqrt_le s
    have h2 : s ^ 2 ≤ n ^ 3 := by simpa [sq] using Nat.sqrt_le (n ^ 3)
    calc
      K ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n ^ 3 := h2
  have hK4_gt : n ^ 3 < (K + 1) ^ 4 := by
    have h1 : s < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s
    have h2 : n ^ 3 < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n ^ 3)
    have h3 : s + 1 ≤ (K + 1) ^ 2 := by omega
    calc
      n ^ 3 < (s + 1) ^ 2 := h2
      _ ≤ ((K + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (K + 1) ^ 4 := by ring
  let P_diag := P.filter (fun p => p.2 = p.1)
  let P_A := P.filter (fun p => p.2 ≤ K)
  let P_B := P.filter (fun p => K < p.2 ∧ p.2 < p.1)
  have hP_sub : P ⊆ P_diag ∪ P_A ∪ P_B := by
    intro p hp
    simp only [P_diag, P_A, P_B, Finset.mem_union, Finset.mem_filter]
    have hle : p.2 ≤ p.1 := (Finset.mem_filter.mp hp).2.1
    by_cases h1 : p.2 = p.1
    · left; left; exact ⟨hp, h1⟩
    · by_cases h2 : p.2 ≤ K
      · left; right; exact ⟨hp, h2⟩
      · right; exact ⟨hp, by omega, by omega⟩
  have hP_card : P.card ≤ P_diag.card + P_A.card + P_B.card := by
    calc
      P.card ≤ (P_diag ∪ P_A ∪ P_B).card := Finset.card_le_card hP_sub
      _ ≤ (P_diag ∪ P_A).card + P_B.card := Finset.card_union_le _ _
      _ ≤ P_diag.card + P_A.card + P_B.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hdiag : (P_diag.card : ℝ) ≤ (n : ℝ) := by
    have hnat : P_diag.card ≤ (Finset.Icc 1 n).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        simp only [Finset.mem_coe, P_diag, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact hp.1.1.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, P_diag, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by omega)
    simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ).mpr hnat)
  have hA : (P_A.card : ℝ) ≤ 4 * (C1 : ℝ) * (n : ℝ) := by
    have hPA_sub : P_A ⊆ (Finset.Icc 1 n ×ˢ Finset.Icc 1 K).filter
        (fun p => (p.2 ^ 2 + 1) ∣ (p.1 ^ 2 + 1)) := by
      intro p hp
      simp only [P_A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, ⟨hp.1.1.2.1, hp.2⟩⟩, hp.1.2.2⟩
    have hPA_nat : P_A.card ≤ ∑ k ∈ Finset.Icc 1 K,
        ((Finset.Icc 1 n).filter (fun i => (k ^ 2 + 1) ∣ (i ^ 2 + 1))).card := by
      calc
        P_A.card ≤ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 K).filter
            (fun p => (p.2 ^ 2 + 1) ∣ (p.1 ^ 2 + 1))).card := Finset.card_le_card hPA_sub
        _ = ∑ k ∈ Finset.Icc 1 K,
            ((Finset.Icc 1 n).filter (fun i => (k ^ 2 + 1) ∣ (i ^ 2 + 1))).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.card_filter]
    have hPA_rho : P_A.card ≤ ∑ k ∈ Finset.Icc 1 K, rho (k ^ 2 + 1) * (n / (k ^ 2 + 1) + 1) := by
      refine le_trans hPA_nat (Finset.sum_le_sum ?_)
      intro k _
      exact card_Icc_dvd_sq_add_one n (k ^ 2 + 1) (Nat.succ_pos _)
    have hPA_r : (P_A.card : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) * ((n : ℝ) / ((k : ℝ) ^ 2))) +
        (∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ)) := by
      have hcast : (P_A.card : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) * (((n / (k ^ 2 + 1) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hPA_rho
      rw [← Finset.sum_add_distrib]
      refine le_trans hcast (Finset.sum_le_sum ?_)
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hdiv : ((n / (k ^ 2 + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((k : ℝ) ^ 2) := by
        calc
          ((n / (k ^ 2 + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((k ^ 2 + 1 : ℕ) : ℝ) :=
            Nat.cast_div_le
          _ ≤ (n : ℝ) / ((k : ℝ) ^ 2) := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk_pos
            push_cast; linarith
      have hrho_nonneg : (0 : ℝ) ≤ (rho (k ^ 2 + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum1 : ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) * ((n : ℝ) / ((k : ℝ) ^ 2)) ≤
        3 * (C1 : ℝ) * (n : ℝ) := by
      have h1 : ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) * ((n : ℝ) / ((k : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Icc 1 K,
            ((C1 : ℝ) * (n : ℝ)) * (Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hr := rho_sq_add_one_le_sqrt hk.1
        have hdn : 0 ≤ (n : ℝ) / ((k : ℝ) ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hr hdn
        linarith [show ((C1 : ℝ) * Real.sqrt (k : ℝ)) * ((n : ℝ) / ((k : ℝ) ^ 2)) =
            ((C1 : ℝ) * (n : ℝ)) * (Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2)) by ring]
      rw [← Finset.mul_sum] at h1
      have htel := sum_sqrt_div_sq_le K
      calc
        ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) * ((n : ℝ) / ((k : ℝ) ^ 2))
            ≤ ((C1 : ℝ) * (n : ℝ)) * ∑ k ∈ Finset.Icc 1 K, Real.sqrt (k : ℝ) / ((k : ℝ) ^ 2) := h1
        _ ≤ ((C1 : ℝ) * (n : ℝ)) * 3 := mul_le_mul_of_nonneg_left htel (by positivity)
        _ = 3 * (C1 : ℝ) * (n : ℝ) := by ring
    have hsum2 : ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) ≤ (C1 : ℝ) * (n : ℝ) := by
      have h1 : ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ) ≤
          ∑ _k ∈ Finset.Icc 1 K, (C1 : ℝ) * Real.sqrt (Real.sqrt (K : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_Icc] at hk
        exact rho_sq_add_one_le_sqrt_sqrt hk.1 hk.2
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      have hK5 : K ^ 5 ≤ n ^ 4 := by
        have h20 : (K ^ 5) ^ 4 ≤ (n ^ 4) ^ 4 := by
          calc
            (K ^ 5) ^ 4 = (K ^ 4) ^ 5 := by ring
            _ ≤ (n ^ 3) ^ 5 := Nat.pow_le_pow_left hK4_le 5
            _ = n ^ 15 := by ring
            _ ≤ n ^ 16 := Nat.pow_le_pow_right hn (by norm_num)
            _ = (n ^ 4) ^ 4 := by ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.zero_le _) h20
      have hKn : (K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ)) ≤ (n : ℝ) := by
        have h4 : ((K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 ≤ (n : ℝ) ^ 4 := by
          have hsq : (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 = (K : ℝ) := by
            calc
              (Real.sqrt (Real.sqrt (K : ℝ))) ^ 4 =
                  ((Real.sqrt (Real.sqrt (K : ℝ))) ^ 2) ^ 2 := by ring
              _ = (Real.sqrt (K : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
              _ = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
          rw [mul_pow, hsq]
          have hK5r : (K : ℝ) ^ 5 ≤ (n : ℝ) ^ 4 := by exact_mod_cast hK5
          linarith [show (K : ℝ) ^ 4 * (K : ℝ) = (K : ℝ) ^ 5 by ring]
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.cast_nonneg n) h4
      calc
        ∑ k ∈ Finset.Icc 1 K, (rho (k ^ 2 + 1) : ℝ)
            ≤ (K : ℝ) * ((C1 : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) := h1
        _ = (C1 : ℝ) * ((K : ℝ) * Real.sqrt (Real.sqrt (K : ℝ))) := by ring
        _ ≤ (C1 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hKn (by positivity)
    linarith
  have hB : (P_B.card : ℝ) ≤ 48 * (n : ℝ) := by
    let Q := Nat.sqrt (4 * n)
    have hQ2_le : Q ^ 2 ≤ 4 * n := by simpa [sq] using Nat.sqrt_le (4 * n)
    have hPB_sub : P_B ⊆ (Finset.Icc 2 Q ×ˢ Finset.range (Nat.log 2 n + 1)).biUnion
        (fun qt => S_slice n qt.1 qt.2) := by
      intro p hp
      simp only [P_B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hdiv : (p.2 ^ 2 + 1) ∣ (p.1 ^ 2 + 1) := hp.1.2.2
      let q := (p.1 ^ 2 + 1) / (p.2 ^ 2 + 1)
      let t := Nat.log 2 p.2
      have hmul : p.1 ^ 2 + 1 = q * (p.2 ^ 2 + 1) := by
        rw [mul_comm]
        exact (Nat.mul_div_cancel' hdiv).symm
      have hq_ge2 : 2 ≤ q := by
        have hlt : p.2 ^ 2 + 1 < p.1 ^ 2 + 1 := by nlinarith [hp.2.2]
        nlinarith
      have hq_leQ : q ≤ Q := by
        have hk4 : n ^ 3 < p.2 ^ 4 := by
          calc
            n ^ 3 < (K + 1) ^ 4 := hK4_gt
            _ ≤ p.2 ^ 4 := Nat.pow_le_pow_left (by omega : K + 1 ≤ p.2) 4
        have hqk2 : q * p.2 ^ 2 ≤ 2 * n ^ 2 := by
          have hi2 : p.1 ^ 2 + 1 ≤ 2 * n ^ 2 := by nlinarith [hp.1.1.1.2]
          nlinarith
        have hq2n3 : q ^ 2 * n ^ 3 ≤ 4 * n ^ 4 := by
          calc
            q ^ 2 * n ^ 3 ≤ q ^ 2 * p.2 ^ 4 := Nat.mul_le_mul_left _ (le_of_lt hk4)
            _ = (q * p.2 ^ 2) ^ 2 := by ring
            _ ≤ (2 * n ^ 2) ^ 2 := Nat.pow_le_pow_left hqk2 2
            _ = 4 * n ^ 4 := by ring
        have hq2 : q ^ 2 ≤ 4 * n := by
          have hn3 : 0 < n ^ 3 := by positivity
          have : q ^ 2 * n ^ 3 ≤ (4 * n) * n ^ 3 := by
            calc
              q ^ 2 * n ^ 3 ≤ 4 * n ^ 4 := hq2n3
              _ = (4 * n) * n ^ 3 := by ring
          exact Nat.le_of_mul_le_mul_right this hn3
        exact Nat.le_sqrt.mpr (by simpa [sq] using hq2)
      have ht_lt : t < Nat.log 2 n + 1 :=
        Nat.lt_succ_of_le (Nat.log_mono_right hp.1.1.2.2)
      have ht_lo : 2 ^ t ≤ p.2 := Nat.pow_log_le_self 2 (by omega)
      have ht_hi : p.2 < 2 * 2 ^ t := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2
        simpa [t, pow_succ, mul_comm] using this
      rw [Finset.mem_biUnion]
      refine ⟨(q, t), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hq_ge2, hq_leQ⟩, ht_lt⟩
      · simp only [S_slice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, ht_lo, ht_hi, hmul⟩
    have hPB_nat : P_B.card ≤
        ∑ qt ∈ Finset.Icc 2 Q ×ˢ Finset.range (Nat.log 2 n + 1), (S_slice n qt.1 qt.2).card :=
      le_trans (Finset.card_le_card hPB_sub) Finset.card_biUnion_le
    by_cases hQ2 : Q < 2
    · have hemp : Finset.Icc 2 Q = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.empty_product, Finset.sum_empty] at hPB_nat
      have : P_B.card = 0 := Nat.eq_zero_of_le_zero hPB_nat
      rw [this, Nat.cast_zero]; positivity
    · have hQ1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (by omega : 1 ≤ Q)
      have hPB_r : (P_B.card : ℝ) ≤
          ∑ qt ∈ Finset.Icc 2 Q ×ˢ Finset.range (Nat.log 2 n + 1), (3 * Real.sqrt (Q : ℝ)) := by
        have hcast : (P_B.card : ℝ) ≤
            ∑ qt ∈ Finset.Icc 2 Q ×ˢ Finset.range (Nat.log 2 n + 1),
              ((S_slice n qt.1 qt.2).card : ℝ) := by
          exact_mod_cast hPB_nat
        refine le_trans hcast (Finset.sum_le_sum ?_)
        intro qt hqt
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hqt
        have h1 := card_S_slice_le n qt.1 qt.2 hqt.1.1
        have h2 : Real.sqrt (qt.1 : ℝ) ≤ Real.sqrt (Q : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hqt.1.2)
        linarith
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at hPB_r
      have hIcc_le : ((Finset.Icc 2 Q).card : ℝ) ≤ (Q : ℝ) := by
        have : (Finset.Icc 2 Q).card ≤ Q := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have hprod_le : (P_B.card : ℝ) ≤
          3 * (((Nat.log 2 n + 1 : ℕ) : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)) := by
        have hcast_mul : (((Finset.Icc 2 Q).card * (Nat.log 2 n + 1) : ℕ) : ℝ) =
            ((Finset.Icc 2 Q).card : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast_mul] at hPB_r
        have hpos : 0 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * (3 * Real.sqrt (Q : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hIcc_le hpos]
      have h4bound : (((Nat.log 2 n + 1 : ℕ) : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)) ≤ 16 * (n : ℝ) := by
        have hlog4 : (Nat.log 2 n + 1) ^ 4 ≤ 256 * n := by
          calc
            (Nat.log 2 n + 1) ^ 4 ≤ 256 * 2 ^ Nat.log 2 n := log_succ_pow_four_le (Nat.log 2 n)
            _ ≤ 256 * n := Nat.mul_le_mul_left 256 (Nat.pow_log_le_self 2 (by omega))
        have hQ6 : Q ^ 6 ≤ 64 * n ^ 3 := by
          calc
            Q ^ 6 = (Q ^ 2) ^ 3 := by ring
            _ ≤ (4 * n) ^ 3 := Nat.pow_le_pow_left hQ2_le 3
            _ = 64 * n ^ 3 := by ring
        have h4 : (((Nat.log 2 n + 1 : ℕ) : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)) ^ 4 ≤
            (16 * (n : ℝ)) ^ 4 := by
          have hsq4 : (Real.sqrt (Q : ℝ)) ^ 4 = (Q : ℝ) ^ 2 := by
            calc
              (Real.sqrt (Q : ℝ)) ^ 4 = ((Real.sqrt (Q : ℝ)) ^ 2) ^ 2 := by ring
              _ = (Q : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg Q)]
          have hlog4r : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 4 ≤ 256 * (n : ℝ) := by
            exact_mod_cast hlog4
          have hQ6r : (Q : ℝ) ^ 6 ≤ 64 * (n : ℝ) ^ 3 := by exact_mod_cast hQ6
          have hrewrite : (((Nat.log 2 n + 1 : ℕ) : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)) ^ 4 =
              ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 4 * (Q : ℝ) ^ 6 := by
            rw [mul_pow, mul_pow, hsq4]; ring
          rw [hrewrite]
          have hmul4 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 4 * (Q : ℝ) ^ 6 ≤
              (256 * (n : ℝ)) * (64 * (n : ℝ) ^ 3) :=
            mul_le_mul hlog4r hQ6r (by positivity) (by positivity)
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity]
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
      linarith
  have hsum_eq : (∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a066743.a i : ℝ)) = (P.card : ℝ) := by
    have := sum_a_eq_card_pairs n
    exact_mod_cast this
  have hP_r : (P.card : ℝ) ≤ (P_diag.card : ℝ) + (P_A.card : ℝ) + (P_B.card : ℝ) := by
    exact_mod_cast hP_card
  linarith

end OeisA066743Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a066743.main) := by
  rintro ⟨c, hc1, _, htend⟩
  set C : ℝ := 1 + 4 * (OeisA066743Disproof.C1 : ℝ) + 48
  have hloglog : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hCdiv : Filter.Tendsto (fun n : ℕ => C / Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hloglog
  have h0 : ∀ᶠ n : ℕ in Filter.atTop,
      (0 : ℝ) ≤ ((∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a066743.a i : ℝ)) / (n : ℝ)) /
        Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hloglog.eventually_gt_atTop 0] with n hlog_pos
    apply div_nonneg _ (le_of_lt hlog_pos)
    apply div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg n)
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      ((∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a066743.a i : ℝ)) / (n : ℝ)) /
        Real.log (Real.log (n : ℝ)) ≤ C / Real.log (Real.log (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hloglog.eventually_gt_atTop 0] with n hn hlog_pos
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn_pos]
    exact OeisA066743Disproof.sum_a_le_linear n hn
  have hzero : Filter.Tendsto
      (fun n : ℕ =>
        ((∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a066743.a i : ℝ)) / (n : ℝ)) /
          Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCdiv h0 hle
  have hc0 : c = 0 := tendsto_nhds_unique htend hzero
  linarith
