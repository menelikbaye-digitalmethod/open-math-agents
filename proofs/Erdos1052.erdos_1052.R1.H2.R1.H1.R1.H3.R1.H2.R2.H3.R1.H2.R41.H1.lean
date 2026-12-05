import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41

lemma fge_one (t : ℕ) : (1 : ℚ) ≤ 1 + 1 / (6 * (t : ℚ) + 1) := by
  have h : (0 : ℚ) ≤ 1 / (6 * (t : ℚ) + 1) := by positivity
  linarith

lemma fpos (t : ℕ) : (0 : ℚ) < 1 + 1 / (6 * (t : ℚ) + 1) := by
  have h := fge_one t
  linarith

lemma prod_bound (T : Finset ℕ) (hT : ∀ t ∈ T, 1 ≤ t) :
    ∏ t ∈ T, (1 + 1 / (6 * (t : ℚ) + 1)) ≤
      ∏ j ∈ Finset.Icc 1 T.card, (1 + 1 / (6 * (j : ℚ) + 1)) := by
  induction T using Finset.strongInduction with
  | _ T IH =>
    by_cases hne : T.Nonempty
    · obtain ⟨M, hM⟩ : ∃ M, M ∈ T ∧ ∀ t ∈ T, t ≤ M := ⟨T.max' hne, Finset.max'_mem T hne, fun t ht => Finset.le_max' T t ht⟩
      have hsub : T.erase M ⊂ T := Finset.erase_ssubset hM.1
      have hcard : (T.erase M).card + 1 = T.card := by
        rw [Finset.card_erase_of_mem hM.1]
        have : 0 < T.card := Finset.card_pos.mpr hne
        omega
      have hIH := IH (T.erase M) hsub (fun t ht => hT t (Finset.mem_of_mem_erase ht))
      have hMge : T.card ≤ M := by
        have hss : T ⊆ Finset.Icc 1 M := by
          intro t ht
          rw [Finset.mem_Icc]
          exact ⟨hT t ht, hM.2 t ht⟩
        have := Finset.card_le_card hss
        rwa [Nat.card_Icc] at this
      have hfM : (1 + 1 / (6 * (M : ℚ) + 1)) ≤ 1 + 1 / (6 * ((T.card : ℕ) : ℚ) + 1) := by
        have hdiv : (1 : ℚ) / (6 * (M : ℚ) + 1) ≤ 1 / (6 * ((T.card : ℕ) : ℚ) + 1) := by
          apply one_div_le_one_div_of_le
          · have : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
            linarith
          · have hcast : ((T.card : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hMge
            linarith
        linarith
      have hprodT : ∏ t ∈ T, (1 + 1 / (6 * (t : ℚ) + 1)) =
          (1 + 1 / (6 * (M : ℚ) + 1)) * ∏ t ∈ T.erase M, (1 + 1 / (6 * (t : ℚ) + 1)) :=
        (Finset.mul_prod_erase T _ hM.1).symm
      have hprodIcc : ∏ j ∈ Finset.Icc 1 T.card, (1 + 1 / (6 * (j : ℚ) + 1)) =
          (∏ j ∈ Finset.Icc 1 (T.erase M).card, (1 + 1 / (6 * (j : ℚ) + 1))) *
            (1 + 1 / (6 * ((T.card : ℕ) : ℚ) + 1)) := by
        rw [← hcard, Finset.prod_Icc_succ_top (Nat.succ_pos _)]
      have hnn1 : (0 : ℚ) ≤ ∏ t ∈ T.erase M, (1 + 1 / (6 * (t : ℚ) + 1)) :=
        Finset.prod_nonneg (fun t _ => (fpos t).le)
      have hnn2 : (0 : ℚ) ≤ 1 + 1 / (6 * ((T.card : ℕ) : ℚ) + 1) := (fpos T.card).le
      rw [hprodT, hprodIcc]
      calc (1 + 1 / (6 * (M : ℚ) + 1)) * ∏ t ∈ T.erase M, (1 + 1 / (6 * (t : ℚ) + 1))
          ≤ (1 + 1 / (6 * ((T.card : ℕ) : ℚ) + 1)) *
              ∏ j ∈ Finset.Icc 1 (T.erase M).card, (1 + 1 / (6 * (j : ℚ) + 1)) :=
            mul_le_mul hfM hIH hnn1 hnn2
        _ = (∏ j ∈ Finset.Icc 1 (T.erase M).card, (1 + 1 / (6 * (j : ℚ) + 1))) *
              (1 + 1 / (6 * ((T.card : ℕ) : ℚ) + 1)) := by ring
    · have h0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [h0]

lemma num_bound : ∀ b < 25, b ≠ 0 →
    (2 ^ (2 * b) + 1) * ∏ j ∈ Finset.Icc (1 : ℕ) (2 * b + 1), (6 * j + 2) <
      2 * 2 ^ (2 * b) * ∏ j ∈ Finset.Icc (1 : ℕ) (2 * b + 1), (6 * j + 1) := by
  decide +kernel

lemma rat_bound (a : ℕ)
    (h : (2 ^ a + 1) * ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 2) <
      2 * 2 ^ a * ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 1)) :
    (1 + 1 / ((2 ^ a : ℕ) : ℚ)) *
        ∏ j ∈ Finset.Icc 1 (a + 1), (1 + 1 / (6 * (j : ℚ) + 1)) < 2 := by
  have hpa : (0 : ℚ) < ((2 ^ a : ℕ) : ℚ) := by positivity
  have hfac : ∀ j ∈ Finset.Icc 1 (a + 1),
      (1 + 1 / (6 * (j : ℚ) + 1)) = (6 * (j : ℚ) + 2) / (6 * (j : ℚ) + 1) := by
    intro j hj
    have hjp : (0 : ℚ) < 6 * (j : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (j : ℚ) := by exact_mod_cast Nat.zero_le j
      linarith
    field_simp
    ring
  have hnum_pos : (0 : ℚ) < ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * (j : ℚ) + 1) :=
    Finset.prod_pos (fun j _ => by
      have : (0 : ℚ) ≤ (j : ℚ) := by exact_mod_cast Nat.zero_le j
      linarith)
  have hcast : ((2 ^ a + 1 : ℕ) : ℚ) * ((∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 2) : ℕ) : ℚ) <
      (2 * 2 ^ a : ℕ) * ((∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 1) : ℕ) : ℚ) := by
    have hh : (((2 ^ a + 1) * ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 2) : ℕ) : ℚ) <
        ((2 * 2 ^ a * ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 1) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hh ⊢
    convert hh using 2
  have hprod_eq : ∏ j ∈ Finset.Icc 1 (a + 1), (1 + 1 / (6 * (j : ℚ) + 1)) =
      ((∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 2) : ℕ) : ℚ) /
        ((∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 1) : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib]
    push_cast
    rfl
  have hfirst : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) = ((2 ^ a + 1 : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ) := by
    field_simp
    push_cast
    ring
  have hden_cast : ((∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * j + 1) : ℕ) : ℚ) =
      ∏ j ∈ Finset.Icc (1 : ℕ) (a + 1), (6 * (j : ℚ) + 1) := by push_cast; rfl
  rw [hfirst, hprod_eq, div_mul_div_comm, div_lt_iff₀]
  · have e2 : ((2 * 2 ^ a : ℕ) : ℚ) = 2 * ((2 ^ a : ℕ) : ℚ) := by push_cast; ring
    rw [e2] at hcast
    linarith [hcast]
  · rw [hden_cast]
    exact mul_pos hpa hnum_pos

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have h2dvd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have hapos : 1 ≤ padicValNat 2 n := by
    rw [← hfact2]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h2mem
  have hmod1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hq_dvd : p ^ n.factorization p ∣ n :=
      (hpprime.pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have h1q_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hp
    have hne0 : p ^ n.factorization p % 3 ≠ 0 := by
      intro hz
      exact h3 ((Nat.dvd_of_mod_eq_zero hz).trans hq_dvd)
    have hne2 : p ^ n.factorization p % 3 ≠ 2 := by
      intro hz
      have h3dvd : 3 ∣ 1 + p ^ n.factorization p :=
        Nat.dvd_of_mod_eq_zero (by omega)
      have h32 : 3 ∣ 2 * n := h3dvd.trans h1q_dvd
      exact h3 ((by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left h32)
    have hlt : p ^ n.factorization p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have heven : Even (padicValNat 2 n) := by
    by_contra hne
    have hodd : padicValNat 2 n % 2 = 1 := by
      have h0 : padicValNat 2 n % 2 ≠ 0 := by
        intro hz
        exact hne (Nat.even_iff.mpr hz)
      have hlt : padicValNat 2 n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have h31 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one hodd
    have hm := hmod1 2 h2mem
    rw [hfact2] at hm
    omega
  refine ⟨heven, ?_, fun p hp _ => hmod1 p hp⟩
  by_contra hge50
  have hlt50 : padicValNat 2 n < 50 := Nat.lt_of_not_ge hge50
  -- rational product formula
  have hqpos : ∀ p ∈ n.primeFactors, (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpp : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpprime.pos
    positivity
  have hrat : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have step1 : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
        ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hne : ((p : ℚ) ^ n.factorization p) ≠ 0 := (hqpos p hp).ne'
      field_simp
      ring
    rw [step1, Finset.prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      have hh := congrArg (fun x : ℕ => (x : ℚ)) hprod
      push_cast at hh
      exact hh
    have hden : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      have hh := congrArg (fun x : ℕ => (x : ℚ)) hself
      push_cast at hh
      exact hh
    rw [hnum, hden]
    have hnn : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  set O := n.primeFactors.filter (fun p => p ≠ 2) with hOdef
  have hcardO : O.card ≤ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hsplit : (2 : ℚ) = (1 + 1 / ((2 : ℚ) ^ padicValNat 2 n)) *
      ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) := by
    have herase : n.primeFactors.erase 2 = O := by
      rw [hOdef, Finset.filter_ne']
    have h := hrat
    rw [← Finset.mul_prod_erase _ _ h2mem, herase, hfact2] at h
    push_cast at h
    exact h.symm
  have fact_pos' : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p :=
    fun p hp => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hp
  have hTprop : ∀ q ∈ O.image (fun p => p ^ n.factorization p), q % 6 = 1 ∧ 7 ≤ q := by
    intro q hq
    obtain ⟨p, hpO, rfl⟩ := Finset.mem_image.mp hq
    have hp := (Finset.mem_filter.mp hpO).1
    have hp2 := (Finset.mem_filter.mp hpO).2
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hodd : Odd (p ^ n.factorization p) := (hpprime.odd_of_ne_two hp2).pow
    have hmod := hmod1 p hp
    have hge : 3 ≤ p ^ n.factorization p := by
      have hp3 : 3 ≤ p := by
        have := hpprime.two_le
        omega
      exact hp3.trans (Nat.le_self_pow (by have := fact_pos' p hp; omega) p)
    have h2m : (p ^ n.factorization p) % 2 = 1 := Nat.odd_iff.mp hodd
    constructor <;> omega
  have hinjO : Set.InjOn (fun p => p ^ n.factorization p) O := by
    intro p hp r hr heq
    have hpP := (Finset.mem_filter.mp hp).1
    have hrP := (Finset.mem_filter.mp hr).1
    have hpp := Nat.prime_of_mem_primeFactors hpP
    have hpr := Nat.prime_of_mem_primeFactors hrP
    have heq' : p ^ n.factorization p = r ^ n.factorization r := heq
    have hdvd : p ∣ r ^ n.factorization r := by
      rw [← heq']
      exact dvd_pow_self p (by have := fact_pos' p hpP; omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hpr).mp (hpp.dvd_of_dvd_pow hdvd)
  set T := O.image (fun p => p ^ n.factorization p) with hTdef
  have hprodOT : ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
      ∏ q ∈ T, (1 + 1 / ((q : ℕ) : ℚ)) := by
    rw [Finset.prod_image hinjO]
    apply Finset.prod_congr rfl
    intro p hp
    norm_cast
  have hinjT : Set.InjOn (fun q => (q - 1) / 6) T := by
    intro q1 h1 q2 h2 heq
    have heq' : (q1 - 1) / 6 = (q2 - 1) / 6 := heq
    have h61 := (hTprop q1 h1).1
    have h62 := (hTprop q2 h2).1
    have e1 : q1 = 6 * ((q1 - 1) / 6) + 1 := by omega
    have e2 : q2 = 6 * ((q2 - 1) / 6) + 1 := by omega
    omega
  set U := T.image (fun q => (q - 1) / 6) with hUdef
  have hprodTU : ∏ q ∈ T, (1 + 1 / ((q : ℕ) : ℚ)) =
      ∏ u ∈ U, (1 + 1 / (6 * (u : ℚ) + 1)) := by
    rw [Finset.prod_image hinjT]
    apply Finset.prod_congr rfl
    intro q hq
    have hpq := (hTprop q hq).1
    have hq6 : 6 * ((q - 1) / 6) + 1 = q := by omega
    have hcast : 6 * (((q - 1) / 6 : ℕ) : ℚ) + 1 = ((q : ℕ) : ℚ) := by
      have hh := congrArg (fun x : ℕ => (x : ℚ)) hq6
      push_cast at hh
      exact hh
    rw [hcast]
  have hUcard : U.card = O.card := by
    rw [Finset.card_image_of_injOn hinjT, Finset.card_image_of_injOn hinjO]
  have hUpos : ∀ u ∈ U, 1 ≤ u := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    have hpq := (hTprop q hq).2
    omega
  have hboundU := prod_bound U hUpos
  have hcardle : U.card ≤ padicValNat 2 n + 1 := by rw [hUcard]; exact hcardO
  have hboundExt : ∏ j ∈ Finset.Icc 1 U.card, (1 + 1 / (6 * (j : ℚ) + 1)) ≤
      ∏ j ∈ Finset.Icc 1 (padicValNat 2 n + 1), (1 + 1 / (6 * (j : ℚ) + 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.Icc_subset_Icc le_rfl hcardle)
      (fun j _ => (fpos j).le) (fun j _ _ => fge_one j)
  have hfirst_pos : (0 : ℚ) ≤ 1 + 1 / ((2 : ℚ) ^ padicValNat 2 n) := by
    have hp1 : (0 : ℚ) < (2 : ℚ) ^ padicValNat 2 n := by positivity
    have hp2 : (0 : ℚ) ≤ 1 / ((2 : ℚ) ^ padicValNat 2 n) := by positivity
    linarith
  have hle : (2 : ℚ) ≤ (1 + 1 / ((2 : ℚ) ^ padicValNat 2 n)) *
      ∏ j ∈ Finset.Icc 1 (padicValNat 2 n + 1), (1 + 1 / (6 * (j : ℚ) + 1)) := by
    have h := mul_le_mul_of_nonneg_left (hboundU.trans hboundExt) hfirst_pos
    rw [← hprodTU, ← hprodOT] at h
    exact hsplit.le.trans h
  obtain ⟨b, hb⟩ := heven
  have hb25 : b < 25 := by omega
  have hb0 : b ≠ 0 := by omega
  have hnum := num_bound b hb25 hb0
  have hnum_a : (2 ^ padicValNat 2 n + 1) *
        ∏ j ∈ Finset.Icc (1 : ℕ) (padicValNat 2 n + 1), (6 * j + 2) <
      2 * 2 ^ padicValNat 2 n *
        ∏ j ∈ Finset.Icc (1 : ℕ) (padicValNat 2 n + 1), (6 * j + 1) := by
    have e : 2 * b = padicValNat 2 n := by omega
    rwa [e] at hnum
  have hratlt := rat_bound (padicValNat 2 n) hnum_a
  have ecast : (((2 ^ padicValNat 2 n : ℕ)) : ℚ) = (2 : ℚ) ^ padicValNat 2 n := by
    push_cast
    ring
  rw [ecast] at hratlt
  linarith [hle, hratlt]

