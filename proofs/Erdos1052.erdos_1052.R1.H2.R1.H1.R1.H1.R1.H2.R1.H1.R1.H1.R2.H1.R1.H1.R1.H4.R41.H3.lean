import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41

open Finset Nat

lemma upfact (n : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (q : ℕ) :
    (∏ p ∈ T, p ^ n.factorization p).factorization q =
      if q ∈ T then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun x hx => pow_ne_zero _ (hT x hx).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h1 : ∀ p ∈ T, n.factorization p * p.factorization q =
      if p = q then n.factorization p else 0 := by
    intro p hp
    rw [(hT p hp).factorization]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']

lemma upF_ne (n : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun x hx => pow_ne_zero _ (hT x hx).ne_zero)

lemma upF_props (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∣ n ∧
    Nat.Coprime (∏ p ∈ T, p ^ n.factorization p) (n / (∏ p ∈ T, p ^ n.factorization p)) ∧
    ((∏ p ∈ T, p ^ n.factorization p) = n ↔ T = n.primeFactors) := by
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hT hp)).1
  set F := ∏ p ∈ T, p ^ n.factorization p with hFdef
  have hfact : ∀ q : ℕ, F.factorization q = if q ∈ T then n.factorization q else 0 :=
    fun q => upfact n T hprime q
  have hFne : F ≠ 0 := upF_ne n T hprime
  have hFdvd : F ∣ n := by
    rw [← Nat.factorization_le_iff_dvd hFne hn, Finsupp.le_def]
    intro q
    rw [upfact n T hprime q]
    by_cases hq : q ∈ T <;> simp [hq]
  have hFpos : 0 < F := Nat.pos_of_ne_zero hFne
  have hdivpos : 0 < n / F := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hFdvd) hFpos
  refine ⟨hFdvd, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hFne) one_ne_zero
    intro q
    rw [Nat.factorization_gcd hFne (Nat.pos_iff_ne_zero.mp hdivpos),
      Nat.factorization_div hFdvd, Nat.factorization_one]
    simp only [Finsupp.inf_apply, Finsupp.tsub_apply, Finsupp.zero_apply, hfact q]
    by_cases hq : q ∈ T <;> simp [hq]
  · constructor
    · intro hFn
      apply Finset.Subset.antisymm hT
      intro p hp
      by_contra hpT
      have hp1 : 1 ≤ n.factorization p := by
        have hpp := Nat.mem_primeFactors.mp hp
        exact (hpp.1.dvd_iff_one_le_factorization hn).mp hpp.2.1
      have h0 : F.factorization p = 0 := by rw [upfact n T hprime p]; simp [hpT]
      rw [hFn] at h0
      omega
    · intro hTS
      subst hTS
      apply Nat.eq_of_factorization_eq hFne hn
      intro q
      rw [upfact n n.primeFactors hprime q]
      by_cases hq : q ∈ n.primeFactors
      · simp [hq]
      · have : n.factorization q = 0 := by
          have h := Finsupp.notMem_support_iff (a := q) (f := n.factorization)
          rw [Nat.support_factorization] at h
          exact h.mp hq
        simp [hq, this]

lemma upexists (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) (hdvd : d ∣ n)
    (hcop : Nat.Coprime d (n / d)) :
    (∏ p ∈ d.primeFactors, p ^ n.factorization p) = d := by
  have hprime : ∀ p ∈ d.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  apply Nat.eq_of_factorization_eq (upF_ne n d.primeFactors hprime) hd
  intro q
  rw [upfact n d.primeFactors hprime q]
  by_cases hq : q ∈ d.primeFactors
  · rw [if_pos hq]
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hle : d.factorization q ≤ n.factorization q :=
      Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hd hn).mpr hdvd) q
    by_contra hne
    have hlt : d.factorization q < n.factorization q := Nat.lt_of_le_of_ne hle (Ne.symm hne)
    have hdivpos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero hd)
    have hqdiv : q ∣ n / d := by
      apply (hqprime.dvd_iff_one_le_factorization (Nat.pos_iff_ne_zero.mp hdivpos)).mpr
      rw [Nat.factorization_div hdvd]
      simp only [Finsupp.tsub_apply]
      omega
    have hq1 : q ∣ 1 := by
      have h := Nat.dvd_gcd hqdvd hqdiv
      rwa [hcop] at h
    have := Nat.le_of_dvd one_pos hq1
    have := hqprime.two_le
    omega
  · rw [if_neg hq]
    by_contra hne
    have hne2 : d.factorization q ≠ 0 := fun h => hne h.symm
    have hmem : q ∈ d.factorization.support := Finsupp.mem_support_iff.mpr hne2
    rw [Nat.support_factorization] at hmem
    exact hq hmem

lemma uprod_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hn0⟩ := hn
  have hnne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn0
  have hprimeS : ∀ p ∈ n.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  rw [Finset.prod_one_add]
  have hbij : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d := by
    apply Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ n.factorization p)
    · intro T hT
      have hTS : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      obtain ⟨hdvd, hcop, heq⟩ := upF_props n hnne T hTS
      by_cases hTS2 : T = n.primeFactors
      · rw [heq.mpr hTS2]
        exact Finset.mem_insert_self n _
      · have hFne2 : (∏ p ∈ T, p ^ n.factorization p) ≠ n := fun h => hTS2 (heq.mp h)
        have hFpos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
          Nat.pos_of_ne_zero (upF_ne n T (fun p hp => hprimeS p (hTS hp)))
        have hFlt : (∏ p ∈ T, p ^ n.factorization p) < n :=
          Nat.lt_of_le_of_ne (Nat.le_of_dvd hn0 hdvd) hFne2
        apply Finset.mem_insert_of_mem
        simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hFpos, hFlt⟩, hdvd, hcop⟩
    · intro T1 hT1 T2 hT2 hEq
      have hS1 : T1 ⊆ n.primeFactors := Finset.mem_powerset.mp hT1
      have hS2 : T2 ⊆ n.primeFactors := Finset.mem_powerset.mp hT2
      ext p
      by_cases hpS : p ∈ n.primeFactors
      · have hp1 : 1 ≤ n.factorization p := by
          have hpp := Nat.mem_primeFactors.mp hpS
          exact (hpp.1.dvd_iff_one_le_factorization hnne).mp hpp.2.1
        have hfact : (∏ x ∈ T1, x ^ n.factorization x).factorization p =
            (∏ x ∈ T2, x ^ n.factorization x).factorization p := by rw [hEq]
        rw [upfact n T1 (fun x hx => hprimeS x (hS1 hx)) p,
          upfact n T2 (fun x hx => hprimeS x (hS2 hx)) p] at hfact
        by_cases h1 : p ∈ T1 <;> by_cases h2 : p ∈ T2 <;> simp [h1, h2] at hfact ⊢ <;> omega
      · have h1 : p ∉ T1 := fun h => hpS (hS1 h)
        have h2 : p ∉ T2 := fun h => hpS (hS2 h)
        simp [h1, h2]
    · intro d hd
      rw [Finset.mem_insert] at hd
      rcases hd with hdn | hd
      · refine ⟨n.primeFactors, Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
        rw [hdn]
        exact (upF_props n hnne n.primeFactors (Finset.Subset.refl _)).2.2.mpr rfl
      · have hd2 := hd
        simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd2
        obtain ⟨⟨hdpos, _⟩, hdvd, hcop⟩ := hd2
        refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro p hp
          have hpp := Nat.mem_primeFactors.mp hp
          exact Nat.mem_primeFactors.mpr ⟨hpp.1, dvd_trans hpp.2.1 hdvd, hnne⟩
        · exact upexists n d hnne (Nat.pos_iff_ne_zero.mp hdpos) hdvd hcop
    · intro T hT
      rfl
  rw [hbij]
  have hnin : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [Finset.sum_insert hnin, hsum]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41.H3 := by
  intro n P hn hP hmax
  have hn0 : 0 < n := hn.2
  have hnne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn0
  obtain ⟨hPprime, hPdvd, _⟩ := Nat.mem_primeFactors.mp hP
  have hprod := uprod_eq n hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hrS, hPr⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvdprod
  obtain ⟨hrprime, hrdvd, _⟩ := Nat.mem_primeFactors.mp hrS
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hPr
    exact hPr
  · right
    refine ⟨r, hrS, hr2, ?_, hPr⟩
    have hr1 : 1 ≤ n.factorization r :=
      (hrprime.dvd_iff_one_le_factorization hnne).mp hrdvd
    by_contra hlt
    have heq1 : n.factorization r = 1 := by omega
    rw [heq1, pow_one] at hPr
    have hrP : r ≤ P := hmax r hrS
    have hPle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hPr
    rcases Nat.lt_or_eq_of_le hrP with hlt2 | heq2
    · have hPeq : P = 1 + r := by omega
      obtain ⟨a, ha⟩ := hrprime.odd_of_ne_two hr2
      have hrge := hrprime.two_le
      have h2dvd : 2 ∣ P := ⟨a + 1, by omega⟩
      rcases hPprime.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · have h1 : P ∣ 1 := by
        rw [heq2] at hPr
        have h2 := Nat.dvd_sub hPr (dvd_refl P)
        simpa using h2
      have hle1 := Nat.le_of_dvd one_pos h1
      have hge2 := hPprime.two_le
      omega
