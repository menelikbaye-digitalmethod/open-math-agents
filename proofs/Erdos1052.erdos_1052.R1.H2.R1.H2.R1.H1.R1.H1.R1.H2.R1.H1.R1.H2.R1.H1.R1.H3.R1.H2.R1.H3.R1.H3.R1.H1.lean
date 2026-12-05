import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3.R1

/-!
Let `P = 2478250459649` and `R = 9113387193240421672340993`, and write `e` for the exponent of either prime in a
unitary perfect `n`. The product formula `∏ (1 + q ^ v_q) = 2n` gives `q ^ (2^k) + 1 ∣ 2n` whenever
`e = 2^k m` with `m` odd. For each level `k` below the claimed one, an explicit factor `f ≤ 10^16` of `q^(2^k)+1`
is odd and prime to every listed prime. Its least prime factor would then be an unlisted prime factor of `n`
below `10^16`, which is impossible. This gives `2048 ∣ v_P` and `1024 ∣ v_R`. At the exact level, `(q^d+1)/2`
divides `n`. The size bound multiplies coprime divisors of `n`; their coprimality is checked by the kernel.
The unitary-sum bridge `od_*` is copied verbatim from the merged step
`Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R1.H1`.
-/

namespace OMAStep_E1052_R3_R3_R1_H1

open scoped BigOperators

private lemma od_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

private lemma od_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

private lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [od_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact od_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := od_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]


theorem prod_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← od_usum n h.2, h.1, two_mul]

/-- An odd-cofactor level of the exponent gives a divisor of `2n`. -/
theorem level {n q k m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (he : n.factorization q = 2 ^ k * m) (hm : Odd m) : q ^ 2 ^ k + 1 ∣ 2 * n := by
  have h1 : q ^ 2 ^ k + 1 ∣ 1 + q ^ n.factorization q := by
    have := hm.nat_add_dvd_pow_add_pow (q ^ 2 ^ k) 1
    rwa [one_pow, ← pow_mul, ← he, add_comm (q ^ n.factorization q)] at this
  exact h1.trans (prod_eq h ▸ Finset.dvd_prod_of_mem _ hq)

/-- An odd divisor of `2n` below `10^16`, prime to every listed prime, contradicts the list. -/
theorem no_witness {n f : ℕ} {L : List ℕ} (hn : 0 < n)
    (hL : ∀ p ∈ n.primeFactors, p ≤ 10 ^ 16 → p ∈ L) (hf : f ∣ 2 * n)
    (hw : ¬ 2 ∣ f ∧ f ≠ 1 ∧ f ≤ 10 ^ 16 ∧ ∀ l ∈ L, ¬ l ∣ f) : False := by
  obtain ⟨hodd, hf1, hsmall, hnot⟩ := hw
  have hp := Nat.minFac_prime hf1
  have hpf : f.minFac ∣ f := Nat.minFac_dvd f
  have hp2 : f.minFac ≠ 2 := fun h2 => hodd (h2 ▸ hpf)
  have hpn : f.minFac ∣ n := by
    rcases (Nat.Prime.dvd_mul hp).mp (hpf.trans hf) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
    · exact h
  have hf0 : f ≠ 0 := by rintro rfl; exact hodd (dvd_zero 2)
  have hmem : f.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  exact hnot _ (hL _ hmem ((Nat.minFac_le (Nat.pos_of_ne_zero hf0)).trans hsmall)) hpf

theorem split {e : ℕ} (he : e ≠ 0) (h32 : 32 ∣ e) : ∃ k m, Odd m ∧ e = 2 ^ k * m ∧ 5 ≤ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd he
  refine ⟨k, m, hm, rfl, ?_⟩
  have hc : Nat.Coprime (2 ^ 5) m := Nat.Coprime.pow_left 5 (Nat.coprime_two_left.mpr hm)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hc.dvd_of_dvd_mul_right h32)

theorem exp_ne {n q : ℕ} (hq : q ∈ n.primeFactors) : n.factorization q ≠ 0 := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hq
  exact (hp.factorization_pos_of_dvd hn hd).ne'

/-- Every level from `5` below `j` has a witness, so `2^j` divides the exponent. -/
theorem bound {n q j d : ℕ} {L : List ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hL : ∀ p ∈ n.primeFactors, p ≤ 10 ^ 16 → p ∈ L) (h32 : 32 ∣ n.factorization q) (hd : d = 2 ^ j)
    (hw : ∀ k, 5 ≤ k → k < j → ∃ f, f ∣ q ^ 2 ^ k + 1 ∧ ¬ 2 ∣ f ∧ f ≠ 1 ∧ f ≤ 10 ^ 16 ∧ ∀ l ∈ L, ¬ l ∣ f) :
    d ∣ n.factorization q := by
  obtain ⟨k, m, hm, he, h5⟩ := split (exp_ne hq) h32
  subst hd
  by_cases hjk : j ≤ k
  · rw [he]; exact (Nat.pow_dvd_pow 2 hjk).mul_right m
  · obtain ⟨f, hfd, hw⟩ := hw k h5 (by omega)
    exact (no_witness h.2 hL (hfd.trans (level h hq he hm)) hw).elim

/-- At the exact level the cofactor `(q^d+1)/2` divides `n`. -/
theorem source {n q j d D : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hd : d = 2 ^ j) (hD : D = 2 ^ (j + 1)) (hj : d ∣ n.factorization q) (hodd : Odd q) :
    D ∣ n.factorization q ∨ (q ^ d + 1) / 2 ∣ n := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (exp_ne hq)
  subst hd hD
  have hjk : j ≤ k := by
    have hc : Nat.Coprime (2 ^ j) m := Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
    rw [he] at hj
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hc.dvd_of_dvd_mul_right hj)
  by_cases hk : j + 1 ≤ k
  · left; rw [he]; exact (Nat.pow_dvd_pow 2 hk).mul_right m
  · right
    have hkj : k = j := by omega
    subst hkj
    have hl := level h hq he hm
    have h2 : 2 ∣ q ^ 2 ^ k + 1 := by
      have : Odd (q ^ 2 ^ k) := hodd.pow
      exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr this)).two_dvd
    rw [← Nat.mul_div_cancel' h2] at hl
    exact Nat.dvd_of_mul_dvd_mul_left two_pos hl

/-- A divisor of `n` built from the prime power and, at the exact level, the cofactor. -/
theorem part {n q d : ℕ} (hq : q ∈ n.primeFactors)
    (hd : d ∣ n.factorization q) (hs : 2 * d ∣ n.factorization q ∨ (q ^ d + 1) / 2 ∣ n)
    (hc : ¬ q ∣ (q ^ d + 1) / 2) :
    ∃ X, X ∣ n ∧ (X = q ^ (2 * d) ∨ X = q ^ d * ((q ^ d + 1) / 2)) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hpow : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have he := exp_ne hq
  rcases hs with hs | hs
  · exact ⟨_, (pow_dvd_pow q (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hs)).trans hpow, Or.inl rfl⟩
  · refine ⟨_, ?_, Or.inr rfl⟩
    have hcop : Nat.Coprime (q ^ d) ((q ^ d + 1) / 2) :=
      Nat.Coprime.pow_left d ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc)
    exact hcop.mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow q (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd)).trans hpow) hs

/-- The four candidate pairs of divisors are coprime and large enough; the kernel checks this. -/
theorem sizes : ∀ X ∈ ({2478250459649 ^ (2 * 2048),
      2478250459649 ^ 2048 * ((2478250459649 ^ 2048 + 1) / 2)} : Finset ℕ),
    ∀ Y ∈ ({9113387193240421672340993 ^ (2 * 1024),
      9113387193240421672340993 ^ 1024 * ((9113387193240421672340993 ^ 1024 + 1) / 2)} : Finset ℕ),
    Nat.Coprime X Y ∧ 10 ^ 101883 ≤ X * Y := by
  decide +kernel

theorem leaf : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n hn hsub hL ep er
  have hP : 2478250459649 ∈ n.primeFactors := hsub (Finset.mem_insert_self _ _)
  have hR : 9113387193240421672340993 ∈ n.primeFactors :=
    hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have bP : 2048 ∣ n.factorization 2478250459649 := bound (j := 11) hn hP hL ep (by norm_num) (by
    intro k h5 hk
    interval_cases k
    · exact ⟨63809, by decide +kernel⟩
    · exact ⟨769, by decide +kernel⟩
    · exact ⟨191979222529, by decide +kernel⟩
    · exact ⟨685057, by decide +kernel⟩
    · exact ⟨15361, by decide +kernel⟩
    · exact ⟨12289, by decide +kernel⟩)
  have bR : 1024 ∣ n.factorization 9113387193240421672340993 := bound (j := 10) hn hR hL er (by norm_num) (by
    intro k h5 hk
    interval_cases k
    · exact ⟨192833, by decide +kernel⟩
    · exact ⟨641, by decide +kernel⟩
    · exact ⟨257, by decide +kernel⟩
    · exact ⟨94581377623553, by decide +kernel⟩
    · exact ⟨457845761, by decide +kernel⟩)
  have sP : 4096 ∣ n.factorization 2478250459649 ∨ ((2478250459649 ^ 2048 + 1) / 2) ∣ n :=
    source (j := 11) hn hP (by norm_num) (by norm_num) bP (by decide)
  have sR : 2048 ∣ n.factorization 9113387193240421672340993 ∨
      ((9113387193240421672340993 ^ 1024 + 1) / 2) ∣ n :=
    source (j := 10) hn hR (by norm_num) (by norm_num) bR (by decide)
  refine ⟨bP, bR, ?_, sP, sR⟩
  obtain ⟨X, hX, hX'⟩ := part (d := 2048) hP bP sP (by decide +kernel)
  obtain ⟨Y, hY, hY'⟩ := part (d := 1024) hR bR sR (by decide +kernel)
  have key := sizes X (Finset.mem_insert.mpr (hX'.imp id Finset.mem_singleton.mpr))
    Y (Finset.mem_insert.mpr (hY'.imp id Finset.mem_singleton.mpr))
  exact key.2.trans (Nat.le_of_dvd hn.2 (key.1.mul_dvd_of_dvd_of_dvd hX hY))

end OMAStep_E1052_R3_R3_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMAStep_E1052_R3_R3_R1_H1.leaf
