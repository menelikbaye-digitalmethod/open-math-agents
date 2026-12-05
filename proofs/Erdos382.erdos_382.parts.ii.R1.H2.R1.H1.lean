import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

-- Independent finite witness: p = 1247209, product interval [p²-9, p²+3].
-- Every integer in the interval has all prime factors ≤ p.
-- Credit: @jaredwilder

private lemma small_divisor {q m bound : ℕ} (hq : q.Prime) (hd : q ∣ m)
    (factors : List ℕ) (hfac : m = factors.prod)
    (hsmall : ∀ a ∈ factors, 0 < a ∧ a ≤ bound) : q ≤ bound := by
  rw [hfac] at hd
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hsmall a ha).1 hqa).trans (hsmall a ha).2

private theorem independent_interval :
    Erdos382.LargestPrimeRepeated 1555530289672 1555530289684 := by
  let P : ℕ := ∏ m ∈ Finset.Icc 1555530289672 1555530289684, m
  have hnonzero : P ≠ 0 := by
    dsimp [P]
    exact Finset.prod_ne_zero_iff.2 fun m hm => by
      have hlo := (Finset.mem_Icc.mp hm).1
      omega
  have hp : Nat.Prime 1247209 := by norm_num
  have hsq : (1247209 : ℕ) ^ 2 ∣ P := by
    simpa [P] using
      (Finset.dvd_prod_of_mem (fun m : ℕ => m)
        (show (1247209 : ℕ) ^ 2 ∈ Finset.Icc 1555530289672 1555530289684 by norm_num))
  have hdiv : (1247209 : ℕ) ∣ P :=
    (dvd_pow_self 1247209 (by norm_num : (2 : ℕ) ≠ 0)).trans hsq
  have hpos : 0 < P := Nat.pos_of_ne_zero hnonzero
  have hlarge : 1 < P :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hdiv)
  have hbound : P.maxPrimeFac ≤ 1247209 := by
    have hq : P.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt P hlarge
    have hqdvd : P.maxPrimeFac ∣ P := Nat.maxPrimeFac_dvd
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1
        (by simpa [P] using hqdvd)
    have hmlo : 1555530289672 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmhi : m ≤ 1555530289684 := (Finset.mem_Icc.mp hm).2
    interval_cases m
    · exact small_divisor hq hqm [2,2,2,61,10223,311803] (by norm_num) (by decide)
    · exact small_divisor hq hqm [223,69761,99991] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,3,19,29,47,1933,5179] (by norm_num) (by decide)
    · exact small_divisor hq hqm [5,5,23,3889,695621] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,2,11,59,199,199,15131] (by norm_num) (by decide)
    · exact small_divisor hq hqm [3,3,3,7,13,197,487,6599] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,409,139487,13633] (by norm_num) (by decide)
    · exact small_divisor hq hqm [1039,30881,48481] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,2,2,2,3,5,157,331,124721] (by norm_num) (by decide)
    · exact small_divisor hq hqm [1247209,1247209] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,17,352589,129757] (by norm_num) (by decide)
    · exact small_divisor hq hqm [3,41,97,3691,35323] (by norm_num) (by decide)
    · exact small_divisor hq hqm [2,2,7,7,93103,85243] (by norm_num) (by decide)
  have hmax : P.maxPrimeFac = 1247209 :=
    Nat.maxPrimeFac_eq_of_dvd_of_le P 1247209 hpos hp hdiv hbound
  unfold Erdos382.LargestPrimeRepeated
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  change P.maxPrimeFac ^ 2 ∣ P
  rw [hmax]
  exact hsq

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1 := by
  intro k hk hK
  refine ⟨1555530289672, 1555530289684, independent_interval, ?_⟩
  omega

