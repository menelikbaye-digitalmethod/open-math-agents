import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41
import Mathlib

lemma fac_prod_subset {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (p : ℕ) :
    (∏ q ∈ T, q ^ n.factorization q).factorization p =
      if p ∈ T then n.factorization p else 0 := by
  have hprime : ∀ q ∈ T, q.Prime := fun q hq => (Nat.mem_primeFactors.mp (hT hq)).1
  have hne : ∀ q ∈ T, q ^ n.factorization q ≠ 0 :=
    fun q hq => pow_ne_zero _ (hprime q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ T, (q ^ n.factorization q).factorization p =
      if p = q then n.factorization q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, (hprime q hq).factorization]
    simp [Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

lemma epos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
  have h : p ∈ n.factorization.support := by
    rw [Nat.support_factorization]; exact hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn.2
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  -- product expands to sum over subsets
  have hexpand : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ T ∈ n.primeFactors.powerset, ∏ q ∈ T, q ^ n.factorization q := by
    have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun p _ => by rw [add_comm]
    rw [h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    simp
  -- sum over subsets equals sum over unitary divisors
  have hbij : ∑ T ∈ n.primeFactors.powerset, ∏ q ∈ T, q ^ n.factorization q =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
    apply Finset.sum_bij (fun T _ => ∏ q ∈ T, q ^ n.factorization q)
    · -- maps into
      intro T hTmem
      have hT : T ⊆ n.primeFactors := Finset.mem_powerset.mp hTmem
      have hdecomp : (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) *
          (∏ q ∈ T, q ^ n.factorization q) = n := by
        rw [Finset.prod_sdiff hT, hprod_n]
      have hdvd : (∏ q ∈ T, q ^ n.factorization q) ∣ n :=
        ⟨∏ q ∈ n.primeFactors \ T, q ^ n.factorization q, by rw [mul_comm]; exact hdecomp.symm⟩
      have hpos : 0 < ∏ q ∈ T, q ^ n.factorization q :=
        Finset.prod_pos fun q hq => pow_pos (Nat.mem_primeFactors.mp (hT hq)).1.pos _
      have hdiv : n / (∏ q ∈ T, q ^ n.factorization q) =
          ∏ q ∈ n.primeFactors \ T, q ^ n.factorization q := by
        have h : n = (∏ q ∈ T, q ^ n.factorization q) *
            (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) := by
          rw [mul_comm]; exact hdecomp.symm
        have h2 := congrArg (fun m => m / (∏ q ∈ T, q ^ n.factorization q)) h
        rw [Nat.mul_div_cancel_left _ hpos] at h2
        exact h2
      have hcop : (∏ q ∈ T, q ^ n.factorization q).Coprime
          (n / (∏ q ∈ T, q ^ n.factorization q)) := by
        rw [hdiv, Nat.coprime_prod_left_iff]
        intro p hpT
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        have hqS : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hqT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        have hpS : p ∈ n.primeFactors := hT hpT
        have hpprime := (Nat.mem_primeFactors.mp hpS).1
        have hqprime := (Nat.mem_primeFactors.mp hqS).1
        have hpq : p ≠ q := fun h => hqT (h ▸ hpT)
        rw [Nat.coprime_pow_left_iff (epos hpS), Nat.coprime_pow_right_iff (epos hqS),
          hpprime.coprime_iff_not_dvd]
        intro hd
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hd)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
    · -- injective
      intro T hTmem U hUmem hEq
      have hT : T ⊆ n.primeFactors := Finset.mem_powerset.mp hTmem
      have hU : U ⊆ n.primeFactors := Finset.mem_powerset.mp hUmem
      ext p
      by_cases hpS : p ∈ n.primeFactors
      · have h1 : (∏ q ∈ T, q ^ n.factorization q).factorization p =
            (∏ q ∈ U, q ^ n.factorization q).factorization p := by rw [hEq]
        rw [fac_prod_subset hT, fac_prod_subset hU] at h1
        have he : 0 < n.factorization p := epos hpS
        by_cases hpT : p ∈ T <;> by_cases hpU : p ∈ U <;> simp [hpT, hpU] at h1 ⊢ <;> omega
      · have hpT : p ∉ T := fun h => hpS (hT h)
        have hpU : p ∉ U := fun h => hpS (hU h)
        simp [hpT, hpU]
    · -- surjective
      intro d hdmem
      have hd := Finset.mem_filter.mp hdmem
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
      have hcop : d.Coprime (n / d) := hd.2
      have hd0 : d ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hnd0 : n / d ≠ 0 := fun h => hn0 (by rw [← hmul, h, Nat.mul_zero])
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro q hq
        have hqm := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 hdvd, hn0⟩
      · -- show prod = d via factorization
        have hT : d.primeFactors ⊆ n.primeFactors := by
          intro q hq
          have hqm := Nat.mem_primeFactors.mp hq
          exact Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 hdvd, hn0⟩
        have hprod0 : (∏ q ∈ d.primeFactors, q ^ n.factorization q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq =>
            pow_ne_zero _ (Nat.mem_primeFactors.mp (hT hq)).1.ne_zero
        apply Nat.eq_of_factorization_eq hprod0 hd0
        intro p
        rw [fac_prod_subset hT]
        by_cases hpT : p ∈ d.primeFactors
        · rw [if_pos hpT]
          have hpm := Nat.mem_primeFactors.mp hpT
          have hposd : 0 < d.factorization p :=
            hpm.1.factorization_pos_of_dvd hd0 hpm.2.1
          have hgcd := Nat.factorization_gcd hd0 hnd0
          rw [hcop] at hgcd
          have hmin : min (d.factorization p) ((n / d).factorization p) = 0 := by
            have h2 := Finsupp.ext_iff.mp hgcd p
            simpa using h2.symm
          have hfac : n.factorization p = d.factorization p + (n / d).factorization p := by
            have h2 := Nat.factorization_mul hd0 hnd0 (a := d) (b := n / d)
            rw [hmul] at h2
            have h3 := Finsupp.ext_iff.mp h2 p
            simpa using h3
          omega
        · rw [if_neg hpT]
          have h : p ∉ d.factorization.support := by
            rw [Nat.support_factorization]; exact hpT
          exact (Finsupp.notMem_support_iff.mp h).symm
    · intro T _
      rfl
  -- proper unitary divisors are unitary divisors minus n
  have hproper : Erdos1052.properUnitaryDivisors n =
      (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Nat.mem_divisors, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hd1, hdlt⟩, hdvd, hcop⟩
      exact ⟨fun h => by omega, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, -⟩, hcop⟩
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn.2 hdvd) hdne
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)))
      exact ⟨⟨hd1, hdlt⟩, hdvd, hcop⟩
  have hnmem : n ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, ?_⟩
    rw [Nat.div_self hn.2]
    exact Nat.coprime_one_right n
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
    have h := Finset.sum_erase_add (n.divisors.filter (fun d => d.Coprime (n / d)))
      (fun d => d) hnmem
    rw [← hproper] at h
    rw [hn.1] at h
    omega
  rw [hexpand, hbij, hsum]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPm := Nat.mem_primeFactors.mp hP
  have hPprime : P.Prime := hPm.1
  have hPdvd : P ∣ n := hPm.2.1
  have hprod := prod_eq_two_mul hn
  have hPprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hrS, hrdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hrdiv
    rwa [add_comm] at hrdiv
  · right
    refine ⟨r, hrS, hr2, ?_, hrdiv⟩
    have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrS).1
    have he1 : 1 ≤ n.factorization r := epos hrS
    by_contra hlt
    have heq : n.factorization r = 1 := by omega
    rw [heq, pow_one] at hrdiv
    have hrge : 3 ≤ r := by
      have h := hrprime.two_le
      omega
    have hrle : r ≤ P := hmax r hrS
    have hrne : r ≠ P := by
      intro h
      rw [h] at hrdiv
      obtain ⟨k, hk⟩ := hrdiv
      rcases k with _ | k
      · simp at hk
      · rw [Nat.mul_succ] at hk
        have h1 : P ∣ 1 := ⟨k, by omega⟩
        have hle := Nat.le_of_dvd one_pos h1
        have hge := hPprime.two_le
        omega
    have hPeq : P = r + 1 := by
      have hle1 : r + 1 ≤ P := by omega
      have hle2 : P ≤ 1 + r := Nat.le_of_dvd (by omega) hrdiv
      omega
    have hPodd : Odd P := hPprime.odd_of_ne_two (by omega)
    have hrodd : Odd r := hrprime.odd_of_ne_two hr2
    obtain ⟨a, ha⟩ := hPodd
    obtain ⟨b, hb⟩ := hrodd
    omega
