import OMAStatements.S_oeis_a112399
import Mathlib

namespace OMA.P_oeis_a112399

open scoped ArithmeticFunction.Moebius

private lemma moebius_mul_self_of_squarefree {d : ℕ} (hd : Squarefree d) :
    μ d * μ d = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd, ← pow_two, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma moebius_div_eq_mul {k d : ℕ} (hk : Squarefree k) (hd : d ∣ k) :
    μ (k / d) = μ k * μ d := by
  have hd_sf : Squarefree d := hk.squarefree_of_dvd hd
  have hcop : Nat.Coprime d (k / d) := by
    refine Nat.coprime_of_dvd' fun p hp hpd hpkd => ?_
    have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
    have hp2 : p * p ∣ k := by
      rw [← hmul]
      exact mul_dvd_mul hpd hpkd
    exact (hp.not_isUnit (hk p hp2)).elim
  have hmul_mu : μ k = μ d * μ (k / d) := by
    have h1 : d * (k / d) = k := Nat.mul_div_cancel' hd
    conv_lhs => rw [← h1]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hmul_mu, mul_comm (μ d), mul_assoc, moebius_mul_self_of_squarefree hd_sf, mul_one]

private lemma sum_moebius_divisors_eq (g : ℕ) (hg : 0 < g) :
    ∑ d ∈ g.divisors, μ d = if g = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hval := congrArg (fun f : ArithmeticFunction ℤ => f g) h
  rw [ArithmeticFunction.mul_apply] at hval
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] at hval
  have hrew :
      ∑ x ∈ g.divisorsAntidiagonal, μ x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
        ∑ d ∈ g.divisors, μ d := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (if b = 0 then (0 : ℤ) else 1))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hg
    have hq_ne : g / d ≠ 0 := by
      have hle : d ≤ g := Nat.le_of_dvd hg (Nat.dvd_of_mem_divisors hd)
      exact Nat.div_ne_zero_iff.2 ⟨hd_pos.ne', hle⟩
    simp [hq_ne]
  rw [hrew] at hval
  exact hval

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a112399.a n =
      ∑ d ∈ n.divisors with μ d ≠ 0,
        ∑ m ∈ Finset.Icc 1 (n / d) with Nat.Coprime m d, μ m := by
  classical
  set P : Finset (Σ _ : ℕ, ℕ) :=
    (n.divisors.filter fun d => μ d ≠ 0).sigma fun d =>
      (Finset.Icc 1 (n / d)).filter fun m => Nat.Coprime m d
  have hRHS :
      ∑ d ∈ n.divisors with μ d ≠ 0,
        ∑ m ∈ Finset.Icc 1 (n / d) with Nat.Coprime m d, μ m =
      ∑ p ∈ P, μ p.2 := by
    rw [Finset.sum_sigma']
  rw [hRHS]
  have hfib :
      ∑ p ∈ P, μ p.2 =
        ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ P with p.1 * p.2 = k, μ p.2 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hdn, _⟩, _⟩, ⟨⟨hm1, hmd⟩, _⟩⟩
    have hd1 : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos hdn (by omega)
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · nlinarith
    · have h1 : p.1 * p.2 ≤ p.1 * (n / p.1) := Nat.mul_le_mul_left p.1 hmd
      exact le_trans h1 (Nat.mul_div_le n p.1)
  rw [hfib]
  unfold OMA.S_oeis_a112399.a
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  by_cases hsf : Squarefree k
  · have hbij :
        ∑ p ∈ P with p.1 * p.2 = k, μ p.2 =
          ∑ d ∈ (Nat.gcd k n).divisors, μ (k / d) := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpP, hprod⟩
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hpP
        rw [Nat.mem_divisors]
        refine ⟨Nat.dvd_gcd ⟨p.2, hprod.symm⟩ hpP.1.1.1, ?_⟩
        exact (Nat.gcd_pos_of_pos_left n (by omega)).ne'
      · intro p₁ hp₁ p₂ hp₂ h
        dsimp only at h
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have hd1 : 0 < p₁.1 := by
          simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁
          exact Nat.pos_of_dvd_of_pos hp₁.1.1.1.1 (by omega)
        have hm : p₁.2 = p₂.2 := by
          have : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁.2, ← hp₂.2, h]
          exact Nat.eq_of_mul_eq_mul_left hd1 this
        exact Sigma.ext h (heq_of_eq hm)
      · intro d hd
        rw [Finset.mem_coe, Nat.mem_divisors] at hd
        have hdk : d ∣ k := dvd_trans hd.1 (Nat.gcd_dvd_left k n)
        have hdn : d ∣ n := dvd_trans hd.1 (Nat.gcd_dvd_right k n)
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
        have hd_sf : Squarefree d := hsf.squarefree_of_dvd hdk
        have hmu_ne : μ d ≠ 0 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf]
          exact pow_ne_zero _ (by norm_num)
        have hcop : Nat.Coprime (k / d) d := by
          refine Nat.coprime_of_dvd' fun q hq hqkd hqd => ?_
          have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
          have hq2 : q * q ∣ k := by
            rw [← hmul]
            exact mul_dvd_mul hqd hqkd
          exact (hq.not_isUnit (hsf q hq2)).elim
        have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd_pos
        have hkd_le : k / d ≤ n / d := Nat.div_le_div_right hk.2
        refine ⟨⟨d, k / d⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, Nat.mul_div_cancel' hdk⟩
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨⟨⟨hdn, by omega⟩, hmu_ne⟩, ⟨⟨hkd_pos, hkd_le⟩, hcop⟩⟩
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hd1 : 0 < p.1 := by
          simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
          exact Nat.pos_of_dvd_of_pos hp.1.1.1.1 (by omega)
        have hdiv : k / p.1 = p.2 := by
          rw [← hp.2, Nat.mul_div_cancel_left _ hd1]
        rw [hdiv]
    rw [hbij]
    have hmul_sum :
        ∑ d ∈ (Nat.gcd k n).divisors, μ (k / d) =
          μ k * ∑ d ∈ (Nat.gcd k n).divisors, μ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdk : d ∣ k := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left k n)
      exact moebius_div_eq_mul hsf hdk
    rw [hmul_sum, sum_moebius_divisors_eq _ (Nat.gcd_pos_of_pos_left n (by omega))]
    by_cases hcop : Nat.Coprime k n
    · simp [hcop]
    · simp [hcop]
  · have hmu_k : μ k = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
    have hLHS_zero : (if Nat.Coprime k n then μ k else 0) = 0 := by
      split_ifs <;> simp [hmu_k]
    rw [hLHS_zero]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpP, hprod⟩
    simp only [P, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hpP
    have hd_sf : Squarefree p.1 := by
      by_contra hns
      exact hpP.1.2 (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
    have hm_nsf : ¬ Squarefree p.2 := by
      intro hm_sf
      have hsf_prod : Squarefree (p.1 * p.2) :=
        (Nat.squarefree_mul hpP.2.2.symm).2 ⟨hd_sf, hm_sf⟩
      rw [hprod] at hsf_prod
      exact hsf hsf_prod
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm_nsf

private lemma rad_dvd_iff_primeFactors_subset {q n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a112399.rad q ∣ n ↔ q.primeFactors ⊆ n.primeFactors := by
  unfold OMA.S_oeis_a112399.rad
  constructor
  · intro hdvd p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ ∏ r ∈ q.primeFactors, r := Finset.dvd_prod_of_mem _ hp
    exact Nat.mem_primeFactors.2 ⟨hp_prime, dvd_trans hpdvd hdvd, by omega⟩
  · intro hsub
    have hprod_dvd : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ n) → (∏ r ∈ s, r) ∣ n := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hpr
        rw [Finset.prod_insert ha]
        have ha_pr := hpr a (Finset.mem_insert_self a s)
        have hs_pr : ∀ r ∈ s, r.Prime ∧ r ∣ n := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime a (∏ r ∈ s, r) := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          have hne : a ≠ r := fun h => ha (h ▸ hr)
          exact (Nat.coprime_primes ha_pr.1 (hs_pr r hr).1).2 hne
        exact hcop.mul_dvd_of_dvd_of_dvd ha_pr.2 (ih hs_pr)
    exact hprod_dvd q.primeFactors fun r hr =>
      ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors (hsub hr)⟩

private lemma split_by_primeFactors {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ k1 k2 : ℕ, 1 ≤ k1 ∧ 1 ≤ k2 ∧ k1 * k2 = k ∧
      k1.primeFactors ⊆ n.primeFactors ∧ Nat.Coprime k2 n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hcop : Nat.Coprime k n
    · exact ⟨1, k, le_rfl, hk, one_mul k, by simp, hcop⟩
    · have hg : 1 < Nat.gcd k n := by
        have hpos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left n (by omega)
        have hne : Nat.gcd k n ≠ 1 := hcop
        omega
      set p := (Nat.gcd k n).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd k n := Nat.minFac_dvd _
      have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_left k n)
      have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_right k n)
      have hlt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
      have hk1 : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp.pos
      obtain ⟨a, b, ha, hb, hab, hsub, hbcop⟩ := ih (k / p) hlt hk1
      refine ⟨p * a, b, by nlinarith [hp.two_le], hb, ?_, ?_, hbcop⟩
      · rw [mul_assoc, hab, Nat.mul_div_cancel' hpk]
      · intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), Finset.mem_union] at hr
        rcases hr with hrp | hra
        · have hr_eq : r = p := by
            have h1 := Nat.dvd_of_mem_primeFactors hrp
            have h2 := Nat.prime_of_mem_primeFactors hrp
            exact (Nat.prime_dvd_prime_iff_eq h2 hp).1 h1
          subst hr_eq
          exact Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
        · exact hsub hra

private lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a112399.a n =
      ∑ q ∈ Finset.Icc 1 n with OMA.S_oeis_a112399.rad q ∣ n,
        OMA.S_oeis_a112399.mertens (n / q) := by
  classical
  set P : Finset (Σ _ : ℕ, ℕ) :=
    ((Finset.Icc 1 n).filter fun q => OMA.S_oeis_a112399.rad q ∣ n).sigma fun q =>
      Finset.Icc 1 (n / q)
  have hRHS :
      ∑ q ∈ Finset.Icc 1 n with OMA.S_oeis_a112399.rad q ∣ n,
        OMA.S_oeis_a112399.mertens (n / q) =
      ∑ p ∈ P, μ p.2 := by
    unfold OMA.S_oeis_a112399.mertens
    rw [Finset.sum_sigma']
  rw [hRHS]
  have hfib :
      ∑ p ∈ P, μ p.2 =
        ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ P with p.1 * p.2 = k, μ p.2 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hq1, _⟩, _⟩, ⟨hm1, hmq⟩⟩
    rw [Finset.mem_Icc]
    refine ⟨by nlinarith, ?_⟩
    exact le_trans (Nat.mul_le_mul_left p.1 hmq) (Nat.mul_div_le n p.1)
  rw [hfib]
  unfold OMA.S_oeis_a112399.a
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨k1, k2, hk1, hk2, hprod, hsub1, hcop2⟩ := split_by_primeFactors hk.1 hn
  have hcop12 : Nat.Coprime k1 k2 := by
    refine Nat.coprime_of_dvd' fun r hr hr1 hr2 => ?_
    have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors (hsub1 (Nat.mem_primeFactors.2 ⟨hr, hr1, by omega⟩))
    exact (hr.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hr2 hrn)).elim
  have hbij :
      ∑ p ∈ P with p.1 * p.2 = k, μ p.2 =
        ∑ q ∈ k1.divisors, μ (k1 / q * k2) := by
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpP, hpprod⟩
      simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpP
      rw [Nat.mem_divisors]
      have hq_sub : p.1.primeFactors ⊆ n.primeFactors :=
        (rad_dvd_iff_primeFactors_subset hn).1 hpP.1.2
      have hq_cop2 : Nat.Coprime p.1 k2 := by
        refine Nat.coprime_of_dvd' fun r hr hrq hr2 => ?_
        have hrn : r ∣ n :=
          Nat.dvd_of_mem_primeFactors (hq_sub (Nat.mem_primeFactors.2 ⟨hr, hrq, by omega⟩))
        exact (hr.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hr2 hrn)).elim
      have hqk : p.1 ∣ k1 * k2 := by rw [hprod]; exact ⟨p.2, hpprod.symm⟩
      exact ⟨hq_cop2.dvd_of_dvd_mul_right hqk, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hq1 : 0 < p₁.1 := by
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp₁
        omega
      have hm : p₁.2 = p₂.2 := by
        have : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁.2, ← hp₂.2, h]
        exact Nat.eq_of_mul_eq_mul_left hq1 this
      exact Sigma.ext h (heq_of_eq hm)
    · intro q hq
      rw [Finset.mem_coe, Nat.mem_divisors] at hq
      have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hq.1 (by omega)
      have hqk : q ∣ k := by rw [← hprod]; exact dvd_mul_of_dvd_left hq.1 k2
      have hq_le_n : q ≤ n := le_trans (Nat.le_of_dvd (by omega) hqk) hk.2
      have hq_sub : q.primeFactors ⊆ n.primeFactors :=
        Finset.Subset.trans (Nat.primeFactors_mono hq.1 (by omega)) hsub1
      have hrad : OMA.S_oeis_a112399.rad q ∣ n :=
        (rad_dvd_iff_primeFactors_subset hn).2 hq_sub
      have hm_eq : q * (k1 / q * k2) = k := by
        rw [← mul_assoc, Nat.mul_div_cancel' hq.1, hprod]
      have hm1 : 1 ≤ k1 / q * k2 := by
        have h1 : 1 ≤ k1 / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq.1) (by omega)
        nlinarith
      have hm_le : k1 / q * k2 ≤ n / q := by
        have : q * (k1 / q * k2) ≤ n := by rw [hm_eq]; exact hk.2
        exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
      refine ⟨⟨q, k1 / q * k2⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, hm_eq⟩
      simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hq1, hq_le_n⟩, hrad⟩, ⟨hm1, hm_le⟩⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hq1 : 0 < p.1 := by
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
        omega
      have hqk1 : p.1 ∣ k1 := by
        rcases hp with ⟨hpP, hpprod⟩
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpP
        have hq_sub : p.1.primeFactors ⊆ n.primeFactors :=
          (rad_dvd_iff_primeFactors_subset hn).1 hpP.1.2
        have hq_cop2 : Nat.Coprime p.1 k2 := by
          refine Nat.coprime_of_dvd' fun r hr hrq hr2 => ?_
          have hrn : r ∣ n :=
            Nat.dvd_of_mem_primeFactors (hq_sub (Nat.mem_primeFactors.2 ⟨hr, hrq, by omega⟩))
          exact (hr.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hr2 hrn)).elim
        have hqk : p.1 ∣ k1 * k2 := by rw [hprod]; exact ⟨p.2, hpprod.symm⟩
        exact hq_cop2.dvd_of_dvd_mul_right hqk
      have hm_eq : p.2 = k1 / p.1 * k2 := by
        apply Nat.eq_of_mul_eq_mul_left hq1
        rw [hp.2, ← mul_assoc, Nat.mul_div_cancel' hqk1, hprod]
      rw [hm_eq]
  rw [hbij]
  have hmul :
      ∑ q ∈ k1.divisors, μ (k1 / q * k2) =
        μ k2 * ∑ d ∈ k1.divisors, μ d := by
    have hsplit :
        ∑ q ∈ k1.divisors, μ (k1 / q * k2) =
          μ k2 * ∑ q ∈ k1.divisors, μ (k1 / q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hcopq : Nat.Coprime (k1 / q) k2 :=
        hcop12.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq))
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopq, mul_comm]
    rw [hsplit]
    congr 1
    refine Finset.sum_nbij (fun q => k1 / q) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Nat.mem_divisors] at hq ⊢
      exact ⟨Nat.div_dvd_of_dvd hq.1, hq.2⟩
    · intro q₁ hq₁ q₂ hq₂ h
      dsimp only at h
      rw [Finset.mem_coe, Nat.mem_divisors] at hq₁ hq₂
      have h1 : q₁ * (k1 / q₁) = k1 := Nat.mul_div_cancel' hq₁.1
      have h2 : q₂ * (k1 / q₂) = k1 := Nat.mul_div_cancel' hq₂.1
      have hpos : 0 < k1 / q₁ :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hq₁.1) (Nat.pos_of_dvd_of_pos hq₁.1 (by omega))
      rw [← h] at h2
      exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
    · intro d hd
      rw [Finset.mem_coe, Nat.mem_divisors] at hd
      refine ⟨k1 / d, Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩), ?_⟩
      exact Nat.div_div_self hd.1 hd.2
    · intro _ _; rfl
  rw [hmul, sum_moebius_divisors_eq k1 (by omega)]
  by_cases hcop : Nat.Coprime k n
  · have hk1_eq : k1 = 1 := by
      by_contra hne
      set p := k1.minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpk1 : p ∣ k1 := Nat.minFac_dvd k1
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (hsub1 (Nat.mem_primeFactors.2 ⟨hp, hpk1, by omega⟩))
      have hpk : p ∣ k := by rw [← hprod]; exact dvd_mul_of_dvd_left hpk1 k2
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk hpn)
    have hk2_eq : k2 = k := by rw [← hprod, hk1_eq, one_mul]
    simp [hcop, hk1_eq, hk2_eq]
  · have hk1_ne : k1 ≠ 1 := by
      intro h1
      rw [h1, one_mul] at hprod
      rw [← hprod] at hcop
      exact hcop hcop2
    simp [hcop, hk1_ne]

private lemma main_proof :
    (∀ n, 1 ≤ n → OMA.S_oeis_a112399.a n = ∑ d ∈ n.divisors with μ d ≠ 0,
      ∑ m ∈ Finset.Icc 1 (n / d) with Nat.Coprime m d, μ m) ∧
    (∀ n, 1 ≤ n → OMA.S_oeis_a112399.a n = ∑ q ∈ Finset.Icc 1 n with OMA.S_oeis_a112399.rad q ∣ n,
      OMA.S_oeis_a112399.mertens (n / q)) :=
  ⟨part1, part2⟩

end OMA.P_oeis_a112399

theorem OMA.solution : type_of% @OMA.S_oeis_a112399.main :=
  OMA.P_oeis_a112399.main_proof
