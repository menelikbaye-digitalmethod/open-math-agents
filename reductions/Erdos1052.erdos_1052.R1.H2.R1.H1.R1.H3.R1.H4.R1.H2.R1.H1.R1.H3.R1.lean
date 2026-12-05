import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-!
# Five repeated odd primes in the 17 branch of Erdős 1052

Assume that n is unitary perfect, that 3 does not divide n, that the exponent
of 2 is at least 10, that 17 is a repeated prime, and that 18913 and 184417
divide n. Then at least five different odd prime squares divide n.

The divisor-sum identity gives two alternatives from the odd factors of
18913 + 1 and 184417 + 1. If at most four odd primes repeat, these alternatives
leave two triples, a small list of quadruples, and two families containing a
variable prime r. For each support, the ancestor's chain inequality bounds the
contribution of simple primes by a product over roots q. Every odd prime
factor of q+1 is in the repeated support. We enumerate the allowed small
values of (q+1)/2 and bound the remaining reciprocal sum by a finite Euler
product. Each resulting upper bound for the abundancy is strictly less than 2.

The remaining two questions ask whether the repeated-prime count is uniformly
bounded and whether the exponent of 2 is bounded for each fixed count.
Taking the maximum over the possible counts recovers the original target.

The chain inequality is the ancestor's master_gen. The membership alternatives
also occur in the sibling eight_mod_sixteen. The smooth-sum lemmas below are
credited at their definitions.
-/

namespace OMA.SmallRepeatedPrimes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem simple_mod_of_three_free {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 := by
  intro p hp _ hsimple
  have h0 : p % 3 ≠ 0 := fun h => hn3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
  by_contra hne
  have hd : 3 ∣ 1 + p ^ n.factorization p := by rw [hsimple, pow_one]; omega
  exact hn3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hp hd))

theorem count_le {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S.card ≤ padicValNat 2 n + 1 := by
  have sub : S ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    obtain ⟨hprime, h2, hd⟩ := (hS p).mp hp
    have hpn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn.2.ne'⟩, h2⟩
  exact (Finset.card_le_card sub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)

end OMA.SmallRepeatedPrimes

namespace OMA.SmallRepeatedPrimes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem forced_choices {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (ha : 18913 ∣ n) (hb : 184417 ∣ n) :
    (7 ∈ S ∨ 18913 ∈ S) ∧ (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have single {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (habsent : p ∉ S) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn0 hd
    have hsmall : ¬ 2 ≤ n.factorization p :=
      fun h => habsent ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have repeated {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hmod : p % 3 ≠ 1) :
      p ∈ S := by
    by_contra h
    exact hmod (hsimple p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩) hp2 (single hp hp2 hd h))
  constructor
  · by_cases h : 18913 ∈ S
    · exact Or.inr h
    · have he := single (by norm_num : Nat.Prime 18913) (by decide) ha h
      have hpf : 18913 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, ha, hn0⟩
      have hsrc : 7 ^ 2 ∣ 1 + 18913 ^ n.factorization 18913 := by rw [he]; norm_num
      exact Or.inl ((hS 7).mpr ⟨by norm_num, by decide, dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc)⟩)
  · by_cases h : 184417 ∈ S
    · exact Or.inl h
    · have he := single (by norm_num : Nat.Prime 184417) (by decide) hb h
      have hpf : 184417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hb, hn0⟩
      have hsrc41 : 41 ∣ 1 + 184417 ^ n.factorization 184417 := by rw [he]; norm_num
      have hsrc173 : 173 ∣ 1 + 184417 ^ n.factorization 184417 := by rw [he]; norm_num
      exact Or.inr ⟨repeated (by norm_num) (by decide) (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc41)) (by decide),
        repeated (by norm_num) (by decide) (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc173)) (by decide)⟩

theorem classify_four {S : Finset ℕ} (h17 : 17 ∈ S) (hfirst : 7 ∈ S ∨ 18913 ∈ S)
    (hsecond : 184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) (habsent : 184417 ∉ S)
    (hcard : S.card ≤ 4) : S = {7, 17, 41, 173} ∨ S = {17, 41, 173, 18913} := by
  obtain ⟨h41, h173⟩ := hsecond.resolve_left habsent
  rcases hfirst with h7 | h18913
  · have sub : ({7, 17, 41, 173} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h7 (And.intro h17 (And.intro h41 h173))
    exact Or.inl (Finset.eq_of_subset_of_card_le sub (by simpa using hcard)).symm
  · have sub : ({17, 41, 173, 18913} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h17 (And.intro h41 (And.intro h173 h18913))
    exact Or.inr (Finset.eq_of_subset_of_card_le sub (by simpa using hcard)).symm

theorem extend_triple {A S : Finset ℕ} (hsub : A ⊆ S) (hA : A.card = 3) (hcard : S.card ≤ 4)
    (hprime : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S) (h3 : 3 ∉ S) :
    S = A ∨ ∃ r : ℕ, r ∉ A ∧ r.Prime ∧ 5 ≤ r ∧ S = insert r A := by
  by_cases heq : S = A
  · exact Or.inl heq
  · have hlt : A.card < S.card := lt_of_not_ge fun h => heq (Finset.eq_of_subset_of_card_le hsub h).symm
    obtain ⟨r, hr, hrA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hp := hprime r hr
    have hmin := hp.two_le
    have hne2 : r ≠ 2 := fun he => h2 (he ▸ hr)
    have hne3 : r ≠ 3 := fun he => h3 (he ▸ hr)
    have hne4 : r ≠ 4 := by rintro rfl; norm_num at hp
    have cI : (insert r A).card = 4 := by rw [Finset.card_insert_of_notMem hrA, hA]
    have subI : insert r A ⊆ S := Finset.insert_subset_iff.mpr ⟨hr, hsub⟩
    exact Or.inr ⟨r, hrA, hp, by omega, (Finset.eq_of_subset_of_card_le subI (by simpa only [cI] using hcard)).symm⟩


end OMA.SmallRepeatedPrimes

namespace Erdos1052RepeatedSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance master_gen one_add_le_B)

-- Apply the ancestor's chain-product inequality to the exact set of repeated odd primes.
theorem root_witness {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ (1025 / 1024) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) *
        ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hn0 := hn.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hps
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hps ((hS p).2 ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have E := kernel_balance hn h2 hs
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hp, hp2, hsq⟩ := (hS p).1 h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩, h⟩
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ ∏ z ∈ S, z ^ n.factorization z → r ∈ S := by
    intro r hr hd
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  have hKpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos fun p hp => pow_pos ((hS p).1 hp).1.pos _
  obtain ⟨L, hLP, hleaf, hineq⟩ := master_gen hP hK hKpos E
    (fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => False.elim (h rfl))
  have hratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      (∏ p ∈ S, p ^ n.factorization p : ℕ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hpp, _, hsq⟩ := (hS p).1 hp
    have he := (hpp.pow_dvd_iff_le_factorization hn0).1 hsq
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ hp1 he
    have hpositive : (0 : ℚ) < p := by linarith
    have hpos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := pow_pos hpositive _
    rw [add_div, div_self hpos.ne']
    linarith [one_div_le_one_div_of_le (pow_pos hpositive 2) hpow]
  have hbinary : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hp := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hm
    norm_num at hp
    linarith [one_div_le_one_div_of_le (show (0 : ℚ) < 1024 by norm_num) hp]
  refine ⟨L, ?_, hineq.trans ?_⟩
  · intro q hq
    have hqP := hLP hq
    obtain ⟨he, hns⟩ := Finset.mem_filter.mp hqP
    have hpf := Finset.mem_of_mem_erase he
    have hq2 := (hP q hqP).2
    refine ⟨(hP q hqP).1, hq2, hmod q hpf hq2 (hs q hpf hq2 hns), hns, ?_⟩
    intro c hc
    by_cases hc2 : c = 2
    · simp [hc2]
    · exact Finset.mem_insert_of_mem (hleaf q hq c (Nat.prime_of_mem_primeFactors hc) hc2 (Nat.dvd_of_mem_primeFactors hc))
  · apply mul_le_mul_of_nonneg_right (mul_le_mul hbinary hratio (by positivity) (by norm_num))
    apply Finset.prod_nonneg
    intro q hq
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hLP hq)).1.two_le
    exact div_nonneg (by linarith) (by linarith)

end Erdos1052RepeatedSupport

namespace Erdos1052Tail

-- The following three lemmas are from Erdos1052C7 in reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


theorem product_le_disjoint (L S C : Finset ℕ) (B : ℕ) (δ : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hL : ∀ q ∈ L, B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ S)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ S)
    (hsep : ∀ q ∈ L, (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) :
    ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 1 / (1 - δ) := by
  let half (q : ℕ) := (q + 1) / 2
  have hx (q : ℕ) (hq : q ∈ L) : 2 * half q = q + 1 := by
    obtain ⟨_, heven, _⟩ := hL q hq
    exact Nat.mul_div_cancel' heven
  have hinj : ∀ u ∈ L, ∀ v ∈ L, half u = half v → u = v := by
    intro u hu v hv eq
    have hu' := hx u hu
    have hv' := hx v hv
    rw [eq] at hu'
    omega
  have disj : Disjoint C (L.image half) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht'
    exact hsep q hq ht
  have hs := smooth_recip S hS (C ∪ L.image half) (by
    intro t ht
    rcases Finset.mem_union.mp ht with hc | hl
    · obtain ⟨hpos, hsupp⟩ := hC t hc
      exact ⟨hpos.ne', fun r hr hd => hsupp (Nat.mem_primeFactors.mpr ⟨hr, hd, hpos.ne'⟩)⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      have he := hx q hq
      refine ⟨by omega, fun r hr hd => (hL q hq).2.2 ?_⟩
      apply Nat.mem_primeFactors.mpr
      refine ⟨hr, ?_, by omega⟩
      rw [← he]
      exact hd.trans (dvd_mul_left _ _))
  rw [Finset.sum_union disj, Finset.sum_image hinj] at hs
  let c : ℚ := ((B : ℚ) + 2) / B
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (q : ℕ) (hq : q ∈ L) :
      2 / ((q : ℚ) - 1) ≤ c * (1 / (half q : ℚ)) := by
    have hqℕ : B + 1 ≤ q := (hL q hq).1
    have hqℚ : (B : ℚ) + 1 ≤ q := by exact_mod_cast hqℕ
    have he : 2 * (half q : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hx q hq
    have ht : 0 < (half q : ℚ) := by linarith
    dsimp [c]
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) ht)]
    nlinarith [congrArg (fun x : ℚ => (B : ℚ) * x) he]
  have hsum : (∑ q ∈ L, 2 / ((q : ℚ) - 1)) ≤ δ := by
    calc
      _ ≤ ∑ q ∈ L, c * (1 / (half q : ℚ)) := Finset.sum_le_sum hpoint
      _ = c * ∑ q ∈ L, 1 / (half q : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ c * ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ δ := hδ
  have hp (q : ℕ) (hq : q ∈ L) : (0 : ℚ) < (q : ℚ) - 1 := by
    have ht := (hL q hq).1
    have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    linarith
  have heq : (∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    field_simp [(hp q hq).ne']
    ring
  rw [heq, le_div_iff₀ (by linarith)]
  have hprod : 0 ≤ ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => by have := hp q hq; positivity
  have hbig := one_sub_sum_mul_prod_le L (fun q => 2 / ((q : ℚ) - 1))
    (fun q hq => by have := hp q hq; positivity)
  calc
    _ = (1 - δ) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := mul_comm _ _
    _ ≤ (1 - ∑ q ∈ L, 2 / ((q : ℚ) - 1)) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hprod
    _ ≤ 1 := hbig

theorem excluded (S C Q : Finset ℕ) (B : ℕ) (δ K : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ insert 2 S)
    (hQ : ∀ q ∈ Q, 1 < q)
    (hcover : ∀ q : ℕ, q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ S →
      (q + 1).primeFactors ⊆ insert 2 S → q ∉ Q → B < q ∧ (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ insert 2 S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) (hK : 0 ≤ K)
    (hnum : K * (∏ q ∈ Q, ((q : ℚ) + 1) / ((q : ℚ) - 1)) * (1 / (1 - δ)) < 2)
    (hwit : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))) : False := by
  obtain ⟨L, hroot, htwo⟩ := hwit
  let β : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ {q : ℕ} (hq : 1 < q) : 1 ≤ β q := by
    have hq' : (1 : ℚ) < q := by exact_mod_cast hq
    unfold β
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ Q) β
  have hsmall : L.filter (fun q => q ∈ Q) ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hsmall_le := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsmall
    (fun q hq => (zero_le_one.trans (hβ (hQ q (hsmall hq)))))
    (fun q hq _ => hβ (hQ q hq))
  have htail (q : ℕ) (hq : q ∈ L.filter (fun q => q ∉ Q)) :
      B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ insert 2 S ∧ (q + 1) / 2 ∉ C := by
    obtain ⟨hqL, hqQ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hne, hm, hns, hsupp⟩ := hroot q hqL
    obtain ⟨hlt, hnc⟩ := hcover q hp hne hm hns hsupp hqQ
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne
    exact ⟨hlt, by omega, hsupp, hnc⟩
  have htail_le := product_le_disjoint (L.filter (fun q => q ∉ Q)) (insert 2 S) C B δ
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hm
                    · exact Nat.prime_two
                    · exact hS _ hm) hB
    (fun q hq => ⟨(htail q hq).1, (htail q hq).2.1, (htail q hq).2.2.1⟩)
    hC (fun q hq => (htail q hq).2.2.2) hδ hδ1
  change (2 : ℚ) ≤ K * ∏ q ∈ L, β q at htwo
  rw [← hsplit] at htwo
  have htail0 : 0 ≤ ∏ q ∈ L.filter (fun q => q ∉ Q), β q := by
    apply Finset.prod_nonneg
    intro q hq
    exact zero_le_one.trans (hβ (hroot q (Finset.mem_filter.mp hq).1).1.one_lt)
  have hQ0 : 0 ≤ ∏ q ∈ Q, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ (hQ q hq))
  have hab := mul_le_mul hsmall_le htail_le htail0 hQ0
  have hh := htwo.trans (mul_le_mul_of_nonneg_left hab hK)
  exact (not_lt_of_ge hh) (mul_assoc K _ _ ▸ hnum)



end Erdos1052Tail

namespace Erdos1052SupportNumbers

private theorem finite_root_cover {F S C Q : Finset ℕ} {B d : ℕ}
    (hf : F ⊆ S) (hs : ∀ p ∈ S, p ∈ F ∨ d ≤ p)
    (small : ∀ i : Fin (B+1), let q := i.val; q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ F →
       (∀ p ∈ (q+1).primeFactors, p ∈ insert 2 F ∨ d ≤ p) → q ∈ Q)
    (half : ∀ t ∈ C, let q := 2*t-1; q.Prime → q % 3 = 1 → q ∉ F → q ∈ Q)
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hm : q % 3 = 1) (hF : q ∉ S)
    (hpf : (q+1).primeFactors ⊆ insert 2 S) (nout : q ∉ Q) : B < q ∧ (q+1)/2 ∉ C := by
  have noF : q ∉ F := fun h => hF (hf h)
  constructor
  · by_contra! hb
    apply nout
    apply small ⟨q, by omega⟩ hq h2 hm noF
    intro p hp
    rcases Finset.mem_insert.mp (hpf hp) with rfl | hp'
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact (hs p hp').imp_left (fun ht => Finset.mem_insert_of_mem ht)
  · intro hi
    have odd := (hq.odd_of_ne_two h2)
    obtain ⟨k,hk⟩ := odd
    have he : 2*((q+1)/2)-1=q := by omega
    have hh := half _ hi
    dsimp only at hh
    rw [he] at hh
    exact nout (hh hq hm noF)

private theorem contradiction_of_certificate (S F C Q : Finset ℕ) (B d : ℕ) (E V δ : ℚ)
    (hp : ∀ p ∈ S, p.Prime) (hf : F ⊆ S) (hs : ∀ p ∈ S, p ∈ F ∨ d ≤ p)
    (hB : 2 ≤ B)
    (hC : ∀ t ∈ C, 0<t ∧ t.primeFactors ⊆ insert 2 F) (hQ : ∀ q∈Q, 1<q)
    (small : ∀ i : Fin (B+1), let q := i.val; q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ F →
       (∀ p ∈ (q+1).primeFactors, p ∈ insert 2 F ∨ d ≤ p) → q ∈ Q)
    (half : ∀ t ∈ C, let q := 2*t-1; q.Prime → q % 3 = 1 → q ∉ F → q ∈ Q)
    (hEuler : (∏ z ∈ insert 2 S, (z:ℚ)/((z:ℚ)-1)) ≤ E)
    (hpref : (1025/1024 : ℚ)*(∏ z∈S, (1+1/(z:ℚ)^2)) ≤ V)
    (hδ : (((B:ℚ)+2)/B)*(E-∑ t∈C, 1/(t:ℚ)) ≤ δ) (hδ1 : δ<1)
    (hV : 0≤V) (hnumeric : V*(∏ q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)))*(1/(1-δ))<2)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply Erdos1052Tail.excluded S C Q B δ V hp hB
  · intro t ht
    obtain ⟨htpos, hsup⟩ := hC t ht
    exact ⟨htpos, hsup.trans (Finset.insert_subset_insert _ hf)⟩
  · exact hQ
  · exact finite_root_cover hf hs small half
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hEuler _) ?_) hδ
    positivity
  · exact hδ1
  · exact hV
  · exact hnumeric
  · obtain ⟨L, hL, hab⟩ := w
    refine ⟨L, hL, hab.trans (mul_le_mul_of_nonneg_right hpref (Finset.prod_nonneg (fun q hq => ?_)))⟩
    have hl : (1:ℚ) < q := by exact_mod_cast (hL q hq).1.one_lt
    exact div_nonneg (by positivity) (by linarith)

private theorem augmented_products {F : Finset ℕ} {r : ℕ} (hr : 13≤r) (hF : r∉F) :
    (∏ z ∈ insert 2 (insert r F), (z:ℚ)/((z:ℚ)-1)) ≤
         (13/12 : ℚ)*(∏ z ∈ insert 2 F, (z:ℚ)/((z:ℚ)-1)) ∧
    (1025/1024 : ℚ)*(∏ z∈insert r F, (1+1/(z:ℚ)^2)) ≤
         (1025/1024)*(1+1/(13:ℚ)^2)*(∏ z∈F, (1+1/(z:ℚ)^2)) := by
  have hq : (13:ℚ) ≤ r := by exact_mod_cast hr
  have h2 : r ∉ insert 2 F := by simp [hF, show r ≠ 2 by omega]
  have hratio : (r:ℚ)/((r:ℚ)-1) ≤ 13/12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsq : (13:ℚ)^2 ≤ (r:ℚ)^2 := by nlinarith [mul_nonneg (by linarith : 0≤(r:ℚ)-13) (by linarith : 0≤(r:ℚ)+13)]
  have hinv : 1/(r:ℚ)^2 ≤ 1/(13:ℚ)^2 := by
    exact one_div_le_one_div_of_le (by norm_num) hsq
  constructor
  · rw [Finset.insert_comm 2 r F, Finset.prod_insert h2]
    apply mul_le_mul_of_nonneg_right hratio
    apply Finset.prod_nonneg
    intro z hz
    by_cases ha : z=0
    · simp [ha]
    · have hz1 : (1:ℚ) ≤ z := by exact_mod_cast (show 1≤z by omega)
      exact div_nonneg (by positivity) (by linarith)
  · rw [Finset.prod_insert hF, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hinv _) (by norm_num))
    exact Finset.prod_nonneg (fun z _ => by positivity)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem triple_7
    (hp : ∀ p ∈ ({17, 184417, 7} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({17, 184417, 7} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({17, 184417, 7} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({17, 184417, 7} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({17, 184417, 7} : Finset ℕ) ({17, 184417, 7} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16} : Finset ℕ)
    ({13, 31} : Finset ℕ) 31 10000 (1290919/520704 : ℚ) (63183515530015625/61646127213840512 : ℚ) (349/1000 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extra_7_5
    (hp : ∀ p ∈ ({5, 17, 184417, 7} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({5, 17, 184417, 7} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({5, 17, 184417, 7} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({5, 17, 184417, 7} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({5, 17, 184417, 7} : Finset ℕ) ({5, 17, 184417, 7} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 25, 28, 32, 34, 35, 40, 49, 50, 56, 64, 68, 70, 80, 85, 98, 100, 112, 119, 125, 128, 136, 140, 160, 170, 175, 196, 200} : Finset ℕ)
    ({13, 19, 31, 67, 79, 97, 127, 139, 199, 223, 271, 349} : Finset ℕ) 399 10000 (6454595/2082816 : ℚ) (32855428075608125/30823063606920256 : ℚ) (127/1000 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extra_7_11
    (hp : ∀ p ∈ ({11, 17, 184417, 7} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({11, 17, 184417, 7} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({11, 17, 184417, 7} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({11, 17, 184417, 7} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({11, 17, 184417, 7} : Finset ℕ) ({11, 17, 184417, 7} : Finset ℕ)
    ({1, 2, 4, 7, 8, 11, 14, 16, 17, 22, 28, 32, 34} : Finset ℕ)
    ({13, 31, 43, 67} : Finset ℕ) 69 10000 (14200109/5207040 : ℚ) (3854194447330953125/3729590696437350976 : ℚ) (73/250 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem large_7 {r : ℕ} (hr : 13≤r) (hF : r∉({17, 184417, 7} : Finset ℕ))
    (hp : ∀ p ∈ (insert r ({17, 184417, 7} : Finset ℕ)), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ (insert r ({17, 184417, 7} : Finset ℕ)) ∧
        (q+1).primeFactors ⊆ insert 2 (insert r ({17, 184417, 7} : Finset ℕ))) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈(insert r ({17, 184417, 7} : Finset ℕ)), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  obtain ⟨euler, pref⟩ := augmented_products (F := ({17, 184417, 7} : Finset ℕ)) hr hF
  apply contradiction_of_certificate (insert r ({17, 184417, 7} : Finset ℕ)) ({17, 184417, 7} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 49, 56, 64, 68, 98, 112, 119, 128, 136} : Finset ℕ)
    ({13, 31, 67, 97, 127, 223, 271} : Finset ℕ) 24 13 (16781947/6248448 : ℚ) (315917577650078125/306417514680560192 : ℚ) (29/100 : ℚ) hp
  · exact Finset.subset_insert _ _
  · intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl | h
    · exact Or.inr hr
    · exact Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact euler.trans (by decide +kernel)
  · exact pref.trans (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem triple_18913
    (hp : ∀ p ∈ ({17, 184417, 18913} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({17, 184417, 18913} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({17, 184417, 18913} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({17, 184417, 18913} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({17, 184417, 18913} : Finset ℕ) ({17, 184417, 18913} : Finset ℕ)
    ({1, 2, 4, 8} : Finset ℕ)
    ({7} : Finset ℕ) 23 10000 (3487878721/1641259008 : ℚ) (452016854064119423740625/450018702595190809350272 : ℚ) (34/125 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extra_18913_5
    (hp : ∀ p ∈ ({5, 17, 184417, 18913} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({5, 17, 184417, 18913} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({5, 17, 184417, 18913} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({5, 17, 184417, 18913} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({5, 17, 184417, 18913} : Finset ℕ) ({5, 17, 184417, 18913} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 16, 17, 20, 25, 32, 34, 40, 50, 64, 68, 80, 85, 100, 125, 128, 136} : Finset ℕ)
    ({7, 19, 31, 67, 79, 127, 199, 271} : Finset ℕ) 279 10000 (17439393605/6565036032 : ℚ) (235048764113342100345125/225009351297595404675136 : ℚ) (39/500 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extra_18913_7
    (hp : ∀ p ∈ ({7, 17, 184417, 18913} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({7, 17, 184417, 18913} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({7, 17, 184417, 18913} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({7, 17, 184417, 18913} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({7, 17, 184417, 18913} : Finset ℕ) ({7, 17, 184417, 18913} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16} : Finset ℕ)
    ({13, 31} : Finset ℕ) 31 10000 (24415151047/9847554048 : ℚ) (11300421351602985593515625/11025458213582174829081664 : ℚ) (349/1000 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extra_18913_11
    (hp : ∀ p ∈ ({11, 17, 184417, 18913} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({11, 17, 184417, 18913} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({11, 17, 184417, 18913} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({11, 17, 184417, 18913} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({11, 17, 184417, 18913} : Finset ℕ) ({11, 17, 184417, 18913} : Finset ℕ)
    ({1, 2, 4, 8, 11, 16, 17} : Finset ℕ)
    ({7, 31} : Finset ℕ) 39 10000 (38366665931/16412590080 : ℚ) (27573028097911284848178125/27226131507009043965691456 : ℚ) (33/125 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem large_18913 {r : ℕ} (hr : 13≤r) (hF : r∉({17, 184417, 18913} : Finset ℕ))
    (hp : ∀ p ∈ (insert r ({17, 184417, 18913} : Finset ℕ)), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ (insert r ({17, 184417, 18913} : Finset ℕ)) ∧
        (q+1).primeFactors ⊆ insert 2 (insert r ({17, 184417, 18913} : Finset ℕ))) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈(insert r ({17, 184417, 18913} : Finset ℕ)), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  obtain ⟨euler, pref⟩ := augmented_products (F := ({17, 184417, 18913} : Finset ℕ)) hr hF
  apply contradiction_of_certificate (insert r ({17, 184417, 18913} : Finset ℕ)) ({17, 184417, 18913} : Finset ℕ)
    ({1, 2, 4, 8, 16, 17, 32, 34, 64, 68} : Finset ℕ)
    ({7, 31, 67, 127} : Finset ℕ) 24 13 (45342423373/19695108096 : ℚ) (2260084270320597118703125/2236857668781977846476352 : ℚ) (233/1000 : ℚ) hp
  · exact Finset.subset_insert _ _
  · intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl | h
    · exact Or.inr hr
    · exact Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact euler.trans (by decide +kernel)
  · exact pref.trans (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem four_7
    (hp : ∀ p ∈ ({7, 17, 41, 173} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({7, 17, 41, 173} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({7, 17, 41, 173} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({7, 17, 41, 173} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({7, 17, 41, 173} : Finset ℕ) ({7, 17, 41, 173} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34} : Finset ℕ)
    ({13, 31, 67} : Finset ℕ) 69 10000 (844067/330240 : ℚ) (27818703125/27124772416 : ℚ) (257/1000 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem four_17
    (hp : ∀ p ∈ ({17, 41, 173, 18913} : Finset ℕ), p.Prime)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ ({17, 41, 173, 18913} : Finset ℕ) ∧
        (q+1).primeFactors ⊆ insert 2 ({17, 41, 173, 18913} : Finset ℕ)) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈({17, 41, 173, 18913} : Finset ℕ), (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply contradiction_of_certificate ({17, 41, 173, 18913} : Finset ℕ) ({17, 41, 173, 18913} : Finset ℕ)
    ({1, 2, 4, 8, 16} : Finset ℕ)
    ({7, 31} : Finset ℕ) 31 10000 (2280548453/1040916480 : ℚ) (199015875663528125/198011707183084096 : ℚ) (27/100 : ℚ) hp
  · exact Finset.Subset.rfl
  · exact fun _ h => Or.inl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

end Erdos1052SupportNumbers

namespace Erdos1052SupportNumbers

-- Exclude every support left by the prime-divisibility classification.
theorem at_least_five {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S) (h3 : 3 ∉ S)
    (h17 : 17 ∈ S) (hfirst : 7 ∈ S ∨ 18913 ∈ S) (hsecond : 184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S))
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
      (q+1).primeFactors ⊆ insert 2 S) ∧
      (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (((q:ℚ)+1)/((q:ℚ)-1)))) : 5 ≤ S.card := by
  by_contra! small
  have hc : S.card ≤ 4 := by omega
  by_cases hab : 184417 ∈ S
  · have types {r : ℕ} (hr : 5≤r) (hpr : r.Prime) : r=5 ∨ r=7 ∨ r=11 ∨ 13≤r := by
      by_contra! h
      obtain ⟨h5,h7,h11,h13⟩ := h
      interval_cases r <;> first | omega | norm_num at hpr
    rcases hfirst with hw | hw
    · have sub : ({17, 184417, 7} : Finset ℕ) ⊆ S := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h17 (And.intro hab hw)
      rcases OMA.SmallRepeatedPrimes.extend_triple sub (by decide) hc hp h2 h3 with rfl | ⟨r,hrf,hpr,hr,rfl⟩
      · exact triple_7 hp w
      · rcases types hr hpr with rfl | rfl | rfl | hbig
        · exact extra_7_5 hp w
        · exact hrf (by decide)
        · exact extra_7_11 hp w
        · exact large_7 hbig hrf hp w
    · have sub : ({17, 184417, 18913} : Finset ℕ) ⊆ S := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h17 (And.intro hab hw)
      rcases OMA.SmallRepeatedPrimes.extend_triple sub (by decide) hc hp h2 h3 with rfl | ⟨r,hrf,hpr,hr,rfl⟩
      · exact triple_18913 hp w
      · rcases types hr hpr with rfl | rfl | rfl | hbig
        · exact extra_18913_5 hp w
        · exact extra_18913_7 hp w
        · exact extra_18913_11 hp w
        · exact large_18913 hbig hrf hp w
  · rcases OMA.SmallRepeatedPrimes.classify_four h17 hfirst hsecond hab hc with rfl | rfl
    · exact four_7 hp w
    · exact four_17 hp w

end Erdos1052SupportNumbers

namespace Erdos1052RepeatedSupport

theorem five_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hn3 : ¬ 3 ∣ n)
    (ha : 10 ≤ padicValNat 2 n) (h17 : 17 ∈ S) (hx : 18913 ∣ n) (hy : 184417 ∣ n) :
    5 ≤ S.card := by
  have hsimple := OMA.SmallRepeatedPrimes.simple_mod_of_three_free hn hn3
  obtain ⟨hfirst, hsecond⟩ := OMA.SmallRepeatedPrimes.forced_choices hn hS hsimple hx hy
  apply Erdos1052SupportNumbers.at_least_five (fun p hp => ((hS p).1 hp).1)
    (fun h => ((hS 2).1 h).2.1 rfl) _ h17 hfirst hsecond (root_witness hn hS ha hsimple)
  intro h3
  exact hn3 ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).1 h3).2.2)

end Erdos1052RepeatedSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- The first open question bounds the number of repeated odd primes uniformly.
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    (7 ∈ S ∨ 18913 ∈ S) → (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) →
    S.card ≤ C

-- The second asks for a bound on the binary exponent at each fixed count k.
def H2 : Prop := ∀ k : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    (7 ∈ S ∨ 18913 ∈ S) → (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) →
    S.card = k → padicValNat 2 n ≤ A

-- Both residual claims are necessary as well. The divisor-sum identity gives
-- one factor of 2 for every odd prime divisor of n.
theorem converse (sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := sol
  constructor
  · refine ⟨A + 1, ?_⟩
    intro n hn S hS h5 hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy _ _
    exact (OMA.SmallRepeatedPrimes.count_le hn hS).trans (by have h := hA n hn S hS (by omega) hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy; omega)
  · intro k
    refine ⟨A, ?_⟩
    intro n hn S hS h5 hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy _ _ _
    exact hA n hn S hS (by omega) hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨C, hC⟩ hfixed
  unfold H2 at hfixed
  choose A hA using hfixed
  refine ⟨(Finset.range (C + 1)).sup A, ?_⟩
  intro n hn S hS hcard hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy
  have hchoices := OMA.SmallRepeatedPrimes.forced_choices hn hS hsimple hx hy
  have hfive := Erdos1052RepeatedSupport.five_repeated hn hS hthree (show 10 ≤ padicValNat 2 n by omega) h17 hx hy
  have hle := hC n hn S hS hfive hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy hchoices.1 hchoices.2
  have hlocal := hA S.card n hn S hS hfive hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy hchoices.1 hchoices.2 rfl
  exact hlocal.trans (Finset.le_sup (f := A) (Finset.mem_range.mpr (by omega : S.card < C + 1)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
