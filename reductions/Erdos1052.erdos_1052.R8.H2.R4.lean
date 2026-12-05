import OMAReductions.R_Erdos1052_erdos_1052_R8

/-!
# Erdős 1052: Wall's `v_2(n) ∈ {4, 5, 6}` Classification and 2-Adic/Euler Invariants (`R8.H2.R4`)

We reduce `OMA.R_Erdos1052_erdos_1052_R8.H2` (`4 ≤ padicValNat 2 n`) to `7 ≤ padicValNat 2 n`
enriched with the exact 2-adic valuation balance, the `2 ^ v_2(n) + 1` divisibility invariant on
the odd part, and the rational Euler-product identity, isolating Wall's exact Diophantine
classification `4 ≤ padicValNat 2 n ≤ 6 → n = 87360` as `H1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R4

open scoped BigOperators

/-- Wall's classification for `4 ≤ v_2(n) ≤ 6`: no unitary perfect number has `v_2(n) = 4` or `5`,
and `87360 = 2^6 * 3 * 5 * 7 * 13` is the unique unitary perfect number with `v_2(n) = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → padicValNat 2 n ≤ 6 →
    n = 87360

/-- Core: only finitely many unitary perfect numbers have `7 ≤ padicValNat 2 n`, equipped with
the odd-part seed divisibility, exact 2-adic valuation sum, and rational Euler product. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 7 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 ∧
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ((2 : ℚ) ^ (padicValNat 2 n + 1)) / ((2 : ℚ) ^ padicValNat 2 n + 1)}.Finite

lemma prime_pow_factorization_coprime {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ n.primeFactors) (hT : T ⊆ n.primeFactors) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p ^ n.factorization p) (∏ q ∈ T, q ^ n.factorization q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (hT hq)
  have hne : p ≠ q := fun h => Finset.disjoint_left.mp hd hp (h ▸ hq)
  exact ((hp'.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h)).pow_left _).pow_right _

lemma prod_primeFactors_eq_self {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'

lemma prod_powerset_eq_sum_unitary {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
  rw [Finset.prod_one_add]
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hmul : (∏ p ∈ S, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub,
        prod_primeFactors_eq_self hn]
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := ⟨_, hmul.symm⟩
    have hpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / (∏ p ∈ S, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p :=
      (congrArg (· / ∏ p ∈ S, p ^ n.factorization p) hmul.symm).trans
        (Nat.mul_div_cancel_left (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) hpos)
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hn.ne'⟩, ?_⟩
    rw [hdiv]
    exact prime_pow_factorization_coprime hSsub Finset.sdiff_subset Finset.disjoint_sdiff
  · intro S hS T hT hEq
    dsimp only at hEq
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    ext p
    constructor
    · intro hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hSsub hp)
      have he_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors (hSsub hp))
      have hdvdS : p ∣ ∏ q ∈ S, q ^ n.factorization q :=
        dvd_trans (dvd_pow_self p he_pos.ne') (Finset.dvd_prod_of_mem _ hp)
      rw [hEq] at hdvdS
      obtain ⟨q, hqT, hqp⟩ := hp_pr.prime.exists_mem_finset_dvd hdvdS
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hTsub hqT)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hqp)
      exact hpq ▸ hqT
    · intro hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hTsub hp)
      have he_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors (hTsub hp))
      have hdvdT : p ∣ ∏ q ∈ T, q ^ n.factorization q :=
        dvd_trans (dvd_pow_self p he_pos.ne') (Finset.dvd_prod_of_mem _ hp)
      rw [← hEq] at hdvdT
      obtain ⟨q, hqS, hqp⟩ := hp_pr.prime.exists_mem_finset_dvd hdvdT
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSsub hqS)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hqp)
      exact hpq ▸ hqS
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    refine ⟨d.primeFactors,
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn.ne')), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, d.factorization p = n.factorization p := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hsum : n.factorization p = d.factorization p + (n / d).factorization p := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hd_pos.ne' hq_pos.ne', Finsupp.add_apply]
      have hzero : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpnd
      omega
    calc
      ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := prod_primeFactors_eq_self hd_pos
  · intro S _
    rfl

lemma prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rcases hn with ⟨hsum, hpos⟩
  rw [prod_powerset_eq_sum_unitary hpos]
  have hmem_n : n ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_rfl, hpos.ne'⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
  have herase : (n.divisors.filter (fun d => d.Coprime (n / d))).erase n =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨hne, ⟨hdvd, _⟩, hcop⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hd_le : d ≤ n := Nat.le_of_dvd hpos hdvd
      exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hne⟩, hdvd, hcop⟩
    · rintro ⟨⟨_, hlt⟩, hdvd, hcop⟩
      exact ⟨ne_of_lt hlt, ⟨hdvd, hpos.ne'⟩, hcop⟩
  rw [← Finset.add_sum_erase _ _ hmem_n, herase, hsum, two_mul]

lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ∣ n := by
    have := pow_padicValNat_dvd (p := 2) (n := n)
    exact dvd_trans (dvd_pow_self 2 (by omega)) this
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn.2.ne'⟩

lemma padicValNat_two_eq_fac {n : ℕ} : padicValNat 2 n = n.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Nat.factorization_def n Nat.prime_two).symm

lemma two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hprod := prod_unitary_eq_two_mul hn
  have h2mem := two_mem_primeFactors hn ha
  have hfac2 : n.factorization 2 = padicValNat 2 n := padicValNat_two_eq_fac.symm
  have hdvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, hfac2, add_comm]
    exact dvd_mul_right _ _
  have hdvd_pow : 2 ^ padicValNat 2 n ∣ n := by
    rw [hfac2.symm]
    exact Nat.ordProj_dvd n 2
  have hsplit : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hdvd_pow]
  rw [hsplit] at hdvd_2n
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact Even.add_one (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  exact hcop.dvd_of_dvd_mul_left hdvd_2n

lemma sum_v2_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 := by
  have hprod := prod_unitary_eq_two_mul hn
  have h2mem := two_mem_primeFactors hn ha
  have hfac2 : n.factorization 2 = padicValNat 2 n := padicValNat_two_eq_fac.symm
  have hne_lhs : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hfac_lhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne_lhs, Finsupp.finsetSum_apply]
  have hfac_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2, add_comm]
  have hodd_term : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [hfac2]
    intro h2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp h2
    omega
  have hEq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    rw [← hfac_lhs, hprod, hfac_rhs]
  rw [← Finset.add_sum_erase _ _ h2mem, hodd_term, zero_add] at hEq
  exact hEq

lemma rat_euler_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ((2 : ℚ) ^ (padicValNat 2 n + 1)) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hprod := prod_unitary_eq_two_mul hn
  have h2mem := two_mem_primeFactors hn ha
  have hfac2 : n.factorization 2 = padicValNat 2 n := padicValNat_two_eq_fac.symm
  have hself := prod_primeFactors_eq_self hn.2
  have hq : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
    have hcast : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
        ((2 * (∏ p ∈ n.primeFactors, p ^ n.factorization p) : ℕ) : ℚ) := by
      rw [hprod, hself]
    simpa [Nat.cast_prod, Nat.cast_mul] using hcast
  have hnz_all : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hdiv_all : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hmul_eq : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
        (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) =
        2 * (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) := by
      rw [← Finset.prod_mul_distrib]
      calc
        ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) * ((p : ℚ) ^ n.factorization p)
            = ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              have hnz := hnz_all p hp
              rw [add_mul, one_mul, inv_mul_cancel₀ hnz, add_comm]
              push_cast
              ring
        _ = 2 * ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) := hq
        _ = 2 * ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) := by
              congr 1
              refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    have hprod_nz : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hnz_all
    exact mul_right_cancel₀ hprod_nz hmul_eq
  rw [← Finset.mul_prod_erase _ _ h2mem, hfac2] at hdiv_all
  have h2pow_nz : ((2 : ℚ) ^ padicValNat 2 n) ≠ 0 := by positivity
  have h2add_nz : ((2 : ℚ) ^ padicValNat 2 n + 1) ≠ 0 := by positivity
  have hfac_term : (1 + (((2 : ℚ) ^ padicValNat 2 n)⁻¹)) =
      ((2 : ℚ) ^ padicValNat 2 n + 1) / ((2 : ℚ) ^ padicValNat 2 n) := by
    field_simp [h2pow_nz]
  have h2cast : ((2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
  rw [h2cast, hfac_term] at hdiv_all
  rw [eq_div_iff h2add_nz]
  calc
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
        ((2 : ℚ) ^ padicValNat 2 n + 1)
        = (((2 : ℚ) ^ padicValNat 2 n + 1) / ((2 : ℚ) ^ padicValNat 2 n) *
            (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))) *
            ((2 : ℚ) ^ padicValNat 2 n) := by
          field_simp [h2pow_nz]
    _ = 2 * ((2 : ℚ) ^ padicValNat 2 n) := by rw [hdiv_all]
    _ = (2 : ℚ) ^ (padicValNat 2 n + 1) := by rw [pow_succ']

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8.H2 := by
  intro h1 h2
  have hfin : ({87360} : Set ℕ).Finite := Set.finite_singleton 87360
  refine (hfin.union h2).subset ?_
  rintro n ⟨hn, hge4⟩
  by_cases hle6 : padicValNat 2 n ≤ 6
  · left
    exact h1 n hn hge4 hle6
  · right
    have hge7 : 7 ≤ padicValNat 2 n := by omega
    have ha1 : 1 ≤ padicValNat 2 n := by omega
    exact ⟨hn, hge7, two_pow_add_one_dvd_odd_part hn ha1,
      sum_v2_odd_primes hn ha1, rat_euler_product hn ha1⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R4
