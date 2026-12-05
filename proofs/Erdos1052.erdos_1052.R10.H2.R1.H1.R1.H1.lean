import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R10.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R10.H2.R1.H1.R1
-- Credit: @7fff-zip

/-!
The unitary divisor sum formula: the unitary divisors of `n > 0` (divisors `d` with
`gcd(d, n/d) = 1`) are exactly the products `∏_{p ∈ T} p ^ v_p(n)` over subsets `T` of the prime
factors of `n`, with distinct subsets giving distinct divisors. Summing over the powerset gives
`σ*(n) = ∏_{p^e ‖ n} (1 + p^e)`, so `n` is unitary perfect iff `0 < n` and this product is `2n`.
-/

namespace L4UnitarySigma

open Finset

/-- The full prime-power factorisation of a positive integer, as a product over its prime factors. -/
lemma prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

lemma factorization_ne_zero_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  rw [← Nat.support_factorization] at hp
  exact Finsupp.mem_support_iff.mp hp

lemma part_ne_zero {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    ∏ p ∈ T, p ^ n.factorization p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero

/-- The prime factors of the `T`-part of `n` are exactly `T`. -/
lemma primeFactors_part {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero (part_ne_zero hT)]
  constructor
  · rintro ⟨hq, hdvd⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    have hpq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hT hp))).mp
        (hq.dvd_of_dvd_pow hqp)
    exact hpq ▸ hp
  · intro hq
    refine ⟨Nat.prime_of_mem_primeFactors (hT hq), dvd_trans ?_ (dvd_prod_of_mem _ hq)⟩
    exact dvd_pow_self q (factorization_ne_zero_of_mem (hT hq))

/-- The `T`-part and the complementary part multiply to `n`. -/
lemma part_mul_compl {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p = n := by
  rw [mul_comm, prod_sdiff hT, prod_primeFactors_pow hn]

lemma part_coprime_compl {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ T, p ^ n.factorization p) (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨hqP, hqT⟩ := mem_sdiff.mp hq
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hT hp))
    (Nat.prime_of_mem_primeFactors hqP) (fun h => hqT (h ▸ hp))

/-- A unitary divisor `d` of `n` is the `T`-part of `n` for `T` the prime factors of `d`. -/
lemma part_of_unitary {n d : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) (hcop : d.Coprime (n / d)) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
  have hq0 : n / d ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hd0 h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.mpr h)
  have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ p ∣ n / d := fun h => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpd h)
    rw [← Nat.mul_div_cancel' hdn, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  rw [prod_congr rfl fun p hp => by rw [hfac p hp]]
  exact prod_primeFactors_pow hd0

/-- `σ*(n) = ∏_{p^e ‖ n} (1 + p^e)`: the proper unitary divisors plus `n` itself. -/
lemma unitary_sum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  set u : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p ^ n.factorization p with hu
  have himage : n.primeFactors.powerset.image u =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [mem_image, mem_powerset, mem_insert, Erdos1052.properUnitaryDivisors, mem_filter,
      mem_Ico]
    constructor
    · rintro ⟨T, hT, rfl⟩
      by_cases hTP : T = n.primeFactors
      · left
        rw [hTP]
        exact prod_primeFactors_pow hn0
      · right
        have hmul := part_mul_compl hn0 hT
        have hdvd : u T ∣ n := Dvd.intro _ hmul
        have hpos : 0 < u T := Nat.pos_of_ne_zero (part_ne_zero hT)
        have hne : u T ≠ n := by
          intro h
          apply hTP
          rw [← primeFactors_part hT]
          exact congrArg Nat.primeFactors h
        have hdiv : n / u T = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
          Nat.div_eq_of_eq_mul_right hpos hmul.symm
        refine ⟨⟨hpos, lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne⟩, hdvd, ?_⟩
        rw [hdiv]
        exact part_coprime_compl hT
    · rintro (rfl | ⟨⟨hd1, _⟩, hdn, hcop⟩)
      · exact ⟨d.primeFactors, subset_refl _, prod_primeFactors_pow hn0⟩
      · exact ⟨d.primeFactors, Nat.primeFactors_mono hdn hn0, part_of_unitary hn0 hdn hcop⟩
  have hinj : Set.InjOn u (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    rw [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
    rw [← primeFactors_part hS, ← primeFactors_part hT]
    exact congrArg Nat.primeFactors hST
  have hnotin : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have h1 : ∑ T ∈ n.primeFactors.powerset, u T = ∑ d ∈ n.primeFactors.powerset.image u, d :=
    (sum_image (f := fun d : ℕ => d) hinj).symm
  rw [himage, sum_insert hnotin] at h1
  rw [prod_one_add, add_comm]
  exact h1.symm

theorem unitary_perfect_iff (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  constructor
  · rintro ⟨hsum, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [← unitary_sum n hpos, hsum, two_mul]
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h := unitary_sum n hpos
    omega

end L4UnitarySigma

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1.H1 :=
  L4UnitarySigma.unitary_perfect_iff
