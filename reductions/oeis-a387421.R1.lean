import OMAStatements.S_oeis_a387421
import Mathlib

/-!
# Powerful perfect numbers and the square cofactor in Euler's theorem

An equality case is precisely a perfect number with no prime factor of
exponent one. The Euclid–Euler argument excludes even perfect numbers.
For an odd perfect number in Euler form we prove the equivalence with
the square-cofactor divisibility condition from Dris (2017), Lemma 1.1.

The three Euclid–Euler lemmas below adapt the pinned Mathlib Archive file
Wiedijk100Theorems/PerfectNumbers.lean, copyright 2020 Aaron Anderson,
under the Apache License 2.0. The odd Euler-form proof adapts the merged
Math.SE 468037 reduction-step proof by @ppleskov, @marcusbuffett and
@rodolfoquint (PRs 26760 and 37514).
-/
-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a387421_R1

open ArithmeticFunction Finset OMA.S_oeis_a387421
open scoped sigma

private theorem pp_dvd_of_ne_zero {k : ℕ} (hk : k ≠ 0) : pp k ∣ k := by
  refine ⟨∏ p ∈ k.primeFactors.filter (fun p => ¬1 < k.factorization p), p ^ k.factorization p, ?_⟩
  unfold pp
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_factorization_pow_eq_self hk).symm

private theorem pp_eq_self_iff {k : ℕ} (hk : k ≠ 0) :
    pp k = k ↔ ∀ p : ℕ, p.Prime → p ∣ k → k.factorization p ≠ 1 := by
  constructor
  · intro he p hp hd
    have hpp : p ∣ pp k := by rw [he]; exact hd
    unfold pp at hpp
    obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpp
    obtain ⟨hqmem, hqexp⟩ := Finset.mem_filter.mp hq
    have heq : p = q := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hqmem)).mp
      (hp.dvd_of_dvd_pow hdiv) |>.resolve_left hp.ne_one
    simpa [heq] using hqexp.ne'
  · intro h
    have hall : k.primeFactors.filter (fun p => 1 < k.factorization p) = k.primeFactors := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have := hprime.factorization_pos_of_dvd hk hd
      have := h p hprime hd
      omega
    rw [pp, hall]
    exact Nat.prod_factorization_pow_eq_self hk

private theorem sigma_eq_twice_pp_iff_perfect {k : ℕ} (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k = 2 * pp k ↔ k.Perfect ∧ pp k = k := by
  have hperfect := Nat.perfect_iff_sum_divisors_eq_two_mul hk
  rw [← ArithmeticFunction.sigma_one_apply] at hperfect
  constructor
  · intro h
    have he : pp k = k := by
      by_contra hne
      have hnot1 : k ≠ 1 := by rintro rfl; simp [pp] at hne
      have hsum : 1 ≤ ∑ d ∈ k.properDivisors, d := Finset.single_le_sum
        (fun (d : ℕ) _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega))
      have hgt : k < ArithmeticFunction.sigma 1 k := by
        rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      obtain ⟨m, hm⟩ := pp_dvd_of_ne_zero hk.ne'
      have hm2 : 2 ≤ m := by
        by_contra! h_small
        interval_cases m
        · rw [Nat.mul_zero] at hm
          omega
        · rw [Nat.mul_one] at hm
          exact hne hm.symm
      have := Nat.mul_le_mul_left (pp k) hm2
      omega
    rw [he] at h
    exact ⟨hperfect.mpr h, he⟩
  · rintro ⟨h, he⟩
    simpa [he] using hperfect.mp h

private theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

private theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's theorem that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
private theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]


private theorem even_perfect_has_exponent_one {k : ℕ} (he : Even k) (hp : k.Perfect) :
    ∃ p : ℕ, p.Prime ∧ k.factorization p = 1 := by
  obtain ⟨j, hprime, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hp
  refine ⟨mersenne (j + 1), hprime, ?_⟩
  have hc : (mersenne (j + 1)).Coprime (2 ^ j) :=
    (Odd.coprime_two_right (by simp)).pow_right j
  have hnd := hprime.coprime_iff_not_dvd.mp hc
  rw [Nat.factorization_mul (by positivity) hprime.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, hprime.factorization_self, zero_add]

private theorem euler_odd_perfect (N : ℕ) (hN : Odd N) (hp : N.Perfect) :
    ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧ N = q ^ k * m ^ 2 := by
  have geom_mod4 (p : ℕ) (a : ℕ) :
      (p % 4 = 1 → (∑ i ∈ range (a + 1), p ^ i) % 4 = (a + 1) % 4) ∧
      (p % 4 = 3 → (∑ i ∈ range (a + 1), p ^ i) % 4 = if a % 2 = 0 then 1 else 0) := by
    induction a with
    | zero => simp
    | succ a ih =>
      obtain ⟨ih1, ih3⟩ := ih
      constructor
      · intro hp
        rw [Finset.sum_range_succ, Nat.add_mod, ih1 hp, Nat.pow_mod, hp, one_pow]
        omega
      · intro hp
        rw [Finset.sum_range_succ, Nat.add_mod, ih3 hp, Nat.pow_mod, hp]
        rcases Nat.even_or_odd (a + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h9 : 3 ^ (a + 1) % 4 = 1 := by
            rw [ht, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
          rw [h9]; split_ifs <;> omega
        · have h9 : 3 ^ (a + 1) % 4 = 3 := by
            rw [ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
          rw [h9]; split_ifs <;> omega


  let EulerClaim (n : ℕ) : Prop :=
    Odd n →
      (σ 1 n % 2 = 1 → ∃ m, n = m ^ 2) ∧
      (σ 1 n % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
        n = q ^ k * m ^ 2)

  have euler_prime_pow (p a : ℕ) (hp : p.Prime) (ha : 0 < a) : EulerClaim (p ^ a) := by
    intro hodd
    have hpo : Odd p := (Nat.odd_pow_iff ha.ne').mp hodd
    rw [sigma_one_apply_prime_pow hp]
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨t, ht⟩ := hpo; omega
    obtain ⟨g1, g3⟩ := geom_mod4 p a
    constructor
    · intro h2
      have hae : a % 2 = 0 := by
        rcases h4 with h | h
        · have := g1 h; omega
        · have := g3 h; split_ifs at this <;> omega
      exact ⟨p ^ (a / 2), by rw [← pow_mul]; congr 1; omega⟩
    · intro h2
      rcases h4 with h | h
      · have := g1 h
        exact ⟨p, a, 1, hp, h, by omega, Nat.coprime_one_right p, by simp⟩
      · have := g3 h; split_ifs at this <;> omega

  have euler_mul (a b : ℕ) (hab : a.Coprime b) (ha : EulerClaim a) (hb : EulerClaim b) :
      EulerClaim (a * b) := by
    intro hodd
    have hao : Odd a := Nat.Odd.of_mul_left hodd
    have hbo : Odd b := Nat.Odd.of_mul_right hodd
    obtain ⟨a1, a2⟩ := ha hao
    obtain ⟨b1, b2⟩ := hb hbo
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    constructor
    · intro h
      obtain ⟨hsa, hsb⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr h)
      obtain ⟨m, rfl⟩ := a1 (Nat.odd_iff.mp hsa)
      obtain ⟨m', rfl⟩ := b1 (Nat.odd_iff.mp hsb)
      exact ⟨m * m', by ring⟩
    · intro h
      have hm : (σ 1 a % 4 = 2 ∧ σ 1 b % 2 = 1) ∨ (σ 1 a % 2 = 1 ∧ σ 1 b % 4 = 2) := by
        have e := h
        rw [Nat.mul_mod] at e
        have ra : σ 1 a % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have rb : σ 1 b % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have ka : σ 1 a % 2 = σ 1 a % 4 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
        have kb : σ 1 b % 2 = σ 1 b % 4 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
        rw [ka, kb]
        interval_cases (σ 1 a % 4) <;> interval_cases (σ 1 b % 4) <;> simp_all
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨q, k, m, hq, hq4, hk4, hqm, rfl⟩ := a2 h1
        obtain ⟨m', rfl⟩ := b1 h2
        refine ⟨q, k, m * m', hq, hq4, hk4, ?_, by ring⟩
        refine Nat.Coprime.mul_right hqm ?_
        have hk : 0 < k := by omega
        have hqa : q ∣ q ^ k * m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self q hk.ne') _
        exact (hab.of_dvd_left hqa).of_dvd_right (dvd_pow_self _ (by decide))
      · obtain ⟨m', rfl⟩ := a1 h1
        obtain ⟨q, k, m, hq, hq4, hk4, hqm, rfl⟩ := b2 h2
        refine ⟨q, k, m' * m, hq, hq4, hk4, ?_, by ring⟩
        refine Nat.Coprime.mul_right ?_ hqm
        have hk : 0 < k := by omega
        have hqb : q ∣ q ^ k * m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self q hk.ne') _
        exact (hab.symm.of_dvd_left hqb).of_dvd_right (dvd_pow_self _ (by decide))

  have euler_claim : ∀ n, EulerClaim n := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p a hp ha => exact euler_prime_pow p a hp ha
    | zero => intro h; exact absurd h (by decide)
    | one =>
      intro _
      refine ⟨fun _ => ⟨1, rfl⟩, fun h => ?_⟩
      simp at h
    | coprime a b _ _ hab ha hb => exact euler_mul a b hab ha hb
  have hpos : 0 < N := hp.2
  have hs : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp
  refine (euler_claim N hN).2 ?_
  rw [hs]
  obtain ⟨t, ht⟩ := hN
  omega

private theorem coprime_sigma_prime_power {q : ℕ} (hq : q.Prime) (a : ℕ) :
    q.Coprime (sigma 1 (q^a)) := by
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ', pow_zero]
  apply (Nat.coprime_add_iff_right ?_).mpr (Nat.coprime_one_right _)
  exact Finset.dvd_sum fun i _ => dvd_pow_self q (by omega : i+1 ≠ 0)

private theorem perfect_sigma_split {q a m : ℕ} (hqm : q.Coprime m)
    (hN : (q^a*m^2).Perfect) : sigma 1 (q^a) * sigma 1 (m^2) = 2*(q^a*m^2) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime ((hqm.pow_left a).pow_right 2),
    sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN

private theorem euler_power_dvd_sigma {q a m : ℕ} (hq : q.Prime) (hqm : q.Coprime m)
    (hN : (q^a*m^2).Perfect) : q^a ∣ sigma 1 (m^2) := by
  apply ((coprime_sigma_prime_power hq a).pow_left a).dvd_of_dvd_mul_left
  rw [perfect_sigma_split hqm hN]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private theorem dris_forward {q a m : ℕ} (hq : q.Prime) (ha : 0 < a) (hqm : q.Coprime m)
    (hN : (q^a*m^2).Perfect) (hdiv : sigma 1 (m^2) ∣ q*m^2) : a = 1 := by
  have hpow : q^a ∣ q*m^2 := (euler_power_dvd_sigma hq hqm hN).trans hdiv
  have hsmall : q^a ∣ q := ((hqm.pow_left a).pow_right 2).dvd_of_dvd_mul_right hpow
  have hl : a ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (by simpa using hsmall)
  omega

private theorem dris_iff {q a m : ℕ} (hq : q.Prime) (ho : Odd q) (ha : 0 < a)
    (hqm : q.Coprime m) (hN : (q^a*m^2).Perfect) : sigma 1 (m^2) ∣ q*m^2 ↔ a = 1 := by
  refine ⟨dris_forward hq ha hqm hN, ?_⟩
  rintro rfl
  have hsplit := perfect_sigma_split hqm hN
  have hs : sigma 1 (q^1) = 1 + q := by rw [sigma_one_apply_prime_pow hq]; simp [Finset.sum_range_succ]
  rw [hs, pow_one] at hsplit
  obtain ⟨t, ht⟩ := ho
  refine ⟨t+1, ?_⟩
  nlinarith [show 1+q = 2*(t+1) by omega]

private theorem exponent_one_at_euler_prime {q a m : ℕ}
    (hq : q.Prime) (hm : m ≠ 0) (hcop : q.Coprime m) :
    (q^a * m^2).factorization q = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop)]
  simp

private theorem index_one_of_single_exponent {q a m p : ℕ}
    (hq : q.Prime) (hm : m ≠ 0) (hcop : q.Coprime m)
    (hp : (q^a*m^2).factorization p = 1) : a = 1 := by
  by_cases heq : p = q
  · subst p
    rwa [exponent_one_at_euler_prime hq hm hcop] at hp
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_of_ne heq,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at hp
  omega

private theorem sigma_square_prod {m : ℕ} (hm : m ≠ 0) :
    sigma 1 (m ^ 2) = ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm),
    Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
  simp [Nat.factorization_pow, Finsupp.smul_apply]

private theorem euler_sigma_square_factorization {q a m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q.Coprime m) (hN : (q ^ a * m ^ 2).Perfect) :
    (sigma 1 (m ^ 2)).factorization q = a := by
  have hm : m ≠ 0 := by rintro rfl; simpa using hN.2
  have hsplit := perfect_sigma_split hqm hN
  have hc := coprime_sigma_prime_power hq a
  have hq2' : ¬q ∣ 2 := fun h => hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
  have hpow := pow_ne_zero a hq.ne_zero
  have hm2 := pow_ne_zero 2 hm
  have hval := congrArg (fun z : ℕ => z.factorization q) hsplit
  simp only [Nat.factorization_mul (sigma_pos 1 _ hpow).ne' (sigma_pos 1 _ hm2).ne',
    Nat.factorization_mul (by decide : 2 ≠ 0) (mul_ne_zero hpow hm2),
    Nat.factorization_mul hpow hm2, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2',
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hc),
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqm), smul_zero,
    zero_add, add_zero] at hval
  simpa [hq.factorization_self] using hval

private theorem not_sq_dvd_prod_of_unique {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (h₁ : (s.filter fun i => q ∣ f i).card ≤ 1)
    (h₂ : ∀ i ∈ s, ¬q^2 ∣ f i) : ¬q^2 ∣ ∏ i ∈ s, f i := by
  intro hsq
  have hdiv : q ∣ ∏ i ∈ s, f i := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq
  have hq' : Prime q := Nat.prime_iff.mp hq
  obtain ⟨i, hi, hqi⟩ := (hq'.dvd_finsetProd_iff f).mp hdiv
  have hrest : q.Coprime (∏ j ∈ s.erase i, f j) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨j, hj, hqj⟩ := (hq'.dvd_finsetProd_iff f).mp h
    have heq := Finset.card_le_one_iff.mp h₁
      (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj, hqj⟩) (Finset.mem_filter.mpr ⟨hi,hqi⟩)
    exact (Finset.ne_of_mem_erase hj) heq
  rw [← s.mul_prod_erase f hi] at hsq
  exact h₂ i hi ((hrest.pow_left 2).dvd_of_dvd_mul_right hsq)

private theorem not_sq_dvd_prod_iff_unique {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) :
    (¬q^2 ∣ ∏ i ∈ s, f i) ↔ (s.filter fun i => q ∣ f i).card ≤ 1 ∧ ∀ i ∈ s, ¬q^2 ∣ f i := by
  refine ⟨fun h => ⟨?_, fun i hi hsq => h (hsq.trans (Finset.dvd_prod_of_mem f hi))⟩,
    fun ⟨hu,hs⟩ => not_sq_dvd_prod_of_unique hq s f hu hs⟩
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨hi, hqi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hqj⟩ := Finset.mem_filter.mp hj
  by_contra hne
  apply h
  have hrest : q ∣ ∏ k ∈ s.erase i, f k := hqj.trans (Finset.dvd_prod_of_mem f
    (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩))
  rw [pow_two, ← s.mul_prod_erase f hi]
  exact Nat.mul_dvd_mul hqi hrest

/-- On an odd perfect number in Euler form, the two catalog inequalities differ
exactly when the divisor-sum condition on the square cofactor fails. -/
private theorem euler_cofactor_criterion {q a m : ℕ} (hq : q.Prime) (ho : Odd q)
    (ha : 0 < a) (hc : q.Coprime m) (hp : (q^a*m^2).Perfect) :
    (sigma 1 (q^a*m^2) ≠ 2 * pp (q^a*m^2)) ↔ sigma 1 (m^2) ∣ q*m^2 := by
  have hm : m ≠ 0 := by
    rintro rfl
    simpa using hp.2
  rw [dris_iff hq ho ha hc hp]
  constructor
  · intro hdiff
    by_contra hne
    apply hdiff
    apply (sigma_eq_twice_pp_iff_perfect hp.2).mpr
    refine ⟨hp, (pp_eq_self_iff hp.2.ne').mpr ?_⟩
    intro p _ _ hpval
    exact hne (index_one_of_single_exponent hq hm hc hpval)
  · intro h1 he
    have hpp := ((sigma_eq_twice_pp_iff_perfect hp.2).mp he).2
    have hd : q ∣ q^a*m^2 := dvd_mul_of_dvd_left (dvd_pow_self q ha.ne') _
    exact ((pp_eq_self_iff hp.2.ne').mp hpp q hq hd) ((exponent_one_at_euler_prime hq hm hc).trans h1)

/-- A bad catalog equality on an Euler-form perfect number is equivalent to either
two different contributing prime powers or a repeated contribution from one. -/
private theorem euler_local_criterion {q a m : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha : 0 < a) (hc : q.Coprime m) (hp : (q^a*m^2).Perfect) :
    (sigma 1 (q^a*m^2) ≠ 2 * pp (q^a*m^2)) ↔
      (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p^(2*m.factorization p)))).card ≤ 1 ∧
      ∀ p ∈ m.primeFactors, ¬ q^2 ∣ sigma 1 (p^(2*m.factorization p)) := by
  have hm : m ≠ 0 := by rintro rfl; simpa using hp.2
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  rw [euler_cofactor_criterion hq hqodd ha hc hp, dris_iff hq hqodd ha hc hp,
    ← not_sq_dvd_prod_iff_unique hq, ← sigma_square_prod hm,
    hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero 2 hm)).ne',
    euler_sigma_square_factorization hq (by omega) hc hp]
  omega

/-- At most one of the prime powers in the square cofactor contributes the Euler prime. -/
def H1 : Prop := ∀ q a m : ℕ, q.Prime → q % 4 = 1 → a % 4 = 1 → q.Coprime m →
  Odd (q^a*m^2) → (q^a*m^2).Perfect →
    (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p^(2*m.factorization p)))).card ≤ 1

/-- Each individual divisor sum in the square cofactor contributes at most one
factor of the Euler prime. -/
def H2 : Prop := ∀ q a m : ℕ, q.Prime → q % 4 = 1 → a % 4 = 1 → q.Coprime m →
  Odd (q^a*m^2) → (q^a*m^2).Perfect →
    ∀ p ∈ m.primeFactors, ¬ q^2 ∣ sigma 1 (p^(2*m.factorization p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387421.main := by
  intro hunique hsimple
  ext k
  constructor
  · rintro ⟨hk, hle⟩
    refine ⟨hk, lt_of_le_of_ne hle ?_⟩
    intro heq
    obtain ⟨hp, hpp⟩ := (sigma_eq_twice_pp_iff_perfect hk).mp heq.symm
    by_cases he : Even k
    · obtain ⟨p, hprime, hval⟩ := even_perfect_has_exponent_one he hp
      have hpd : p ∣ k := by
        by_contra hneg
        rw [Nat.factorization_eq_zero_of_not_dvd hneg] at hval
        omega
      exact ((pp_eq_self_iff hp.2.ne').mp hpp p hprime hpd) hval
    · have ho := Nat.not_even_iff_odd.mp he
      obtain ⟨q, a, m, hq, hq4, ha4, hc, rfl⟩ := euler_odd_perfect k ho hp
      apply ((euler_local_criterion hq hq4 (by omega) hc hp).mpr ?_) heq.symm
      exact ⟨hunique q a m hq hq4 ha4 hc ho hp, hsimple q a m hq hq4 ha4 hc ho hp⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨hk, hlt.le⟩

end OMA.R_oeis_a387421_R1
