import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# 2-adic residue class and seed-divisor rigidity on multi-prime non-admissible cores

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3` (bounding `padicValNat 2 n` over unitary
perfect numbers with at least two repeated odd primes forming a non-admissible set `S`) by
splitting on `padicValNat 2 n mod 4` and deriving the forced small prime divisors and modular
congruences on every prime dividing `2 ^ padicValNat 2 n + 1`.

For every unitary perfect number `n` with `2 ≤ S.card`:
1. `1 ≤ padicValNat 2 n` (`n` is even) and the exact 2-adic budget holds:
   `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`.
2. Splitting on `a = padicValNat 2 n mod 4`:
   - `H1` (`Odd a`): `3 ∣ 2^a + 1`, hence `3 ∣ n`, and `¬ 5 ∣ 2^a + 1`.
   - `H2` (`a % 4 = 2`): `5 ∣ 2^a + 1`, hence `5 ∣ n`, `¬ 3 ∣ 2^a + 1`, and every prime
     `q ∣ 2^a + 1` satisfies `q % 4 = 1` (since `2^(a/2)` has order `4` in `(ZMod q)ˣ`).
   - `H3` (`4 ∣ a`): `4 ≤ a`, `¬ 3 ∣ 2^a + 1`, `¬ 5 ∣ 2^a + 1`, and every prime `q ∣ 2^a + 1`
     satisfies `q % 8 = 1` (since `2^(a/4)` has order `8` in `(ZMod q)ˣ`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

open scoped Classical

/-- Odd 2-adic exponent branch on multi-prime non-admissible cores: `3 ∣ 2^a + 1`, `3 ∣ n`, and
`¬ 5 ∣ 2^a + 1`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

/-- `2 mod 4` 2-adic exponent branch on multi-prime non-admissible cores: `5 ∣ 2^a + 1`, `5 ∣ n`,
`¬ 3 ∣ 2^a + 1`, and every prime dividing `2^a + 1` is `1 mod 4`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    padicValNat 2 n ≤ A

/-- `0 mod 4` 2-adic exponent branch on multi-prime non-admissible cores: `4 ≤ a`, neither `3` nor
`5` divides `2^a + 1`, and every prime dividing `2^a + 1` is `1 mod 8`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

lemma prod_eq_two_mul_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn

lemma one_le_two_val_of_card_ge_two {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : 2 ≤ S.card) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hp_prime, hp2, hp2d⟩ := (hS p).mp hpS
  obtain ⟨hq_prime, hq2, hq2d⟩ := (hS q).mp hqS
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2d, hpos.ne'⟩
  have hq_mem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2d, hpos.ne'⟩
  have hbal := prod_eq_two_mul_up hn
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp_mem
    · exact hq_mem
  have h4dvd : 4 ∣ 2 * n := by
    rw [← hbal]
    have hprod := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
      (fun r => 1 + r ^ n.factorization r) hsub
    rw [Finset.prod_pair hpq] at hprod
    have hdp : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hp_prime.odd_of_ne_two hp2).pow.add_one
    have hdq : 2 ∣ 1 + q ^ n.factorization q := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hq_prime.odd_of_ne_two hq2).pow.add_one
    exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hdp hdq).trans hprod
  have h2n : 2 ^ 1 ∣ n := by
    rw [pow_one]
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hpos.ne').mp h2n

lemma two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal := prod_eq_two_mul_up hn
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hlhs := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, h2fac] at hlhs
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem]
    at hlhs
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h2
    have := (Nat.dvd_add_iff_left hd).mpr h2
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hlhs
  omega

lemma mod_four_of_dvd_two_pow_even_add_one {q a : ℕ} (hq : q.Prime) (ha : 2 ≤ a)
    (heven : Even a) (hdvd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := heven
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (k + k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (k + k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, show k * 2 = k + k by omega]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
  have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using hneg)
  have hu4 : u ^ 4 = 1 := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu2]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 2 ≠ 1 := by
    rw [hu2]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 4 := by
    have hd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hnd : ¬ orderOf u ∣ 2 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 4 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

lemma mod_eight_of_dvd_two_pow_four_mul_add_one {q a : ℕ} (hq : q.Prime) (ha : 4 ≤ a)
    (h4 : 4 ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (4 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ 4 = -1 := by
    rw [← pow_mul, mul_comm k 4]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
  have hu4 : u ^ 4 = -1 := Units.ext (by simpa [u] using hneg)
  have hu8 : u ^ 8 = 1 := by
    calc
      u ^ 8 = (u ^ 4) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu4]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 4 ≠ 1 := by
    rw [hu4]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 8 := by
    have hd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
    have hnd : ¬ orderOf u ∣ 4 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 8 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

lemma two_pow_mod_five (a : ℕ) : (2 ^ a) % 5 = (2 ^ (a % 4)) % 5 := by
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have h16 : (2 ^ 4) % 5 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 4), h16, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma two_pow_mod_three (a : ℕ) : (2 ^ a) % 3 = (2 ^ (a % 2)) % 3 := by
  have hdiv : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have h4 : (2 ^ 2) % 3 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 2), h4, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma odd_branch_facts {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 := by
  have hmod2 : a % 2 = 1 := Nat.odd_iff.mp ha
  refine ⟨Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, two_pow_mod_three, hmod2]; decide), ?_⟩
  intro h5
  have h0 : (2 ^ a + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  rw [Nat.add_mod, two_pow_mod_five] at h0
  have h4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h4 with h | h <;> (rw [h] at h0; norm_num at h0)

lemma two_mod_four_facts {a : ℕ} (ha : a % 4 = 2) :
    2 ≤ a ∧ Even a ∧ 5 ∣ 2 ^ a + 1 ∧ ¬ 3 ∣ 2 ^ a + 1 := by
  refine ⟨by omega, Nat.even_iff.mpr (by omega),
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, two_pow_mod_five, ha]; decide), ?_⟩
  intro h3
  have h0 : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have h2 : a % 2 = 0 := by omega
  rw [Nat.add_mod, two_pow_mod_three, h2] at h0
  norm_num at h0

lemma zero_mod_four_facts {a : ℕ} (ha1 : 1 ≤ a) (ha : a % 4 = 0) :
    4 ≤ a ∧ 4 ∣ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 := by
  refine ⟨by omega, Nat.dvd_of_mod_eq_zero ha, ?_, ?_⟩
  · intro h3
    have h0 : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    have h2 : a % 2 = 0 := by omega
    rw [Nat.add_mod, two_pow_mod_three, h2] at h0
    norm_num at h0
  · intro h5
    have h0 : (2 ^ a + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    rw [Nat.add_mod, two_pow_mod_five, ha] at h0
    norm_num at h0

lemma seed_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  rw [← prod_eq_two_mul_up hn, add_comm, ← h2fac]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn S hS hcard hnot
  have ha1 : 1 ≤ padicValNat 2 n := one_le_two_val_of_card_ge_two hn hS hcard
  have hbud := two_adic_budget hn ha1
  have hseed := seed_dvd_two_mul hn ha1
  have hmod4 : padicValNat 2 n % 4 = 0 ∨ padicValNat 2 n % 4 = 1 ∨
      padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 4 = 3 := by
    have : padicValNat 2 n % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · obtain ⟨ha4, h4dvd, hnot3, hnot5⟩ := zero_mod_four_facts ha1 h0
    have hq8 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 :=
      fun q hq hd => mod_eight_of_dvd_two_pow_four_mul_add_one hq ha4 h4dvd hd
    exact (hA₃ n hn S hS hcard hnot ha4 h4dvd hbud hnot3 hnot5 hq8).trans
      ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  · have hodd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨h3seed, hnot5⟩ := odd_branch_facts hodd
    have h3n : 3 ∣ n := (Nat.prime_three.dvd_mul.mp (h3seed.trans hseed)).resolve_left (by decide)
    exact (hA₁ n hn S hS hcard hnot ha1 hodd hbud h3seed h3n hnot5).trans (le_max_left _ _)
  · obtain ⟨ha2, hev, h5seed, hnot3⟩ := two_mod_four_facts h2
    have h5n : 5 ∣ n := (Nat.prime_five.dvd_mul.mp (h5seed.trans hseed)).resolve_left (by decide)
    have hq4 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1 :=
      fun q hq hd => mod_four_of_dvd_two_pow_even_add_one hq ha2 hev hd
    exact (hA₂ n hn S hS hcard hnot h2 hbud h5seed h5n hnot3 hq4).trans
      ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
  · have hodd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨h3seed, hnot5⟩ := odd_branch_facts hodd
    have h3n : 3 ∣ n := (Nat.prime_three.dvd_mul.mp (h3seed.trans hseed)).resolve_left (by decide)
    exact (hA₁ n hn S hS hcard hnot ha1 hodd hbud h3seed h3n hnot5).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3
