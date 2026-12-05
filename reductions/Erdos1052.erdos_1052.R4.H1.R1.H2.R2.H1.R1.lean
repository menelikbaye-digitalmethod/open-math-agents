import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R4.H1.R1.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
# Joint Exact 3-Adic and 5-Adic Valuation Decomposition of the Unitary Divisor Balance Equation

For any unitary perfect number `n`, taking the `3`-adic and `5`-adic valuations of the unitary
divisor balance identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
(`OMA.R_Erdos1052_erdos_1052_R4.balance_eq`) yields two exact decompositions:

1. **Binary factor parity exclusivity**: `3 ∣ 1 + 2 ^ a` requires `a` odd, whereas
   `5 ∣ 1 + 2 ^ a` requires `a ≡ 2 (mod 4)` (in particular `a` even). Hence
   `(1 + 2 ^ n.factorization 2).factorization 3 = 0 ∨ (1 + 2 ^ n.factorization 2).factorization 5 = 0`,
   so their sum equals their maximum.
2. **Self-prime and non-contributing residue elimination**:
   - The factor `2` on the right-hand side contributes `0` to both valuations.
   - The self-terms `1 + 3 ^ e` (for `3 ∣ n`) and `1 + 5 ^ e` (for `5 ∣ n`) contribute `0`
     to the `3`-adic and `5`-adic valuations respectively.
   - Simple odd primes `p ∥ n` contribute to the `3`-adic valuation only when `p % 3 = 2`,
     and to the `5`-adic valuation only when `p % 5 = 4`.
   - Higher-power odd primes `p ^ e ∥ n` (`e ≥ 2`) contribute to the `3`-adic valuation only when
     `p % 3 = 2` and `e` is odd (`e ≥ 3`, eliminating all squares `p ^ 2 ∥ n` and all `p ≡ 1 (mod 3)`),
     and to the `5`-adic valuation only when `p % 5 ≠ 1`.

This reduces `Erdos1052.erdos_1052.R4.H1.R1.H2.R2.H1` (uniform bound on
`n.factorization 3 + n.factorization 5`) cleanly into three disjoint source bounds:
- `H1`: uniform bound on `max ((1 + 2 ^ n.factorization 2).factorization 3) ((1 + 2 ^ n.factorization 2).factorization 5)`;
- `H2`: uniform bound on the combined `3`-adic and `5`-adic valuation from simple odd primes;
- `H3`: uniform bound on the combined `3`-adic and `5`-adic valuation from higher-power odd primes
  (with `3 ≤ e`, `e` odd, `p % 3 = 2` for `3`-adic and `2 ≤ e`, `p % 5 ≠ 1` for `5`-adic).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the `3`-adic and `5`-adic valuations of the binary unitary factor
`1 + 2 ^ v₂(n)` (which cannot both be positive by parity of `v₂(n)`). -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    max ((1 + 2 ^ n.factorization 2).factorization 3)
        ((1 + 2 ^ n.factorization 2).factorization 5) ≤ B₁

/-- Uniform bound on the combined `3`-adic and `5`-adic valuations contributed by simple odd
primes `p ∥ n` (`p % 3 = 2` for `3`-adic; `p % 5 = 4` for `5`-adic). -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5) ≤ B₂

/-- Uniform bound on the combined `3`-adic and `5`-adic valuations contributed by higher-power
odd prime components `p ^ e ∥ n` (`3 ≤ e` odd and `p % 3 = 2` for `3`-adic; `2 ≤ e` and
`p % 5 ≠ 1` for `5`-adic). -/
def H3 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
      (1 + p ^ n.factorization p).factorization 3) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
      (1 + p ^ n.factorization p).factorization 5) ≤ B₃

lemma v_r_one_add_r_pow_eq_zero {r e : ℕ} (hr : 1 < r) (he : e ≠ 0) :
    (1 + r ^ e).factorization r = 0 := by
  have hrdvd : r ∣ r ^ e := dvd_pow_self r he
  have hndvd : ¬ r ∣ 1 + r ^ e := by
    intro hdvd
    have h1 : r ∣ 1 := (Nat.dvd_add_left hrdvd).mp hdvd
    have := Nat.eq_one_of_dvd_one h1
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

lemma v_r_one_add_two_pow_zero {r : ℕ} (hr : ¬ r ∣ 2) :
    (1 + 2 ^ 0).factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd hr

lemma v_r_one_add_eq_zero_of_mod_ne {r p : ℕ} (hr : 1 < r) (hp : p % r ≠ r - 1) :
    (1 + p).factorization r = 0 := by
  have hndvd : ¬ r ∣ 1 + p := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have h1 : 1 % r = 1 := Nat.mod_eq_of_lt hr
    have hlt : p % r < r := Nat.mod_lt p (by omega)
    have hlt' : 1 + p % r < r := by omega
    rw [h1, Nat.mod_eq_of_lt hlt']
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

lemma v3_or_v5_one_add_two_pow_eq_zero (a : ℕ) :
    (1 + 2 ^ a).factorization 3 = 0 ∨ (1 + 2 ^ a).factorization 5 = 0 := by
  by_cases ha : a % 2 = 0
  · left
    have ha' : a = 2 * (a / 2) := by omega
    have h4 : (2 ^ 2) % 3 = 1 := by decide
    have hpow : 2 ^ a % 3 = 1 := by
      rw [ha', pow_mul, Nat.pow_mod, h4, one_pow]
      rfl
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · right
    have ha' : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
    have h16 : (2 ^ 4) % 5 = 1 := by decide
    have h4k : (2 ^ (4 * (a / 4))) % 5 = 1 := by
      rw [pow_mul, Nat.pow_mod, h16, one_pow]
      rfl
    have hmod : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
      conv_lhs => rw [ha']
      rw [pow_add, Nat.mul_mod, h4k, one_mul, Nat.mod_mod]
    have hr : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases hr with hr | hr <;> rw [hr] at hmod <;>
      exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v3_one_add_pow_eq_zero_of_mod3_eq_one {p e : ℕ} (hp : p % 3 = 1) :
    (1 + p ^ e).factorization 3 = 0 := by
  have hpow : p ^ e % 3 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v3_one_add_pow_eq_zero_of_even {p e : ℕ} (hp : p % 3 = 2) (he : e % 2 = 0) :
    (1 + p ^ e).factorization 3 = 0 := by
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have he' : e = 2 * (e / 2) := by omega
  have hpow : p ^ e % 3 = 1 := by
    rw [he', pow_mul, Nat.pow_mod, hsq, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v5_one_add_pow_eq_zero_of_mod5_eq_one {p e : ℕ} (hp : p % 5 = 1) :
    (1 + p ^ e).factorization 5 = 0 := by
  have hpow : p ^ e % 5 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma sum_erase_self {r : ℕ} (hr : 1 < r) (n : ℕ) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r =
      ∑ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p).factorization r := by
  by_cases hrm : r ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ hrm]
    have he : n.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hrm)
    rw [v_r_one_add_r_pow_eq_zero hr he, zero_add]
  · rw [Finset.erase_eq_of_notMem hrm]

lemma sum_split_two {r : ℕ} (hr2 : r ≠ 2) (hrndvd2 : ¬ r ∣ 2) (n : ℕ) :
    ∑ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p).factorization r =
      (1 + 2 ^ n.factorization 2).factorization r +
      ∑ p ∈ (n.primeFactors.erase 2).erase r, (1 + p ^ n.factorization p).factorization r := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have h2' : 2 ∈ n.primeFactors.erase r := Finset.mem_erase.mpr ⟨hr2.symm, h2⟩
    rw [← Finset.add_sum_erase _ _ h2', Finset.erase_right_comm]
  · have h2' : 2 ∉ n.primeFactors.erase r := fun h => h2 (Finset.mem_of_mem_erase h)
    have hf2 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h2)
    rw [hf2, v_r_one_add_two_pow_zero hrndvd2, zero_add, Finset.erase_right_comm,
      Finset.erase_eq_of_notMem h2']

lemma sum_odd_split_three (n : ℕ) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
        (1 + p ^ n.factorization p).factorization 3 := by
  set S := (n.primeFactors.erase 2).erase 3
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => n.factorization p = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => n.factorization p = 1)) (fun p => p % 3 = 2)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => n.factorization p = 1)).filter (fun p => ¬ p % 3 = 2),
          (1 + p ^ n.factorization p).factorization 3 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hp1
      rw [he1, pow_one]
      exact v_r_one_add_eq_zero_of_mod_ne (by decide) hmod
    rw [hzero, add_zero]
    have hfilt : (S.filter (fun p => n.factorization p = 1)).filter (fun p => p % 3 = 2) =
        S.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2) := by
      ext p
      simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, he1, _⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => ¬ n.factorization p = 1))
      (fun p => n.factorization p % 2 = 1 ∧ p % 3 = 2)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => ¬ n.factorization p = 1)).filter
          (fun p => ¬ (n.factorization p % 2 = 1 ∧ p % 3 = 2)),
          (1 + p ^ n.factorization p).factorization 3 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hneg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp1
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpS).1
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hmod0 : p % 3 ≠ 0 := by
        intro h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      by_cases hmod1 : p % 3 = 1
      · exact v3_one_add_pow_eq_zero_of_mod3_eq_one hmod1
      · have hmod2 : p % 3 = 2 := by omega
        have heven : n.factorization p % 2 = 0 := by omega
        exact v3_one_add_pow_eq_zero_of_even hmod2 heven
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, hne1⟩, hodd, hmod2⟩
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hne0 : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm)
      exact ⟨hpS, by omega, hodd, hmod2⟩
    · rintro ⟨hpS, hge3, hodd, hmod2⟩
      exact ⟨⟨hpS, by omega⟩, hodd, hmod2⟩

lemma sum_odd_split_five (n : ℕ) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 =
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
        (1 + p ^ n.factorization p).factorization 5 := by
  set S := (n.primeFactors.erase 2).erase 5
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => n.factorization p = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => n.factorization p = 1)) (fun p => p % 5 = 4)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => n.factorization p = 1)).filter (fun p => ¬ p % 5 = 4),
          (1 + p ^ n.factorization p).factorization 5 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hp1
      rw [he1, pow_one]
      exact v_r_one_add_eq_zero_of_mod_ne (by decide) hmod
    rw [hzero, add_zero]
    have hfilt : (S.filter (fun p => n.factorization p = 1)).filter (fun p => p % 5 = 4) =
        S.filter (fun p => n.factorization p = 1 ∧ p % 5 = 4) := by
      ext p
      simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, he1, _⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => ¬ n.factorization p = 1)) (fun p => p % 5 ≠ 1)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => ¬ n.factorization p = 1)).filter (fun p => ¬ p % 5 ≠ 1),
          (1 + p ^ n.factorization p).factorization 5 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hp
      exact v5_one_add_pow_eq_zero_of_mod5_eq_one (by omega)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, hne1⟩, hmod⟩
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hne0 : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm)
      exact ⟨hpS, by omega, hmod⟩
    · rintro ⟨hpS, hge2, hmod⟩
      exact ⟨⟨hpS, by omega⟩, hmod⟩

lemma three_adic_valuation_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 =
      (1 + 2 ^ n.factorization 2).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
        (1 + p ^ n.factorization p).factorization 3 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  rw [← hfac, sum_erase_self (by decide), sum_split_two (by decide) (by decide),
    sum_odd_split_three, add_assoc]

lemma five_adic_valuation_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 5 =
      (1 + 2 ^ n.factorization 2).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
        (1 + p ^ n.factorization p).factorization 5 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 5) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at hfac
  rw [← hfac, sum_erase_self (by decide), sum_split_two (by decide) (by decide),
    sum_odd_split_five, add_assoc]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨B1 + B2 + B3, fun n hn => ?_⟩
  have h3 := three_adic_valuation_decomp hn
  have h5 := five_adic_valuation_decomp hn
  have hbin := hB1 n hn
  have hexcl := v3_or_v5_one_add_two_pow_eq_zero (n.factorization 2)
  have hsimp := hB2 n hn
  have hpow := hB3 n hn
  rcases hexcl with h0 | h0 <;> omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2_H1_R1
