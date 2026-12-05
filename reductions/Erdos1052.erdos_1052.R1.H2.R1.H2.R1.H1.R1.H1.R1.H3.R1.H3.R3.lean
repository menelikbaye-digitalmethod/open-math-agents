import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Split the remaining thick-kernel case at 2^14. In the high dyadic range
quadratic reciprocity and a finite residue check force any residue-two seed
above 3,604,480. The product bounds force a separate small nonseed prime.

The product-bound argument is from @ionut3836, desk note 192919.
The general seed-order lemma is from the parallel Fermat-branch proof.
-/

/-- Every odd prime divisor of the seed at level `t` is 1 modulo `2^(t+2)`.
The odd multiple `u` need not be fixed. -/
theorem seed_prime_dvd_sub_one {p t u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : 2 ≤ t) (hd : p ∣ 2 ^ (2 ^ t * u) + 1) : 2 ^ (t+2) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hpdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv)
  let x := (2 : ZMod p) ^ u
  have hx : x ≠ 0 := pow_ne_zero _ hz2
  have hnegative : x ^ (2 ^ t) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    dsimp [x]
    rw [← pow_mul, mul_comm u]
    exact eq_neg_of_add_eq_zero_left hz
  have hnot : x ^ (2 ^ t) ≠ 1 := by
    intro h
    have hnegone : (-1 : ZMod p) = 1 := hnegative.symm.trans h
    apply hz2
    linear_combination -hnegone
  have hpower : x ^ (2 ^ (t+1)) = 1 := by
    rw [pow_succ 2 t, pow_mul, hnegative]
    norm_num
  have hord := orderOf_eq_prime_pow hnot hpower
  have hdOrder := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at hdOrder
  have h8 : 8 ∣ p - 1 := (pow_dvd_pow 2 (by omega : 3 ≤ t+1)).trans hdOrder
  have hmod : p % 8 = 1 := by have := hp.one_lt; omega
  have hsq := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hmod)
  have hEuler := (ZMod.euler_criterion p hz2).mp hsq
  have hxhalf : x ^ (p / 2) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm u, pow_mul, hEuler, one_pow]
  have hh := orderOf_dvd_of_pow_eq_one hxhalf
  rw [hord] at hh
  obtain ⟨k, hk⟩ := hh
  refine ⟨k, ?_⟩
  rw [pow_succ 2 (t+1), Nat.mul_right_comm, ← hk]
  omega

namespace Thick1052Seed

private theorem neg_one_ne_one {z : ℕ} [Fact z.Prime] (hz : z ≠ 2) :
    (-1 : ZMod z) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod z) = 0 := by linear_combination -h
  have hd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2)
  have hp : z.Prime := Fact.out
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
  exact hz (le_antisymm hle hp.two_le)

private theorem neg_one_of_seed_dvd {a z : ℕ} (h : z ∣ 2^a + 1) :
    (2 : ZMod z)^a = -1 := by
  have hz : ((2^a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem primeNoSmallDivisor {z d : ℕ} (hz : z.Prime)
    (hd : 2 ≤ d) (hlt : d < z) (hdvd : d ∣ z) : False :=
  (ne_of_lt hlt) ((Nat.dvd_prime_two_le hz hd).mp hdvd)

/-- When 2^14 divides the exponent, no prime below the established small-kernel cutoff is a seed. -/
theorem smallPrimeNotSeed {a z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (ha : 16384 ∣ a) (hsmall : z < 250050) : ¬ z ∣ 2^a+1 := by
  intro hd
  have hdiv : 65536 ∣ z-1 := by
    obtain ⟨m, rfl⟩ := ha
    exact seed_prime_dvd_sub_one (t := 14) hz hz2 (by decide) hd
  obtain ⟨j, hj⟩ := hdiv
  have hzlow := hz.two_le
  have hjmin : 1 ≤ j := by omega
  have hjmax : j ≤ 3 := by omega
  interval_cases j
  · have heq : z = 65537 := by omega
    subst z
    let : Fact (Nat.Prime 65537) := ⟨hz⟩
    have h32 : (32 : ℕ) ∣ a := dvd_trans (by decide) ha
    obtain ⟨m, rfl⟩ := h32
    have h := neg_one_of_seed_dvd hd
    have hbase : (2 : ZMod 65537)^32 = 1 := by
      have hc : (((2 : ℕ)^32 : ℕ) : ZMod 65537) = ((1 : ℕ) : ZMod 65537) := by
        rw [ZMod.natCast_eq_natCast_iff']
        decide
      push_cast at hc
      exact hc
    rw [pow_mul, hbase, one_pow] at h
    exact neg_one_ne_one hz2 h.symm
  · have heq : z = 131073 := by omega
    subst z
    exact primeNoSmallDivisor (d := 3) hz (by decide) (by decide) (by decide)
  · have heq : z = 196609 := by omega
    subst z
    exact primeNoSmallDivisor (d := 7) hz (by decide) (by decide) (by decide)

private theorem notSeed2424833 {a : ℕ} (hp : Nat.Prime 2424833) (ha : 16384 ∣ a) :
    ¬ 2424833 ∣ 2^a+1 := by
  intro hd
  let : Fact (Nat.Prime 2424833) := ⟨hp⟩
  have castMod (x y : ℕ) (h : x % 2424833 = y % 2424833) :
      (x : ZMod 2424833) = (y : ZMod 2424833) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  have p0 : (2 : ZMod 2424833)^37 = 1843865 := by
    have h := castMod (2^37) 1843865 (by decide)
    push_cast at h
    exact h
  have p1 : (1843865 : ZMod 2424833)^32 = 706601 := by
    have h := castMod (1843865^32) 706601 (by decide)
    push_cast at h
    exact h
  have p2 : (706601 : ZMod 2424833)^32 = 1 := by
    have h := castMod (706601^32) 1 (by decide)
    push_cast at h
    exact h
  have hsmall : (2 : ZMod 2424833)^37888 = 1 := by
    rw [show (37888 : ℕ) = (37*32)*32 by decide, pow_mul, pow_mul, p0, p1, p2]
  have hbase : (2 : ZMod 2424833)^(16384*37 : ℕ) = 1 := by
    rw [show (16384 : ℕ)*37 = 37888*16 by decide, pow_mul, hsmall, one_pow]
  obtain ⟨m, rfl⟩ := ha
  have hneg := neg_one_of_seed_dvd hd
  have h1 : ((2 : ZMod 2424833)^(16384*m : ℕ))^37 = -1 := by
    rw [hneg]
    norm_num
  have h2 : ((2 : ZMod 2424833)^(16384*m : ℕ))^37 = 1 := by
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hbase, one_pow]
  exact neg_one_ne_one (by decide : 2424833 ≠ 2) (h1.symm.trans h2)

/-- The residue-2 seed required by the thick branch is above 3.6 million. -/
theorem residueTwoSeedLowerBound {a z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hmod : z % 3 = 2) (ha : 16384 ∣ a) (hseed : z ∣ 2^a+1) : 3604481 ≤ z := by
  by_contra! hsmall
  have hdiv : 65536 ∣ z-1 := by
    obtain ⟨m, rfl⟩ := ha
    exact seed_prime_dvd_sub_one (t := 14) hz hz2 (by decide) hseed
  obtain ⟨j, hj⟩ := hdiv
  have hp := hz.two_le
  have hshape : z = 196608 * (j / 3) + 65537 := by omega
  generalize j / 3 = i at hshape
  have hi : i ≤ 17 := by omega
  subst z
  interval_cases i
  · exact smallPrimeNotSeed hz (by decide) ha (by decide) hseed
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 79) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 7) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 47) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 17) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 29) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 41) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 11) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 7) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact notSeed2424833 hz ha hseed
  · exact primeNoSmallDivisor (d := 131) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 13) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 31) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 7) hz (by decide) (by decide) (by decide)

/-- Combining the verified small-prime existence with the required residue-2 seed
exhibits two distinct members of the repeated-prime set in disjoint size ranges. -/
theorem separatedKernelMembers {a : ℕ} {S : Finset ℕ} (ha : 16384 ∣ a)
    (hsmall : ∃ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z < 250050)
    (hseed : ∃ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ 2^a+1) :
    ∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2^a+1 ∧ 3604481 ≤ q ∧
      q % 3 = 2 ∧ q ∣ 2^a+1 := by
  obtain ⟨z, hz, hzprime, hz2, hzsmall⟩ := hsmall
  obtain ⟨q, hq, hqprime, hq2, hqmod, hqseed⟩ := hseed
  exact ⟨z, hz, q, hq, hzsmall, smallPrimeNotSeed hzprime hz2 ha hzsmall,
    residueTwoSeedLowerBound hqprime hq2 hqmod ha hqseed, hqmod, hqseed⟩


end Thick1052Seed

namespace Erdos1052Kernel
open Finset

-- Scaling every increment by c ≥ 1 scales the excess of the product by at least c.
private theorem scale_product (S : Finset ℕ) (f : ℕ → ℚ) (c : ℚ) (hc : 1 ≤ c)
    (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + c * ((∏ z ∈ S, (1 + f z)) - 1) ≤ ∏ z ∈ S, (1 + c * f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hs : ∀ z ∈ S, 0 ≤ f z := fun z hz => hf z (mem_insert_of_mem hz)
    have hfa := hf a (mem_insert_self a S)
    have hp : 1 ≤ ∏ z ∈ S, (1 + f z) := Finset.one_le_prod (fun z hz => by linarith [hs z hz])
    have hcross := mul_nonneg (mul_nonneg (by linarith : 0 ≤ c) hfa)
      (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp))
    simp only [prod_insert ha]
    calc
      _ ≤ (1 + c * f a) * (1 + c * ((∏ z ∈ S, (1 + f z)) - 1)) := by nlinarith only [hcross]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by nlinarith [mul_nonneg (by linarith : 0 ≤ c) hfa])

/-- The two product constraints in the thick branch of Erdős 1052 bound both the
number of repeated odd primes and the smallest such prime. -/
theorem finite_kernel_range (S : Finset ℕ)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 20 ∧ ∃ z ∈ S, z < 250050 := by
  have hc : S.card ≤ 20 := by
    by_contra! h
    have h21 : (21 : ℚ) ≤ S.card := by exact_mod_cast (show 21 ≤ S.card by omega)
    have fac (z : ℕ) (hz : z ∈ S) :
        1 + (24 / 5 : ℚ) * (5 / z) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card) := by
      have h0 : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
      have hz0 : 0 < (z : ℚ) := by linarith
      have hd : 0 < (z : ℚ) - 2 - S.card := by linarith
      calc
        _ = ((z : ℚ) + 24) / z := by field_simp
        _ ≤ _ := (div_le_div_iff₀ hz0 hd).mpr (by nlinarith [mul_nonneg hz0.le (sub_nonneg.mpr h21)])
    have scaled := scale_product S (fun z => 5 / (z : ℚ)) (24 / 5) (by norm_num) (by intros; positivity)
    have joined := scaled.trans ((Finset.prod_le_prod (fun z _ => by positivity) fac).trans hupper)
    linarith
  refine ⟨hc, ?_⟩
  by_contra! hlarge
  have major (z : ℕ) (hz : z ∈ S) : 1 + 5 / (z : ℚ) ≤ 1 + 5 / 250050 := by
    have hz0 : (250050 : ℚ) ≤ z := by exact_mod_cast hlarge z hz
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz0) 1
  have bound := Finset.prod_le_prod (fun (z : ℕ) (_ : z ∈ S) => show 0 ≤ 1 + 5 / (z : ℚ) by positivity) major
  rw [Finset.prod_const] at bound
  have cap : (1 + 5 / 250050 : ℚ) ^ S.card ≤ (1 + 5 / 250050) ^ 20 := pow_le_pow_right₀ (by norm_num) hc
  exact (not_lt_of_ge ((bound.trans cap).trans (by norm_num))) hthick

end Erdos1052Kernel

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3

/-- The seven low dyadic valuations to check. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 7 ≤ padicValNat 2 (padicValNat 2 n) →
    padicValNat 2 (padicValNat 2 n) ≤ 13 →
    padicValNat 2 n ≤ A

/-- The high dyadic range with a small nonseed and a large residue-two seed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
    (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h1
  obtain ⟨C, hC⟩ := h2
  refine ⟨max B C, ?_⟩
  intro n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
    hlow h223 h991 h1783 h48 hthick htwo h128
  by_cases high : 16384 ∣ padicValNat 2 n
  · have hprime (z : ℕ) (hz : z ∈ S) : z.Prime ∧ z ≠ 2 :=
      ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
    have hresS := hres S (Finset.Subset.rfl)
      (fun z hz => ⟨(hprime z hz).1, (hsize z hz).1, (hsize z hz).2⟩) hupper
    obtain ⟨q, hq, hqseed, hqmod⟩ := hresS.1
    obtain ⟨hc, z, hz, hzsmall⟩ := Erdos1052Kernel.finite_kernel_range S
      (fun z hz => (hsize z hz).2) hupper hthick
    have hkernel := Thick1052Seed.separatedKernelMembers high
      ⟨z, hz, (hprime z hz).1, (hprime z hz).2, hzsmall⟩
      ⟨q, hq, (hprime q hq).1, (hprime q hq).2, hqmod, hqseed⟩
    exact (hC n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel).trans (le_max_right B C)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hne : padicValNat 2 n ≠ 0 :=
      Nat.ne_of_gt ((show 0 < (48 : ℕ) by decide).trans_le h48)
    have hlower : 7 ≤ padicValNat 2 (padicValNat 2 n) :=
      (padicValNat_dvd_iff_le (p := 2) (n := 7) hne).mp h128
    have hupperVal : padicValNat 2 (padicValNat 2 n) ≤ 13 :=
      le_of_not_gt fun h14 => high ((padicValNat_dvd_iff_le (p := 2) (n := 14) hne).mpr h14)
    exact (hB n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo hlower hupperVal).trans (le_max_left B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3
