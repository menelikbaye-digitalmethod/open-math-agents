import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
# Two odd prime factors outside the dyadic seed

Write a for the exponent of two in a unitary perfect number and call
2^a+1 the seed. If a is even and a≥4, at least two odd prime factors of
the number do not divide the seed. At a=2 the example n=60 has only one.
At a=6 the example n=87360 has exactly two, namely 3 and 7.

Every seed prime is 1 modulo 4, and its component sum accounts for one
factor of two. If q were the only odd prime outside the seed, let t be
the exponent of two in its component sum and c the number of seed primes.
Then a+1=c+t and 5^c≤2^a+1 imply 5(a+1)<9t. For a seed prime p, the
extra condition q | p+1 yields 2t≤a+1 by combining the two divisibilities
with 2^t | q+1. Thus q divides none of the linear shifts p+1.

Every odd divisor of 2n avoiding q is 1 modulo 4. This forces every seed
prime power in n to be 1 modulo 8, even in the odd-exponent case. After
removing all powers of two, the unitary product identity is then 1 modulo
4 on the component-sum side and 3 modulo 4 on the prime-power side.

For the no-three branch of PR #15966, let Q be the odd nonseed primes.
Let E sum the excess valuations v2(p+1)-1 over p in Q congruent to 7
modulo 12 with odd exponent. The exact valuation identity gives
5(a+1)<9(|Q|+E). This formalizes the seed-count and valuation observation
of @krezojh (desk note #206895). The proof uses the registered unitary
product identity of @adammcarter and the registered seed congruence.


H1 asks for a uniform bound on the number of nonseed primes when their
count dominates the excess. H2 asks for a uniform bound on the excess
when it exceeds that count. Both subproblems retain the two-prime
conclusion. The uniform bound on a remains open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → E ≤ Q.card → Q.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → Q.card < E → E ≤ K

namespace UnitaryParity

theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

theorem one_le_power_valuation {p e : ℕ} (hp : Odd p) :
    1 ≤ padicValNat 2 (p ^ e + 1) :=
  (padicValNat_dvd_iff_le (by omega : p ^ e + 1 ≠ 0)).mp
    (by simpa using hp.pow.add_one.two_dvd)

end UnitaryParity

namespace Erdos1052Supply

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_prime_mod_four {n p : ℕ} (ha : Even (n.factorization 2))
    (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) : p % 4 = 1 := by
  obtain ⟨hpn, hp2, hd⟩ := Finset.mem_filter.mp hp
  exact mod_four_of_dvd_one_add_pow_even (Nat.prime_of_mem_primeFactors hpn) hp2 ha
    (by simpa only [Nat.add_comm] using hd)

theorem seed_component_charge {n p : ℕ} (ha : Even (n.factorization 2))
    (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) : padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
  have hpow : p ^ n.factorization p % 4 = 1 := by
    have h : p ≡ 1 [MOD 4] := seed_prime_mod_four ha hp
    simpa [Nat.ModEq] using h.pow (n.factorization p)
  have hmod : (1 + p ^ n.factorization p) % 4 = 2 := by
    simp [Nat.add_mod, hpow]
  have h0 : 1 + p ^ n.factorization p ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using (show 2 ∣ 1 + p ^ n.factorization p by omega))
  have hhi : ¬ 2 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    intro ht
    have hd : 4 ∣ 1 + p ^ n.factorization p := (padicValNat_dvd_iff_le h0).mpr ht
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

theorem seed_power_bound {n : ℕ} (ha : Even (n.factorization 2)) :
    5 ^ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card ≤ 2 ^ n.factorization 2 + 1 := by
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ (2 ^ n.factorization 2 + 1).primeFactors := by
    intro p hp
    obtain ⟨hpn, _, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn, hd, by positivity⟩
  calc
    5 ^ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card = ∏ _p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), 5 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have hp4 := seed_prime_mod_four ha hp
      omega
    _ ≤ 2 ^ n.factorization 2 + 1 := Nat.le_of_dvd (by positivity)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hP).trans (Nat.prod_primeFactors_dvd _))

/-- Exact singleton-complement form of the valuation balance in desk note
#206895 by @krezojh. This is not a bound on the complement's size. -/
theorem singleton_complement_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2)
    (hrest : n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) = {q}) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      padicValNat 2 (1 + q ^ n.factorization q) := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpn⟩
  have hq : q ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) := by rw [hrest]; simp
  obtain ⟨hqodd, hqP⟩ := Finset.mem_sdiff.mp hq
  have hq2 := (Finset.mem_erase.mp hqodd).1
  have hP2 : 2 ∉ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) := fun hp => (Finset.mem_erase.mp (hP hp)).1 rfl
  have hodd : n.primeFactors.erase 2 = insert q ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) := by
    have h := Finset.sdiff_union_of_subset hP
    rw [hrest] at h
    simpa using h.symm
  have hall : n.primeFactors = insert 2 (insert q ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)))) := by
    rw [← hodd, Finset.insert_erase htwo]
  have hb := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have h20 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    apply padicValNat.eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha0.ne'
    omega
  have hsum : (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), (1 + p ^ n.factorization p).factorization 2) =
      ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card := by
    calc
      _ = ∑ _p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), 1 := Finset.sum_congr rfl fun p hp => by
        rw [Nat.factorization_def _ Nat.prime_two, seed_component_charge ha hp]
      _ = _ := by simp
  rw [hall, Finset.sum_insert (by simp [hq2.symm, hP2]), Finset.sum_insert hqP,
    h20, hsum] at hb
  simpa [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using hb.symm

theorem large_component_charge_dvd_successor {q e : ℕ} (hq : Odd q)
    (ht : 1 < padicValNat 2 (1 + q ^ e)) :
    2 ^ padicValNat 2 (1 + q ^ e) ∣ q + 1 := by
  have he : Odd e := by
    rcases Nat.even_or_odd e with he | he
    · have h := UnitaryParity.even_power_valuation hq he
      rw [Nat.add_comm] at ht
      omega
    · exact he
  have hv := UnitaryParity.odd_power_valuation hq he
  rw [Nat.add_comm, hv]
  exact pow_padicValNat_dvd

theorem large_component_charge_shape {q e : ℕ} (hq : Odd q)
    (ht : 1 < padicValNat 2 (1 + q ^ e)) : Odd e ∧ q % 4 = 3 ∧
    2 ^ padicValNat 2 (1 + q ^ e) ∣ q + 1 := by
  have he : Odd e := by
    rcases Nat.even_or_odd e with he | he
    · have h := UnitaryParity.even_power_valuation hq he
      rw [Nat.add_comm] at ht
      omega
    · exact he
  have hd := large_component_charge_dvd_successor hq ht
  have h4 : 4 ∣ q + 1 := (pow_dvd_pow 2 (by omega : 2 ≤ padicValNat 2 (1 + q ^ e))).trans hd
  exact ⟨he, by omega, hd⟩

/-- The full seed/complement valuation identity asserted in desk note #206895. -/
theorem seed_complement_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      ∑ q ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)),
        padicValNat 2 (1 + q ^ n.factorization q) := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpn⟩
  have hb := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have h20 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    apply padicValNat.eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha0.ne'
    omega
  rw [← Finset.insert_erase htwo, Finset.sum_insert (Finset.notMem_erase 2 _),
    h20, zero_add] at hb
  have hsum : (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), (1 + p ^ n.factorization p).factorization 2) =
      ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card := by
    calc
      _ = ∑ _p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), 1 := Finset.sum_congr rfl fun p hp => by
        rw [Nat.factorization_def _ Nat.prime_two, seed_component_charge ha hp]
      _ = _ := by simp
  have hsplit := Finset.sum_sdiff (f := fun p => (1 + p ^ n.factorization p).factorization 2) hP
  rw [hsum, hb] at hsplit
  simpa [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using hsplit.symm

end Erdos1052Supply

namespace Erdos1052Supply

/-- Counting seed primes of size at least five leaves more than five
ninths of the dyadic valuation to a unique nonseed prime. -/
theorem single_charge_large {a c t : ℕ} (ha : 0 < a) (heq : a+1=c+t)
    (hsize : 5^c ≤ 2^a+1) : 5*(a+1) < 9*t := by
  have hex : 2^a+1 < 2^(a+1) := by
    rw [pow_succ]
    have := Nat.one_lt_two_pow ha.ne'
    omega
  have hx : (2:ℕ)^(9*c) < 2^(4*(a+1)) := calc
    _ = ((2:ℕ)^9)^c := pow_mul _ _ _
    _ ≤ (5^4)^c := Nat.pow_le_pow_left (by decide) _
    _ = (5^c)^4 := by rw [← pow_mul, Nat.mul_comm 4, pow_mul]
    _ < (2^(a+1))^4 := Nat.pow_lt_pow_left (hsize.trans_lt hex) (by decide)
    _ = 2^(4*(a+1)) := by rw [← pow_mul, Nat.mul_comm]
  have hlog : 9*c < 4*(a+1) := by
    by_contra! h
    exact hx.not_ge (Nat.pow_le_pow_right (by decide) h)
  omega

/-- The congruence at an odd linear seed donor contradicts the lower charge bound for a≥3.
At a=2, p=5 and q=3 attain the equality excluded in the final comparison. -/
theorem no_linear_seed_from_four {a c t p q : ℕ}
    (ha : 3 ≤ a) (hc : 0 < c) (heq : a+1=c+t) (hsize : 5^c ≤ 2^a+1)
    (ht : 2^t ∣ q+1) (hp : 5 ≤ p) (hpodd : Odd p) (hpseed : p ∣ 2^a+1)
    (hfeeds : q ∣ p+1) (hq : 3 ≤ q) (hqodd : Odd q) : False := by
  obtain ⟨R,hR⟩ := hpseed
  obtain ⟨S,hS⟩ := hfeeds
  have hRpos : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at hR)
  have hSpos : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; simp at hS)
  have hS2 : 2 ≤ S := by
    by_contra! h
    have hs : S=1 := by omega
    rw [hs, mul_one] at hS
    obtain ⟨x,hx⟩ := hpodd
    obtain ⟨y,hy⟩ := hqodd
    omega
  have hbal : R*(S+1)+1+2^a = (q+1)*(R*S) := by
    calc
      _ = R*(S+1) + p*R := by omega
      _ = R*S + (p+1)*R := by ring
      _ = _ := by rw [hS]; ring
  have hd : 2^t ∣ R*(S+1)+1 := by
    have h := dvd_mul_of_dvd_left ht (R*S)
    rw [← hbal] at h
    exact (Nat.dvd_add_iff_left (pow_dvd_pow 2 (by omega : t ≤ a))).mpr h
  have h1 := Nat.le_of_dvd (by omega : 0 < R*(S+1)+1) hd
  have h2 := Nat.le_of_dvd (by omega : 0 < q+1) ht
  have hbig := Nat.mul_le_mul_left R hS2
  have h3 : R*(S+1)+1 ≤ 2*(R*S) := by nlinarith
  have h4 : 3*(q+1) ≤ 4*q := by omega
  have h5 : 5*R ≤ 2^a+1 := by rw [hR]; exact Nat.mul_le_mul_right R hp
  have h6 : R*S*q = 2^a+1+R := by
    calc
      _ = (q*S)*R := by ring
      _ = _ := by rw [← hS, add_mul, one_mul, ← hR]
  have h7 : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h8 : 15*2^(2*t) ≤ 40*(R*S*q) := calc
    _ = 5*(2^t*(3*2^t)) := by rw [two_mul, pow_add]; ring
    _ ≤ 5*((2*(R*S))*(4*q)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul
      (h1.trans h3) ((Nat.mul_le_mul_left 3 h2).trans h4))
    _ = _ := by ring
  rw [h6] at h8
  have hstrict : 2^(2*t) < 2^(a+2) := by rw [pow_add]; norm_num; omega
  have hlt : 2*t < a+2 := by
    by_contra! h
    exact hstrict.not_ge (Nat.pow_le_pow_right (by decide) h)
  have := single_charge_large (by omega : 0 < a) heq hsize
  omega

end Erdos1052Supply

namespace Erdos1052Supply

open OMA.R_Erdos1052_erdos_1052_R1

theorem single_nonseed_facts {n q : ℕ}
    (hrest : (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) = {q}) :
    q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ∉ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) := by
  have hq : q ∈ (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) := by rw [hrest]; simp
  obtain ⟨hq, hnot⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
  exact ⟨hqn, hq2, hnot⟩

/-- An odd divisor avoiding the sole nonseed prime has only seed prime factors. -/
theorem odd_divisor_mod_four {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrest : (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) = {q})
    (seed_four : ∀ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), p % 4 = 1)
    (hdOdd : Odd d) (hd : d ∣ 2 * n) (hq : ¬ q ∣ d) : d % 4 = 1 := by
  have hd0 : d ≠ 0 := by obtain ⟨k, hk⟩ := hdOdd; omega
  have factors : ∀ r ∈ d.primeFactors, r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) := by
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr hrd)
    have hrn : r ∈ n.primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hrp, ?_, hn.2.ne'⟩
      exact (hrp.dvd_mul.mp (hrd.trans hd)).resolve_left
        (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h))
    by_contra hnot
    have hmem : r ∈ (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hrn⟩, hnot⟩
    rw [hrest, Finset.mem_singleton] at hmem
    exact hq (hmem ▸ hrd)
  have hm : Nat.ModEq 4 (∏ r ∈ d.primeFactors, r ^ d.factorization r) 1 := by
    apply Nat.ModEq.prod_one
    intro r hr
    have hr4 : Nat.ModEq 4 r 1 := seed_four r (factors r hr)
    simpa only [one_pow] using hr4.pow (d.factorization r)
  rw [prod_primeFactors_pow_self hd0] at hm
  simpa [Nat.ModEq] using hm

theorem component_dvd_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

/-- With no linear seed supplier, every seed component is one modulo eight. -/
theorem seed_component_mod_eight {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrest : (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) = {q})
    (seed_four : ∀ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), p % 4 = 1)
    (noLinearAll : ∀ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), ¬ q ∣ p + 1) :
    ∀ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), (p ^ n.factorization p) % 8 = 1 := by
  intro p hp
  have hp4 := seed_four p hp
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  rcases Nat.even_or_odd (n.factorization p) with he | he
  · obtain ⟨k, hk⟩ := he
    have hexp : n.factorization p = 2 * k := by omega
    have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    have hs : Nat.ModEq 8 (p ^ 2) 1 := by
      rcases hp8 with h | h <;> simp [Nat.ModEq, Nat.pow_mod, h]
    have hm := hs.pow k
    simpa [Nat.ModEq, ← pow_mul, ← hexp] using hm
  · have hsucc : p + 1 ∣ 1 + p ^ n.factorization p := by
      simpa only [one_pow, Nat.add_comm] using he.nat_add_dvd_pow_add_pow p 1
    have hhalf : (p + 1) / 2 ∣ p + 1 :=
      Nat.div_dvd_of_dvd hpodd.add_one.two_dvd
    have hhalfOdd : Odd ((p + 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hhalf4 := odd_divisor_mod_four hn hrest seed_four hhalfOdd
      (hhalf.trans (hsucc.trans (component_dvd_balance hn (Finset.mem_filter.mp hp).1)))
      (fun h => noLinearAll p hp (h.trans hhalf))
    have hp8 : Nat.ModEq 8 p 1 := by change p % 8 = 1; omega
    simpa [Nat.ModEq] using hp8.pow (n.factorization p)

end Erdos1052Supply

namespace Erdos1052Supply

open OMA.R_Erdos1052_erdos_1052_R1

theorem singleton_balance_impossible {n q t : ℕ} (P : Finset ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ⊆ n.primeFactors.erase 2)
    (hrest : n.primeFactors.erase 2 \ P = {q})
    (ha : 2 ≤ n.factorization 2)
    (hcharge : n.factorization 2 + 1 = P.card + t)
    (ht : 2 ^ t ∣ 1 + q ^ n.factorization q)
    (hq : q % 4 = 3) (he : Odd (n.factorization q))
    (hseed : ∀ p ∈ P, p ^ n.factorization p % 8 = 1)
    (hoddpart : ((1 + q ^ n.factorization q) / 2 ^ t) % 4 = 1) : False := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have split (f : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, f p) = f 2 * (f q * ∏ p ∈ P, f p) := by
    have h := Finset.prod_sdiff (f := f) hP
    rw [hrest, Finset.prod_singleton] at h
    rw [← Finset.mul_prod_erase n.primeFactors f h2, ← h]
  have hmass : n = 2 ^ n.factorization 2 *
      (q ^ n.factorization q * ∏ p ∈ P, p ^ n.factorization p) := by
    exact (prod_primeFactors_pow_self hn.2.ne').symm.trans (split _)
  have hbal : (1 + 2 ^ n.factorization 2) *
      ((1 + q ^ n.factorization q) * ∏ p ∈ P, (1 + p ^ n.factorization p)) =
      2 * (2 ^ n.factorization 2 *
        (q ^ n.factorization q * ∏ p ∈ P, p ^ n.factorization p)) := by
    exact (split (fun p => 1 + p ^ n.factorization p)).symm.trans
      ((prod_eq_two_mul hn).trans (congrArg (2 * ·) hmass))
  have hhalf : ∀ p ∈ P, 1 + p ^ n.factorization p =
      2 * ((1 + p ^ n.factorization p) / 2) := by
    intro p hp
    have hs := hseed p hp
    have hd : 2 ∣ 1 + p ^ n.factorization p := by omega
    exact (Nat.mul_div_cancel' hd).symm
  have hpmod : (∏ p ∈ P, p ^ n.factorization p) % 4 = 1 := by
    rw [Finset.prod_nat_mod]
    have hx : ∀ p ∈ P, (p ^ n.factorization p) % 4 = 1 := by
      intro p hp
      have := hseed p hp
      omega
    simp only [Finset.prod_congr rfl hx, Finset.prod_const_one, Nat.one_mod]
  have hhmod : (∏ p ∈ P, ((1 + p ^ n.factorization p) / 2)) % 4 = 1 := by
    rw [Finset.prod_nat_mod]
    have hx : ∀ p ∈ P, ((1 + p ^ n.factorization p) / 2) % 4 = 1 := by
      intro p hp
      have := hseed p hp
      omega
    simp only [Finset.prod_congr rfl hx, Finset.prod_const_one, Nat.one_mod]
  have hprodhalf : (∏ p ∈ P, (1 + p ^ n.factorization p)) =
      2 ^ P.card * ∏ p ∈ P, ((1 + p ^ n.factorization p) / 2) := by
    rw [Finset.prod_congr rfl hhalf, Finset.prod_mul_distrib, Finset.prod_const]
  have hqsplit : 1 + q ^ n.factorization q =
      2 ^ t * ((1 + q ^ n.factorization q) / 2 ^ t) := (Nat.mul_div_cancel' ht).symm
  have hcancel : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ P, ((1 + p ^ n.factorization p) / 2)) *
      ((1 + q ^ n.factorization q) / 2 ^ t) =
      q ^ n.factorization q * ∏ p ∈ P, p ^ n.factorization p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (n.factorization 2 + 1))
    calc
      _ = (1 + 2 ^ n.factorization 2) *
          ((2 ^ t * ((1 + q ^ n.factorization q) / 2 ^ t)) *
          (2 ^ P.card * ∏ p ∈ P, ((1 + p ^ n.factorization p) / 2))) := by
            rw [hcharge, pow_add]
            ring
      _ = _ := by rw [← hqsplit, ← hprodhalf, hbal, pow_succ]; ring
  have hseedmod : (1 + 2 ^ n.factorization 2) % 4 = 1 := by
    have hd : 4 ∣ 2 ^ n.factorization 2 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
      rw [hk, pow_add]
      exact ⟨2 ^ k, rfl⟩
    omega
  have hqmod : q ^ n.factorization q % 4 = 3 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
    have hq2 : q ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hq]
    rw [hq2, one_pow, hq]
    norm_num
  have hm := congrArg (· % 4) hcancel
  have hleft0 : ((1 + 2 ^ n.factorization 2) *
      (∏ p ∈ P, ((1 + p ^ n.factorization p) / 2))) % 4 = 1 := by
    rw [Nat.mul_mod, hseedmod, hhmod]
  have hleft : (((1 + 2 ^ n.factorization 2) *
      (∏ p ∈ P, ((1 + p ^ n.factorization p) / 2))) *
      ((1 + q ^ n.factorization q) / 2 ^ t)) % 4 = 1 := by
    rw [Nat.mul_mod, hleft0, hoddpart]
  have hright : (q ^ n.factorization q * ∏ p ∈ P, p ^ n.factorization p) % 4 = 3 := by
    rw [Nat.mul_mod, hqmod, hpmod]
  rw [hleft, hright] at hm
  norm_num at hm

end Erdos1052Supply

namespace Erdos1052Supply

private theorem unique_odd_part {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrest : n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) = {q})
    (seed_four : ∀ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)), p % 4 = 1) :
    let x := 1+q^(n.factorization q)
    (x/2^(padicValNat 2 x))%4 = 1 := by
  let x := 1+q^(n.factorization q)
  obtain ⟨hq, _, _⟩ := single_nonseed_facts hrest
  have hx : x ≠ 0 := by dsimp [x]; omega
  have divs : x ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1+p^(n.factorization p)) hq
  have hodd : Odd (ordCompl[2] x) := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two hx
    exact Nat.odd_iff.mpr (by omega)
  have hqf := Nat.mem_primeFactors.mp hq
  have hpos := hqf.1.factorization_pos_of_dvd hqf.2.2 hqf.2.1
  have hnot : ¬ q ∣ x := by
    intro hh
    exact hqf.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self q hpos.ne')).mpr hh)
  have h := odd_divisor_mod_four hn hrest seed_four hodd ((Nat.ordCompl_dvd x 2).trans divs)
    (fun d => hnot (d.trans (Nat.ordCompl_dvd x 2)))
  change (x/2^(padicValNat 2 x))%4=1
  rwa [← Nat.factorization_def x Nat.prime_two]

/-- For every unitary perfect number whose dyadic exponent is even and at
least four, at least two odd prime factors lie outside the dyadic seed.
The proof applies independently of the repeated odd prime factors. -/
theorem two_nonseed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 4 ≤ n.factorization 2) (heven : Even (n.factorization 2)) :
    2 ≤ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card := by
  let Q := n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))
  have hsize := seed_power_bound heven
  have hsum := seed_complement_balance hn heven (by omega)
  by_contra! hlt
  by_cases hempty : Q = ∅
  · change n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card + ∑ _p ∈ Q, _ at hsum
    rw [hempty, Finset.sum_empty] at hsum
    have := single_charge_large (t := 0) (by omega : 0 < n.factorization 2) hsum hsize
    omega
  have hc : Q.card = 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    change Q.card < 2 at hlt
    omega
  obtain ⟨q, hrest⟩ := Finset.card_eq_one.mp hc
  obtain ⟨hq, hq2, _⟩ := single_nonseed_facts hrest
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqo := hqp.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hb := singleton_complement_balance hn heven (by omega) hrest
  have hcharge := single_charge_large (by omega : 0 < n.factorization 2) hb hsize
  obtain ⟨heq, hq4, hshift⟩ := large_component_charge_shape hqo (by omega :
    1 < padicValNat 2 (1+q^(n.factorization q)))
  have seed_four := fun p (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) => seed_prime_mod_four heven hp
  have noLinear (p) (hp : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) : ¬ q ∣ p+1 := by
    intro hd
    obtain ⟨hpn, hp2, hpseed⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hp5 : 5 ≤ p := by have := seed_four p hp; have := hpp.two_le; omega
    exact no_linear_seed_from_four (by omega) (Finset.card_pos.mpr ⟨p,hp⟩)
      hb hsize hshift hp5 (hpp.odd_of_ne_two hp2) hpseed hd hq3 hqo
  have hP : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2,hpn⟩
  exact singleton_balance_impossible ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))) hn hP hrest (by omega) hb
    (pow_padicValNat_dvd) hq4 heq (seed_component_mod_eight hn hrest seed_four noLinear)
    (unique_odd_part hn hrest seed_four)

end Erdos1052Supply

namespace Erdos1052Supply

/-- Only residue-seven primes with odd exponent contribute dyadic charge
beyond the one unit contributed by every odd component. -/
theorem component_charge_weighted {n p : ℕ}
    (h3 : ¬ 3 ∣ n)
    (hparity : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    padicValNat 2 (1 + p ^ n.factorization p) =
      1 + if p % 12 = 7 ∧ Odd (n.factorization p)
          then padicValNat 2 (p + 1) - 1 else 0 := by
  have hpo := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have hlo : 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    simpa only [Nat.add_comm] using UnitaryParity.one_le_power_valuation (e := n.factorization p) hpo
  by_cases hspecial : p % 12 = 7 ∧ Odd (n.factorization p)
  · rw [if_pos hspecial]
    have hv := UnitaryParity.odd_power_valuation hpo hspecial.2
    rw [Nat.add_comm] at hv
    omega
  · rw [if_neg hspecial]
    have hhi : padicValNat 2 (1 + p ^ n.factorization p) ≤ 1 := by
      by_contra! hlarge
      obtain ⟨he, hp4, _⟩ := large_component_charge_shape hpo hlarge
      have hp30 : p % 3 ≠ 0 := by
        intro h
        exact h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
      have hp32 : p % 3 ≠ 2 := by
        intro h
        have := hparity p hp h
        have := Nat.odd_iff.mp he
        omega
      exact hspecial ⟨by omega, he⟩
    omega

/-- Exact count plus excess version of the seed/complement dyadic balance. -/
theorem seed_complement_weighted_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n)
    (hparity : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      ((n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
        ∑ p ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).filter
          (fun p => p % 12 = 7 ∧ Odd (n.factorization p)),
          (padicValNat 2 (p + 1) - 1)) := by
  have hsum : (∑ p ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)),
      padicValNat 2 (1 + p ^ n.factorization p)) =
      (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
        ∑ p ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).filter
          (fun p => p % 12 = 7 ∧ Odd (n.factorization p)),
          (padicValNat 2 (p + 1) - 1) := by
    calc
      _ = ∑ p ∈ n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)),
          (1 + if p % 12 = 7 ∧ Odd (n.factorization p)
            then padicValNat 2 (p + 1) - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1
        exact component_charge_weighted h3 hparity hpn hp2
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Finset.sum_filter]
  rw [← hsum]
  exact seed_complement_balance hn ha ha0

/-- The seed-size estimate forces more than five ninths of total dyadic
charge into the complement count together with its exceptional excess. -/
theorem seed_complement_weighted_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n)
    (hparity : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    5 * (n.factorization 2 + 1) < 9 *
      ((n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
        ∑ p ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).filter
          (fun p => p % 12 = 7 ∧ Odd (n.factorization p)),
          (padicValNat 2 (p + 1) - 1)) :=
  single_charge_large ha0 (seed_complement_weighted_balance hn h3 hparity ha ha0)
    (seed_power_bound ha)

theorem seed_complement_weighted_balance_mod_two {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hparity : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    n.factorization 2 + 1 = ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
      ((n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
        ∑ p ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).filter
          (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1),
          (padicValNat 2 (p + 1) - 1)) := by
  simpa only [Nat.odd_iff] using seed_complement_weighted_balance hn h3 hparity ha ha0

theorem seed_complement_weighted_large_mod_two {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hparity : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    5 * (n.factorization 2 + 1) < 9 *
      ((n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).card +
        ∑ p ∈ (n.primeFactors.erase 2 \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1))).filter
          (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1),
          (padicValNat 2 (p + 1) - 1)) := by
  simpa only [Nat.odd_iff] using seed_complement_weighted_large hn h3 hparity ha ha0

end Erdos1052Supply

theorem main_of_bounds
    (two_nonseed : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      4 ≤ n.factorization 2 → Even (n.factorization 2) →
      2 ≤ ((n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)).card)
    (bound : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
      (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) →
      Even (n.factorization 2) → 0 < n.factorization 2 →
      let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
      let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
      5 * (n.factorization 2 + 1) < 9 * (Q.card + E)) :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨18 * max K1 K2,
    fun n hn S hS hc hna h3 he ha hsimple hparity hz hcard hsrc h4 h5 => ?_⟩
  let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)
  let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1)
  have hfact : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have ha4 : 4 ≤ n.factorization 2 := by omega
  have heven : Even (n.factorization 2) := Nat.even_iff.mpr (by omega)
  have hQ : 2 ≤ Q.card := two_nonseed n hn ha4 heven
  have hb : 5 * (n.factorization 2 + 1) < 9 * (Q.card + E) :=
    bound n hn h3 hparity heven (by omega)
  by_cases hsmall : E ≤ Q.card
  · have hbound : Q.card ≤ K1 :=
      h1 n hn S hS hc hna h3 he ha hsimple hparity hz hcard hsrc h4 h5 hQ hsmall
    have hmax := le_max_left K1 K2
    omega
  · have hbound : E ≤ K2 :=
      h2 n hn S hS hc hna h3 he ha hsimple hparity hz hcard hsrc h4 h5 hQ (lt_of_not_ge hsmall)
    have hmax := le_max_right K1 K2
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  main_of_bounds (fun _ hn ha he => Erdos1052Supply.two_nonseed hn ha he)
    (fun _ hn h3 hp he ha => Erdos1052Supply.seed_complement_weighted_large_mod_two hn h3 hp he ha)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3
