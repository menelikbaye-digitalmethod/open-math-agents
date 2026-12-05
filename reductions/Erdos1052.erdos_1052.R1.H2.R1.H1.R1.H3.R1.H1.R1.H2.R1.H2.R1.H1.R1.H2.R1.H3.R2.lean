import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Fix P = 65537 and write the binary exponent as 16b with b odd. For every
positive i, P^i divides b exactly when a prime congruent to 2 modulo 3
dividing 2^(16b)+1 has order 32*P^i for the residue 2. Distinct levels
have distinct witnesses. At most one level can have only the exceptional
3-supplier as a witness. This separates the bound into a bound on the
P-free cofactor and a bound on order levels carried by repeated primes.
-/

-- Credit: @donghanee

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (two_pow_add_one_dvd_n)

private theorem prime_fermat : Nat.Prime 65537 := by norm_num
private theorem odd_fermat : Odd (65537 : ℕ) := by decide

private theorem prime_two_mod_three {m : ℕ} :
    m % 3 = 2 → ∃ q, Nat.Prime q ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact fun h => ⟨q, hq, h, dvd_rfl⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have hd : a % 3 = 2 ∨ b % 3 = 2 := by
      by_contra! hn
      have h1 : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have h2 : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp_all
    rcases hd with h | h
    · obtain ⟨q, hq, hm, hd⟩ := ha h
      exact ⟨q, hq, hm, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨q, hq, hm, hd⟩ := hb h
      exact ⟨q, hq, hm, dvd_mul_of_dvd_right hd _⟩

/-- Removing the inherited factor and one extra copy of the odd prime p leaves
a factor congruent to two modulo three, coprime to the inherited factor. -/
theorem layer_cofactor {p x : ℕ} (hpPrime : p.Prime) (hpOdd : Odd p) (hpm : p % 3 = 2)
    (hx : Even x) (hm : x % 3 = 1) (hp : p ∣ x + 1) :
    ∃ r : ℕ, x ^ p + 1 = (x + 1) * (p * r) ∧
      r % 3 = 2 ∧ r.Coprime (x + 1) := by
  let : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hl : ∀ {q : ℕ}, q.Prime → q ∣ x + 1 →
      padicValNat q (x ^ p + 1) = padicValNat q (x + 1) + padicValNat q p := by
    intro q hq hd
    let : Fact q.Prime := ⟨hq⟩
    have hno : ¬q ∣ x := fun h => hq.not_dvd_one (by simpa using Nat.dvd_sub hd h)
    have ho : Odd q := hq.odd_of_ne_two (by rintro rfl; obtain ⟨u, hu⟩ := hx; omega)
    simpa only [one_pow] using padicValNat.pow_add_pow ho hd hno hpOdd
  obtain ⟨s, hs⟩ : x + 1 ∣ x ^ p + 1 := by
    simpa only [one_pow] using hpOdd.nat_add_dvd_pow_add_pow x 1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hval (q : ℕ) (hq : q.Prime) (hd : q ∣ x + 1) :
      padicValNat q s = padicValNat q p := by
    let : Fact q.Prime := ⟨hq⟩
    have hv := hl hq hd
    rw [hs, padicValNat.mul (by omega) hs0] at hv
    omega
  have hv := hval p hpPrime hp
  rw [padicValNat.self hpPrime.one_lt] at hv
  obtain ⟨r, hr⟩ : p ∣ s := (dvd_iff_padicValNat_ne_zero hs0).2 (by omega)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; contradiction
  refine ⟨r, hr ▸ hs, ?_, ?_⟩
  · have he := congrArg (fun z : ℕ => z % 3) (hs.trans (congrArg ((x+1) * ·) hr))
    have hpow : x ^ p % 3 = 1 := by rw [Nat.pow_mod, hm, one_pow]; decide
    change (x ^ p + 1) % 3 = ((x + 1) * (p * r)) % 3 at he
    rw [Nat.mul_mod, Nat.add_mod x 1, hm, Nat.mul_mod p r, hpm, Nat.add_mod (x ^ p) 1, hpow] at he
    change 2 = (2 * ((2 * (r % 3)) % 3)) % 3 at he
    omega
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn
    have hqr : q ∣ r := hd.trans (Nat.gcd_dvd_left _ _)
    have hqx : q ∣ x + 1 := hd.trans (Nat.gcd_dvd_right _ _)
    let : Fact q.Prime := ⟨hq⟩
    have hvq := hval q hq hqx
    rw [hr, padicValNat.mul hpPrime.ne_zero hr0] at hvq
    exact (dvd_iff_padicValNat_ne_zero hr0).mp hqr (by omega)

/-- The odd exponent converts divisibility by a plus-one term into a multiplicative order. -/
private theorem signed_pow {q m : ℕ} (hm : Odd m) :
    (-65536 : ZMod q) ^ m = 1 ↔ q ∣ (65536 : ℕ) ^ m + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    hm.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- A fresh prime of residue two modulo three appears at every 65537-power level. -/
theorem layer_prime (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ 65536 ^ 65537 ^ (j+1) + 1 ∧
      orderOf (-65536 : ZMod q) = 65537 ^ (j+1) := by
  let x : ℕ := 65536 ^ 65537 ^ j
  have hj : Odd ((65537 : ℕ) ^ j) := odd_fermat.pow
  have hmod : x % 3 = 1 := by
    dsimp [x]; rw [Nat.pow_mod]; norm_num
  have heven : Even x := Even.pow_of_ne_zero (by decide : Even (65536 : ℕ)) (by positivity)
  have hp : 65537 ∣ x + 1 := by
    simpa only [x, one_pow] using hj.nat_add_dvd_pow_add_pow 65536 1
  have heq : (65536 : ℕ) ^ 65537 ^ (j+1) + 1 = x ^ 65537 + 1 := by
    rw [pow_succ (65537 : ℕ), pow_mul]
  obtain ⟨r, hr, hr3, hc⟩ := layer_cofactor prime_fermat odd_fermat (by decide) heven hmod hp
  obtain ⟨q, hq, hq3, hqr⟩ := prime_two_mod_three hr3
  have hnew : q ∣ 65536 ^ 65537 ^ (j+1) + 1 := by
    rw [heq, hr]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqr _) _
  have hold : ¬q ∣ 65536 ^ 65537 ^ j + 1 := by
    intro hd
    exact hq.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hc ▸ Nat.dvd_gcd hqr hd)
  refine ⟨q, hq, hq3, hnew, Nat.eq_prime_pow_of_dvd_least_prime_pow prime_fermat ?_ ?_⟩
  · exact fun h => hold ((signed_pow hj).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  · exact orderOf_dvd_of_pow_eq_one ((signed_pow odd_fermat.pow).mpr hnew)

/-- An order level occurs among the divisors of the binary component exactly
when the corresponding power of 65537 divides its odd exponent. -/
theorem level_iff {b j : ℕ} (hb : Odd b) :
    65537 ^ (j+1) ∣ b ↔ ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧
      q ∣ 65536 ^ b + 1 ∧ orderOf (-65536 : ZMod q) = 65537 ^ (j+1) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨q, hq, hq3, hd, ho⟩ := layer_prime j
    have hoc : Odd c := (Nat.odd_mul.mp (hc ▸ hb)).2
    have lift : 65536 ^ 65537 ^ (j+1) + 1 ∣ 65536 ^ b + 1 := by
      rw [hc, pow_mul]
      simpa only [one_pow] using hoc.nat_add_dvd_pow_add_pow (65536 ^ 65537 ^ (j+1)) 1
    exact ⟨q, hq, hq3, hd.trans lift, ho⟩
  · rintro ⟨q, _, _, hd, ho⟩
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one ((signed_pow hb).mpr hd)

/-- If the signed residue has odd order d, then 2 itself has order exactly 32d. -/
theorem binary_order {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : Odd d)
    (ho : orderOf (-65536 : ZMod q) = d) :
    orderOf (2 : ZMod q) = 32 * d ∧ 32 * d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact (Nat.prime_two.eq_one_or_self_of_dvd q hdiv).elim hq.ne_one hq2
  have h16 : (2 : ZMod q) ^ 16 = 65536 := by norm_num
  have hneg : ((2 : ZMod q) ^ d) ^ 16 = -1 := by
    have h := pow_orderOf_eq_one (-65536 : ZMod q)
    rw [ho, hd.neg_pow, ← h16, ← pow_mul, Nat.mul_comm 16 d, pow_mul] at h
    linear_combination -h
  have h32 : ((2 : ZMod q) ^ d) ^ 32 = 1 := by
    rw [show 32 = 16 * 2 by decide, pow_mul, hneg]; norm_num
  have h32ord : orderOf ((2 : ZMod q) ^ d) = 32 := by
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow (k := 4) Nat.prime_two
    · intro he
      have he' : ((2 : ZMod q) ^ d) ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp he
      exact h2 (by linear_combination hneg - he')
    · exact orderOf_dvd_of_pow_eq_one h32
  have ds : d ∣ orderOf (2 : ZMod q) := by
    have heq : (2 : ZMod q) ^ (d * 16 + 16) = -65536 := by
      rw [pow_add, pow_mul, hneg, h16, neg_one_mul]
    rw [← ho, ← heq]
    exact orderOf_pow_dvd _
  have hcop : Nat.Coprime 32 d :=
    (Nat.coprime_two_left.mpr hd).pow_left 5
  have hlow := hcop.mul_dvd_of_dvd_of_dvd (h32ord ▸ orderOf_pow_dvd (x := (2 : ZMod q)) d) ds
  have hup : orderOf (2 : ZMod q) ∣ 32 * d := by
    apply orderOf_dvd_of_pow_eq_one
    rwa [Nat.mul_comm, pow_mul]
  have heq := Nat.dvd_antisymm hup hlow
  exact ⟨heq, heq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)⟩

/-- A standard multiplicative-order characterization of divisibility by each
power of 65537. In particular the prime at level i is at least 32*65537^i+1. -/
theorem binary_level_iff {b j : ℕ} (hb : Odd b) :
    65537 ^ (j+1) ∣ b ↔ ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ 65536 ^ b + 1 ∧
      orderOf (2 : ZMod q) = 32 * 65537 ^ (j+1) ∧ 32 * 65537 ^ (j+1) ∣ q-1 := by
  constructor
  · intro h
    obtain ⟨q, hq, hm, hd, ho⟩ := (level_iff hb).mp h
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨v, hv⟩ := (Even.pow_of_ne_zero (by decide : Even (65536 : ℕ)) hb.pos.ne')
      omega
    exact ⟨q, hq, hm, hd, binary_order hq hq2 odd_fermat.pow ho⟩
  · rintro ⟨q, _, _, hd, ho, _⟩
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    have h16 : (2 : ZMod q) ^ 16 = 65536 := by norm_num
    have hneg : ((2 : ZMod q) ^ 16) ^ b = -1 := by rw [h16]; linear_combination h
    have hone : (2 : ZMod q) ^ (32 * b) = 1 := by
      rw [show 32 * b = (16 * b) * 2 by omega, pow_mul, pow_mul, hneg]; norm_num
    have hdiv := orderOf_dvd_of_pow_eq_one hone
    rw [ho] at hdiv
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32) hdiv

/-- The exact 65537-adic budget of the binary and odd components. -/
theorem supply_balance {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 16 * b) (hb : Odd b) :
    n.factorization 65537 = 1 + padicValNat 65537 b +
      ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 65537 := by
  let : Fact (Nat.Prime 65537) := ⟨prime_fermat⟩
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hall : (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 65537)
      = n.factorization 65537 := by
    rw [← Nat.factorization_prod_apply (fun _ _ => by positivity), prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬65537 ∣ 2), zero_add]
  have hbin : (1 + 2 ^ n.factorization 2).factorization 65537 = 1 + padicValNat 65537 b := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm,
      Nat.factorization_def _ prime_fermat]
    change padicValNat 65537 (65536 ^ b + 1) = _
    have hv := padicValNat.pow_add_pow (p := 65537) odd_fermat
      (x := 65536) (y := 1) (by decide) (by decide) hb
    simpa only [one_pow, show (65536 : ℕ)+1 = 65537 by decide,
      padicValNat.self (by decide : 1 < 65537)] using hv
  have hsplit := Finset.sum_erase_add n.primeFactors
    (fun q => (1 + q ^ n.factorization q).factorization 65537) h2
  rw [hall, hbin] at hsplit
  omega

/-- A second-level prime congruent to one modulo three, distinct from every
witness in binary_level_iff. Primality and the modular power have short certificates. -/
theorem extra_prime : Nat.Prime 9895906642177 := by
  refine lucas_primality 9895906642177 (5 : ZMod 9895906642177) (by reduce_mod_char) ?_
  intro q hq hd
  have hf : (9895906642177 : ℕ) - 1 = 2^8 * 3^2 * 65537^2 := by decide
  rw [hf] at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 65537 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_fermat).mp (hq.dvd_of_dvd_pow h)))
  rcases hcases with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem extra_prime_dvd {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 16 * b) (hb : Odd b) (hdiv : 65537 ^ 2 ∣ b) :
    9895906642177 ∈ n.primeFactors := by
  obtain ⟨c, hc⟩ := hdiv
  have hoc : Odd c := (Nat.odd_mul.mp (hc ▸ hb)).2
  have hbase : 9895906642177 ∣ (65536 : ℕ) ^ 4295098369 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    reduce_mod_char
  have hd : 9895906642177 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul, hc, pow_mul, show (2 : ℕ) ^ 16 = 65536 by decide,
      show (65537 : ℕ) ^ 2 = 4295098369 by decide]
    apply hbase.trans
    simpa only [one_pow] using hoc.nat_add_dvd_pow_add_pow ((65536 : ℕ) ^ 4295098369) 1
  exact Nat.mem_primeFactors.mpr ⟨extra_prime, hd.trans (two_pow_add_one_dvd_n hn), hn.2.ne'⟩

/-- Among two consecutive positive order levels, at least one witness lies in S.
Primes at different levels have different orders, so only one can equal t. -/
theorem bound_depth {n b t C : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 16 * b) (hb : Odd b)
    (hS : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t → q % 3 = 2 → q ∈ S)
    (hbound : ∀ q ∈ S, ∀ i : ℕ, q % 3 = 2 → q ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (2 : ZMod q) = 32 * 65537 ^ (i+1) → i+1 ≤ C) :
    padicValNat 65537 b ≤ C+1 := by
  let : Fact (Nat.Prime 65537) := ⟨prime_fermat⟩
  have bin : 2 ^ padicValNat 2 n + 1 = 65536 ^ b + 1 := by rw [ha, pow_mul]; rfl
  have level (i : ℕ) (hi : i+1 ≤ padicValNat 65537 b) (hC : C < i+1) :
      orderOf (2 : ZMod t) = 32 * 65537 ^ (i+1) := by
    obtain ⟨q, hq, hm, hd, ho, hsize⟩ := (binary_level_iff hb).mp ((padicValNat_dvd_iff_le_of_ne_one (by decide : (65537 : ℕ) ≠ 1) hb.pos.ne').2 hi)
    have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq, hd.trans (bin ▸ two_pow_add_one_dvd_n hn), hn.2.ne'⟩
    have hlarge := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hsize
    have hpos : 0 < (65537 : ℕ) ^ (i+1) := by positivity
    by_cases ht : q = t
    · subst t; exact ho
    · exact False.elim (hC.not_ge (hbound q (hS q hqn (by omega) (by omega) (by omega) ht hm) i hm (bin ▸ hd) ho))
  by_contra! h
  have h1 := level C (by omega) (by omega)
  have h2 := level (C+1) (by omega) (by omega)
  have he := h1.symm.trans h2
  have hlt : (65537 : ℕ) ^ (C+1) < 65537 ^ (C+1+1) :=
    (pow_lt_pow_iff_right₀ (by decide : 1 < (65537 : ℕ))).2 (by omega)
  exact hlt.ne (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) he)

/-- Bound the P-free cofactor, with the exact odd-component supply available. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n) →
    ∀ b : ℕ, padicValNat 2 n = 16 * b →
      n.factorization 65537 = 1 + padicValNat 65537 b +
        ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 65537 →
      (65537 ^ 2 ∣ b → 9895906642177 ∈ n.primeFactors) →
      b / 65537 ^ padicValNat 65537 b ≤ B

/-- Bound the positive order levels carried by repeated primes in the binary component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n) →
    ∀ q ∈ S, ∀ i : ℕ, q % 3 = 2 → q ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (2 : ZMod q) = 32 * 65537 ^ (i+1) → i+1 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨16 * (B * 65537 ^ (C+1)), ?_⟩
  intro n hn S hS hcard h3 he3 he5 hsupply h5 hbal hweights hres ht
  let b := padicValNat 2 n / 16
  have ha : padicValNat 2 n = 16 * b := by dsimp [b]; omega
  have hb : Odd b := Nat.odd_iff.mpr (by dsimp [b]; omega)
  have hfree := hB n hn S hS hcard h3 he3 he5 hsupply h5 hbal hweights hres ht b ha
    (supply_balance hn ha hb) (extra_prime_dvd hn ha hb)
  have hlevels := hC n hn S hS hcard h3 he3 he5 hsupply h5 hbal hweights hres ht
  obtain ⟨t, _, _, _, _, _, _, _, hclass, _⟩ := ht
  have hdepth := bound_depth (S := S) (t := t) hn ha hb
    (fun q hq h2 h3' h5' ht' hm => ((hclass q hq h2 h3' h5' ht').1 hm).2) hlevels
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 65537) hdepth
  have hprod := Nat.mul_le_mul hfree hpow
  rw [Nat.div_mul_cancel (pow_padicValNat_dvd : 65537 ^ padicValNat 65537 b ∣ b)] at hprod
  rw [ha]
  exact Nat.mul_le_mul_left 16 hprod

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R2
