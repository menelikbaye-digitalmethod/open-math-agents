import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3
import Mathlib.Tactic

/-!
Exclude the two-repeat case whenever all prime divisors of the binary exponent
are below 101. The remaining two-repeat case has a unique inert prime and
a predecessor congruence for every prime quotient of a split seed. With at
least three repeats the multiplicity of any inert prime of the exponent costs
one different repeated prime for each power, in addition to 5.

The primitive-order construction is due to @PianothShaveck (#41188).
The two-repeat classification through primes below 61 is in #64105.
An independent small-root split in @jaredwilder's note #266315 addresses
the size of the repeated seed prime; this reduction addresses the prime
divisors of the binary exponent and excludes the four small pairs.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_quot_mod three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem fact2_eq (n : ℕ) : n.factorization 2 = padicValNat 2 n :=
  Nat.factorization_def n Nat.prime_two

theorem fact_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  have := Finsupp.mem_support_iff.mp h
  omega

theorem cop2 {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) : Nat.Coprime c 2 :=
  (Nat.coprime_primes hc Nat.prime_two).mpr hc2

theorem dvd_of_dvd_two_mul {n c : ℕ} (hc : Nat.Coprime c 2) (h : c ∣ 2 * n) : c ∣ n :=
  hc.dvd_of_dvd_mul_left h

-- A divisor of one factor 1 + q^e(q) divides 2n.
theorem dvd_two_mul_of_src {n q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hc : c ∣ 1 + q ^ n.factorization q) : c ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact hc.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)

-- primitiveWitness is due to @PianothShaveck, project PR #41188.
theorem primitiveWitness {n p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ^ (k+1) ∣ padicValNat 2 n) :
    ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      orderOf (-2 : ZMod r) = p ^ (k+1) := by
  have hpodd : Odd p := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_succ] at ha
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp ha).1).2
  let z := 2 ^ (p ^ k)
  obtain ⟨Q, heq, hmod⟩ := exists_quot_mod (z := z) hpodd
  have hcon : Q ≡ p [MOD z+1] := hmod
  have hthree : 3 ∣ z+1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp (hpodd.pow))
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q (Eq.trans (hcon.of_dvd hthree) hp3)
  have hlarge : r ∣ 2 ^ (p ^ (k+1)) + 1 := by
    rw [pow_succ, pow_mul, add_comm]
    change r ∣ 1 + z ^ p
    rw [heq]
    exact Dvd.dvd.mul_left hrQ _
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hrp : r ∣ p := ((hcon.of_dvd hz).dvd_iff dvd_rfl).mp hrQ
    have her := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst r
    let : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod p) = 0 at hzero
    push_cast at hzero
    rw [ZMod.pow_card_pow] at hzero
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff (3 : ℕ) p).mp (by norm_num at hzero ⊢; exact hzero)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    omega
  have hroot : r ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht] at ha ⊢
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ p ^ (k+1)) 1 (Nat.odd_mul.mp ha).2
    rw [one_pow, ← pow_mul] at h
    exact hlarge.trans h
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 (pow_ne_zero (k+1) hp.ne_zero)
    have := (Nat.dvd_add_right h).mp hlarge
    omega
  have hn0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hdiv := dvd_two_mul_of_src hn htwo (c := r) (by rwa [fact2_eq, add_comm])
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) hdiv
  have hmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hpos := fact_pos hmem
  have hne : n.factorization r ≠ 1 := fun h => simple r hmem hr2 h hr3
  refine ⟨r, (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩,
    hr3, hroot, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · rw [(hpodd.pow : Odd (p ^ k)).neg_pow]
    intro h
    apply hsmall
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -h
  · rw [(hpodd.pow : Odd (p ^ (k+1))).neg_pow]
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hlarge
    push_cast at h
    linear_combination -h


theorem five_not_seed {a : ℕ} (ha : a % 2 = 1) : ¬5 ∣ 2^a + 1 := by
  have h4 : 2^4 ≡ 1 [MOD 5] := by decide
  have hc : 2^a ≡ 2^(a%4) [MOD 5] := calc
    2^a = 2^(a%4)*(2^4)^(a/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(a%4)*1^(a/4) [MOD 5] := Nat.ModEq.mul_left _ (h4.pow _)
    _ = _ := by simp
  rw [Nat.dvd_iff_mod_eq_zero, show (2^a+1)%5=(2^(a%4)+1)%5 from hc.add_right 1]
  rcases (show a%4=1 ∨ a%4=3 by omega) with h|h <;> rw [h] <;> decide



theorem multiplicity {n p j : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (simple : ∀ q∈n.primeFactors,q≠2 → n.factorization q=1 → q%3≠2)
    (hm : padicValNat 2 n%6=5) (five : 5∈S)
    (pp : p.Prime) (pm : p%3=2) (div : p^j∣padicValNat 2 n) : j+1≤S.card := by
  classical
  let orders := (S.erase 5).image fun t => orderOf (-2:ZMod t)
  have sub : (Finset.range j).image (fun k => p^(k+1)) ⊆ orders := by
    intro x mem
    obtain ⟨k,kl,rfl⟩ := Finset.mem_image.mp mem
    have lt := Finset.mem_range.mp kl
    have small := (pow_dvd_pow p (by omega : k+1≤j)).trans div
    obtain ⟨t,ts,_,seed,eq⟩ := primitiveWitness hn hs simple (Nat.odd_iff.mpr (by omega)) pp pm small
    have ne : t≠5 := fun e => five_not_seed (by omega) (e ▸ seed)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_erase.mpr ⟨ne,ts⟩,eq⟩
  have inj : Function.Injective (fun k : ℕ => p^(k+1)) := by
    intro i k eq
    exact Nat.succ.inj (Nat.pow_right_injective pp.one_lt eq)
  have bound := (Finset.card_le_card sub).trans (Finset.card_image_le : orders.card≤(S.erase 5).card)
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at bound
  have eq := Finset.card_erase_add_one five
  omega

/-- Two repeats force a large prime divisor and a congruence for prime seed quotients. -/
def H1 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q,q∈({5,r}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) →
    (∀ q∈n.primeFactors,q≠2 → n.factorization q=1 → q%3≠2) →
    padicValNat 2 n%6=5 → n.factorization 3=1 → r≠5 →
    (∃ q : ℕ,q.Prime ∧ q∣padicValNat 2 n ∧ 101≤q) ∧ (∃ p u : ℕ, p.Prime ∧ p%3=2 ∧ padicValNat 2 n=p*u ∧ r%3=2 ∧
       orderOf (-2:ZMod r)=p ∧ (∀ t : ℕ,t.Prime → t∣u → t%3=1) ∧
       ∀ d q : ℕ,d∣padicValNat 2 n → 7≤d → d%6=1 → q.Prime → 2^d+1=3*q → p∣d-2)

/-- Uniform bound in the remaining two-repeat case. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ r : ℕ,S={5,r} → (∃ q : ℕ,q.Prime ∧ q∣padicValNat 2 n ∧ 101≤q) → (∃ p u : ℕ, p.Prime ∧ p%3=2 ∧ padicValNat 2 n=p*u ∧ r%3=2 ∧
       orderOf (-2:ZMod r)=p ∧ (∀ t : ℕ,t.Prime → t∣u → t%3=1) ∧
       ∀ d q : ℕ,d∣padicValNat 2 n → 7≤d → d%6=1 → q.Prime → 2^d+1=3*q → p∣d-2) → padicValNat 2 n ≤ A

/-- Uniform bound with at least three repeats and the multiplicity restriction. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    3≤S.card →
    (∀ p j : ℕ,p.Prime → p%3=2 → p^j∣padicValNat 2 n → j+1≤S.card) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H3 := by
  rintro classify ⟨A,two⟩ ⟨B,many⟩
  refine ⟨max A B,?_⟩
  intro n hn S hs card inad e3 hm lo parity balance five even5 f13 f313 seed f11 f43 f683 sim evenS witness source
  by_cases count : S.card=2
  · have ce := Finset.card_erase_add_one five
    obtain ⟨r,er⟩ := Finset.card_eq_one.mp (show (S.erase 5).card=1 by omega)
    have pair : S={5,r} := calc
      S = insert 5 (S.erase 5) := (Finset.insert_erase five).symm
      _ = {5,r} := by rw [er]
    have r5 : r≠5 := by intro eq; simp [pair,eq] at count
    obtain ⟨large,form⟩ := classify n r hn (pair ▸ hs) sim hm e3 r5
    exact (two n hn S hs card inad e3 hm lo parity balance five even5 f13 f313 seed f11 f43 f683 sim evenS witness source r pair large form).trans (le_max_left _ _)
  · exact (many n hn S hs card inad e3 hm lo parity balance five even5 f13 f313 seed f11 f43 f683 sim evenS witness source (by omega)
      (fun _ _ pp pm div => multiplicity hn hs sim hm five pp pm div)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2
