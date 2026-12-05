import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1
import Mathlib.Tactic

/-!
The binary exponent is 5 modulo 6, and 3 divides the unitary perfect number exactly once.
For two repeated odd primes including 5, H1 identifies the unique prime factor of the
binary exponent that is 2 modulo 3. It also classifies all pairs when every prime
factor of the binary exponent is below 61. The other hypotheses retain only the
large-prime two-repeat case, the case with 5 absent, and the case of at least
three repeats including 5. The order witness in the last two cases is due to
@PianothShaveck (#41188). The source divisibility lemmas use #44760.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1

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



/-- Unique prime factor 2 modulo 3, and the complete small-prime classification. -/
def H1 : Prop :=
  ∀ (n r : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ q, q ∈ ({5,r} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2) →
    padicValNat 2 n%6=5 → ¬5∣2^padicValNat 2 n+1 →
    (∃ p u : ℕ, p.Prime ∧ p%3=2 ∧ padicValNat 2 n=p*u ∧
       r%3=2 ∧ orderOf (-2 : ZMod r)=p ∧ ∀ q : ℕ, q.Prime → q∣u → q%3=1) ∧
    ((∀ q : ℕ, q.Prime → q∣padicValNat 2 n → q<61) →
      (padicValNat 2 n=5 ∧ r=11) ∨
      (padicValNat 2 n=11 ∧ r=683) ∨
      (padicValNat 2 n=17 ∧ r=43691) ∨
      (padicValNat 2 n=23 ∧ r=2796203))

/-- Neither 5 nor any odd simple prime that is 2 modulo 3 can supply an order layer. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    ¬5∣n → (∀ p k : ℕ, p.Prime → p%3=2 → p^(k+1)∣padicValNat 2 n →
      ∃ r ∈ S, r≠5 ∧ r%3=2 ∧ r∣2^padicValNat 2 n+1 ∧ orderOf (-2 : ZMod r)=p^(k+1)) → padicValNat 2 n ≤ A

/-- Only a binary exponent with a prime divisor at least 61 remains in the two-repeat case. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    ∀ r : ℕ, S={5,r} → (∃ p u : ℕ, p.Prime ∧ p%3=2 ∧ padicValNat 2 n=p*u ∧
       r%3=2 ∧ orderOf (-2 : ZMod r)=p ∧ ∀ q : ℕ, q.Prime → q∣u → q%3=1) →
    (∃ q : ℕ, q.Prime ∧ q∣padicValNat 2 n ∧ 61≤q) → padicValNat 2 n ≤ A

/-- Three or more repeated odd primes including 5, with every inert prime-power layer witnessed. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    5∈S → 3≤S.card → (∀ p k : ℕ, p.Prime → p%3=2 → p^(k+1)∣padicValNat 2 n →
      ∃ r ∈ S, r≠5 ∧ r%3=2 ∧ r∣2^padicValNat 2 n+1 ∧ orderOf (-2 : ZMod r)=p^(k+1)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1.H2 := by
  rintro classify ⟨A,none⟩ ⟨B,two⟩ ⟨C,many⟩
  refine ⟨max 23 (max A (max B C)),?_⟩
  intro n hn S hs card inad pos hm budget seed three nf threeS e3 no3 residue
  have simple : ∀ q∈n.primeFactors,q≠2 → n.factorization q=1 → q%3≠2 := by
    intro q mem q2 eq bad
    have q3 : q≠3 := by omega
    have out : q∉S := by
      intro inside
      have hit := (hs q).mp inside
      have bound := (hit.1.pow_dvd_iff_le_factorization hn.2.ne').mp hit.2.2
      omega
    have := residue q mem q2 q3 out
    omega
  have layers : (∀ p k : ℕ, p.Prime → p%3=2 → p^(k+1)∣padicValNat 2 n →
      ∃ r ∈ S, r≠5 ∧ r%3=2 ∧ r∣2^padicValNat 2 n+1 ∧ orderOf (-2 : ZMod r)=p^(k+1)) := by
    intro p k pp pm div
    obtain ⟨r,mem,rm,rs,ro⟩ := primitiveWitness hn hs simple (Nat.odd_iff.mpr (by omega)) pp pm div
    exact ⟨r,mem,fun e => nf (e ▸ rs),rm,rs,ro⟩
  by_cases five : 5∈S
  · by_cases count : S.card=2
    · have ce := Finset.card_erase_add_one five
      obtain ⟨r,er⟩ := Finset.card_eq_one.mp (show (S.erase 5).card=1 by omega)
      have pair : S={5,r} := calc
        S = insert 5 (S.erase 5) := (Finset.insert_erase five).symm
        _ = {5,r} := by rw [er]
      obtain ⟨unique,small⟩ := classify n r hn (pair ▸ hs) simple hm nf
      by_cases big : (∃ q : ℕ, q.Prime ∧ q∣padicValNat 2 n ∧ 61≤q)
      · have bound := two n hn S hs card inad pos hm budget seed three nf threeS e3 no3 residue r pair unique big
        omega
      · have shapes := small (by intro q qp qd; by_contra! lt; exact big ⟨q,qp,qd,lt⟩)
        rcases shapes with row|row|row|row <;> obtain ⟨eq,_⟩ := row <;> omega
    · have bound := many n hn S hs card inad pos hm budget seed three nf threeS e3 no3 residue five (by omega) layers
      omega
  · have absent : ¬5∣n := by
      intro div
      have mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),div,hn.2.ne'⟩
      exact (by decide : (5:ℕ)%3≠1) (residue 5 mem (by decide) (by decide) five)
    have bound := none n hn S hs card inad pos hm budget seed three nf threeS e3 no3 residue absent layers
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1
