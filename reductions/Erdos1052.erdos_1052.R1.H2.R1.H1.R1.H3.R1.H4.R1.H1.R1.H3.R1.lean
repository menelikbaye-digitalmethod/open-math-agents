import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Primitive-prime amplification for either parity of the seed base.
The primitive-prime argument generalizes the merged reduction in #40529. -/

namespace Erdos1052AnySeedAmplification

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem seed_ne_zero (x p j : ℕ) : (x ^ (p ^ j) + 1) ≠ 0 := Nat.succ_ne_zero _

private theorem seed_mod_three {x : ℕ} (hx : x % 3 = 1) (p j : ℕ) : (x ^ (p ^ j) + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, hx]
  simp

/-- The quotient of an odd power sum by its initial sum is odd. -/
theorem quotient_odd_of_odd_power {u k d : ℕ} (hk : Odd k)
    (h : u^k+1 = (u+1)*d) : Odd d := by
  by_cases hu : Even u
  · have hOdd : Odd (u^k+1) := (hu.pow_of_ne_zero (Odd.pos hk).ne').add_one
    exact (Nat.odd_mul.mp (h ▸ hOdd)).2
  have huOdd := Nat.not_even_iff_odd.mp hu
  have huMod := Nat.odd_iff.mp huOdd
  have hPred : 2 ∣ u-1 := ⟨u/2,(Nat.two_mul_odd_div_two huMod).symm⟩
  have hSquareDvd : (u+1)*2 ∣ u^2-1 := by
    simpa only [← Nat.pow_two_sub_pow_two u 1,one_pow] using Nat.mul_dvd_mul_left (u+1) hPred
  have hSquare : u^2 ≡ 1 [MOD (u+1)*2] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ u^2 from Nat.pow_pos huOdd.pos)).mpr hSquareDvd).symm
  obtain ⟨j,rfl⟩ := hk
  have hPow : u^(2*j+1) ≡ u [MOD (u+1)*2] := by
    rw [pow_add,pow_mul,pow_one]
    simpa only [one_pow,one_mul] using (hSquare.pow j).mul_right u
  have hProduct : (u+1)*d ≡ (u+1)*1 [MOD (u+1)*2] := by
    simpa only [h,mul_one] using hPow.add_right 1
  exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (Nat.succ_ne_zero u) hProduct)

theorem seed_dvd_next {x p : ℕ} (hp : Odd p) (j : ℕ) : (x ^ (p ^ j) + 1) ∣ (x ^ (p ^ (j + 1)) + 1) := by
  rw [pow_succ p j, pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (x ^ p ^ j) 1 hp

private theorem prime_dvd_all_seeds {x p : ℕ} (hp : Odd p) (hx : p ∣ x + 1) :
    ∀ j, p ∣ (x ^ (p ^ j) + 1) := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ j ih => exact ih.trans (seed_dvd_next hp j)

private theorem quotient_val
    {x p j d r : ℕ} (hp : Odd p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrDvd : r ∣ (x ^ (p ^ j) + 1)) (hd : (x ^ (p ^ (j + 1)) + 1) = (x ^ (p ^ j) + 1) * d) (hd0 : d ≠ 0) :
    padicValNat r d = padicValNat r p := by
  let : Fact r.Prime := ⟨hr⟩
  have hrNot : ¬r ∣ x ^ (p ^ j) := fun h =>
    hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (show r ∣ x ^ (p ^ j) + 1 from hrDvd))
  have hlte := padicValNat.pow_add_pow (x := x ^ (p ^ j)) (y := 1)
    (hr.odd_of_ne_two hr2) hrDvd hrNot hp
  simp only [one_pow, ← pow_mul, ← pow_succ] at hlte
  change padicValNat r ((x ^ (p ^ (j + 1)) + 1)) =
    padicValNat r ((x ^ (p ^ j) + 1)) + padicValNat r p at hlte
  rw [hd, padicValNat.mul (seed_ne_zero x p j) hd0] at hlte
  exact Nat.add_left_cancel hlte

private theorem primitive_order_dvd
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ (x ^ (p ^ (j + 1)) + 1)) (hold : ¬ q ∣ (x ^ (p ^ j) + 1)) :
    p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

/-- Every exponent stage contributes a new prime congruent to 2 modulo 3.
The new prime also has a controlled multiplicative order. -/
theorem primitive_prime
    {x p : ℕ} (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ (x ^ (p ^ (j + 1)) + 1) ∧
      ¬ q ∣ (x ^ (p ^ j) + 1) ∧ p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  obtain ⟨d, hd⟩ := seed_dvd_next (x := x) hpodd j
  have hd0 : d ≠ 0 := by
    intro h
    rw [h,mul_zero] at hd
    exact seed_ne_zero x p (j + 1) hd
  have hd3 : d % 3 = 1 := by
    have h := congrArg (fun n : ℕ => n % 3) hd
    rw [seed_mod_three hx3, Nat.mul_mod, seed_mod_three hx3] at h
    omega
  have hvd := quotient_val hpodd hp hp2 (prime_dvd_all_seeds hpodd hpx j) hd hd0
  rw [padicValNat_self] at hvd
  obtain ⟨k, hk⟩ := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega : padicValNat p d ≠ 0)
  have hk3 : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, hp3] at hd3
    omega
  obtain ⟨q, hq, hqk, hq3⟩ := exists_prime_mod3 k hk3
  have hqd : q ∣ d := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
  have hnew : q ∣ (x ^ (p ^ (j + 1)) + 1) := hd.symm ▸ dvd_mul_of_dvd_right hqd _
  have hPowerEq := hd
  rw [pow_succ p j,pow_mul] at hPowerEq
  have hdOdd : Odd d := quotient_odd_of_odd_power hpodd hPowerEq
  have hq2 : q ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr (h ▸ hqd))
  have hqne : q ≠ p := by
    intro he
    subst q
    have hpow : p ^ 2 ∣ d := by
      rw [hk, pow_two]
      exact Nat.mul_dvd_mul_left p hqk
    have := (padicValNat_dvd_iff_le hd0).mp hpow
    omega
  have hold : ¬ q ∣ (x ^ (p ^ j) + 1) := by
    intro hc
    let : Fact q.Prime := ⟨hq⟩
    have hval := quotient_val hpodd hq hq2 hc hd hd0
    have hval0 : padicValNat q d ≠ 0 := (dvd_iff_padicValNat_ne_zero hd0).mp hqd
    have hqp : q ∣ p := (dvd_iff_padicValNat_ne_zero hp.ne_zero).mpr (hval ▸ hval0)
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  exact ⟨q, hq, hq2, hq3, hnew, hold, primitive_order_dvd hp hp2 hq hnew hold⟩

theorem seed_has_distinct_primes
    {x p : ℕ} (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ U : Finset ℕ, U.card = j + 1 ∧ ∀ q ∈ U, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ (x ^ (p ^ j) + 1) := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro q hq
    have h : q = p := Finset.mem_singleton.mp hq
    simpa [h] using And.intro hp (And.intro hp2 (And.intro hp3 hpx))
  | succ j ih =>
    obtain ⟨U, hcard, hU⟩ := ih
    obtain ⟨q, hq, hq2, hq3, hqNew, hqOld, _⟩ := primitive_prime hx3 hp hp2 hp3 hpx j
    have hqU : q ∉ U := fun h => hqOld (hU q h).2.2.2
    refine ⟨insert q U, by rw [Finset.card_insert_of_notMem hqU, hcard], ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with he | hrU
    · subst r
      exact ⟨hq, hq2, hq3, hqNew⟩
    · obtain ⟨hrp, hr2, hr3, hrd⟩ := hU r hrU
      exact ⟨hrp, hr2, hr3, hrd.trans (seed_dvd_next (hp.odd_of_ne_two hp2) j)⟩

end Erdos1052AnySeedAmplification

/- Prime powers in an odd supplier's exponent force repeated prime support. -/

namespace Erdos1052OddSupplierSupport

open Finset
open Erdos1052AnySeedAmplification (seed_has_distinct_primes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem odd_cofactor_of_seed_exponent {e c p j : ℕ}
    (hCoprime : (p^j).Coprime c) (hOddExponent : e % (2*c) = c) (hDiv : p^j ∣ e) :
    ∃ k, Odd k ∧ e = c*(p^j)*k := by
  obtain ⟨r,hr⟩ : ∃ r, e = c*(2*r+1) := ⟨e/(2*c),by
    have h := Nat.div_add_mod e (2*c)
    rw [hOddExponent] at h
    linarith only [h]⟩
  have hQuotient : p^j ∣ 2*r+1 :=
    hCoprime.dvd_of_dvd_mul_left (hr ▸ hDiv)
  obtain ⟨k,hk⟩ := hQuotient
  have hOdd : Odd (2*r+1) := ⟨r,rfl⟩
  have hkOdd := (Nat.odd_mul.mp (hk ▸ hOdd)).2
  exact ⟨k,hkOdd,by rw [hr,hk]; ring⟩

/-- A repeated supplier retains at least one further repeated prime from
every primitive stage of a fixed seed. The supplier itself is outside
the prime set obtained from its component. -/
theorem component_seed_support {n q c p j : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (hq : q ∈ S) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2)
    (hBase : (q^c)%3=1) (hSeed : p ∣ q^c+1)
    (hExponent : ∃ k, Odd k ∧ n.factorization q = c*(p^j)*k) :
    j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card=j+1 ∧
      ∀ r ∈ U, r%3=2 ∧ r ∣ 1+q^n.factorization q := by
  obtain ⟨k,hk,he⟩ := hExponent
  obtain ⟨hqP,_,hqSq⟩ := (hS q).mp hq
  have hqD := (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans hqSq
  have hqPF := Nat.mem_primeFactors.mpr ⟨hqP,hqD,h.2.ne'⟩
  have hqPos := fact_pos hqPF
  obtain ⟨U,hUCard,hU⟩ := seed_has_distinct_primes hBase hp hp2 hp3 hSeed j
  have hPow : ((q^c)^(p^j))^k = q^n.factorization q := by
    rw [← pow_mul,← pow_mul,he,Nat.mul_assoc]
  have hLift : (q^c)^(p^j)+1 ∣ 1+q^n.factorization q := by
    have hDiv := Odd.nat_add_dvd_pow_add_pow ((q^c)^(p^j)) 1 hk
    simpa only [one_pow,hPow, add_comm 1] using hDiv
  have hFacts (r : ℕ) (hr : r ∈ U) :
      r.Prime ∧ r ≠ 2 ∧ r%3=2 ∧ r ∣ 1+q^n.factorization q := by
    obtain ⟨hrP,hr2,hr3,hrD⟩ := hU r hr
    exact ⟨hrP,hr2,hr3,hrD.trans hLift⟩
  have hSubset : U ⊆ S := by
    intro r hr
    obtain ⟨hrP,hr2,hr3,hrD⟩ := hFacts r hr
    have hRd := dvd_of_dvd_two_mul (cop2 hrP hr2) (dvd_two_mul_of_src h hqPF hrD)
    have hRpf := Nat.mem_primeFactors.mpr ⟨hrP,hRd,h.2.ne'⟩
    have hv := fact_pos hRpf
    have heven := hEven r hRpf hr3
    exact (hS r).mpr ⟨hrP,hr2,(hrP.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  have hqOutside : q ∉ U := by
    intro hqU
    have hqPower := dvd_pow_self q (by omega : n.factorization q ≠ 0)
    have hqPlus := (hFacts q hqU).2.2.2
    rw [add_comm 1] at hqPlus
    exact hqP.not_dvd_one ((Nat.dvd_add_iff_right hqPower).mpr hqPlus)
  have hLower := card_le_card (Finset.insert_subset hq hSubset)
  rw [Finset.card_insert_of_notMem hqOutside,hUCard] at hLower
  exact ⟨hLower,U,hSubset,hqOutside,hUCard,fun r hr => (hFacts r hr).2.2⟩

theorem quadratic_five_supplier_support {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (hNoThree : ¬ 3 ∣ n) (hq : q ∈ S)
    (hQ5 : q%5=2 ∨ q%5=3) (he : n.factorization q%4=2) (j : ℕ)
    (hDiv : 5^j ∣ n.factorization q) :
    j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card=j+1 ∧
      ∀ r ∈ U, r%3=2 ∧ r ∣ 1+q^n.factorization q := by
  obtain ⟨hqP,_,hqSq⟩ := (hS q).mp hq
  have hq3 : q%3 ≠ 0 := by
    intro hZero
    have hEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp (Nat.dvd_of_mod_eq_zero hZero)
    have hqD := (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans hqSq
    exact hNoThree (hEq.symm ▸ hqD)
  have hLow := Nat.mod_lt q (by decide : 0 < (3:ℕ))
  have hq3Cases : q%3=1 ∨ q%3=2 := by omega
  have hBase : q^2%3=1 := by
    rw [Nat.pow_mod]
    rcases hq3Cases with hOne | hTwo
    · rw [hOne]
    · rw [hTwo]
  have hSeed : 5 ∣ q^2+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod q 2 5]
    rcases hQ5 with hTwo | hThree
    · rw [hTwo]
    · rw [hThree]
  have hc : (5^j).Coprime 2 :=
    ((Nat.coprime_primes (by decide : Nat.Prime 5) Nat.prime_two).mpr (by decide)).pow_left _
  exact component_seed_support h hS hEven hq (by decide) (by decide) (by decide)
    hBase hSeed (odd_cofactor_of_seed_exponent hc he hDiv)

theorem linear_five_supplier_support {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (hq : q ∈ S) (hq30 : q%30=19) (he : n.factorization q%2=1) (j : ℕ)
    (hDiv : 5^j ∣ n.factorization q) :
    j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card=j+1 ∧
      ∀ r ∈ U, r%3=2 ∧ r ∣ 1+q^n.factorization q := by
  have hBase : (q^1)%3=1 := by rw [pow_one]; omega
  have hSeed : 5 ∣ q^1+1 := by rw [pow_one]; omega
  have hc : (5^j).Coprime 1 := Nat.coprime_one_right _
  exact component_seed_support h hS hEven hq (by decide) (by decide) (by decide)
    hBase hSeed (odd_cofactor_of_seed_exponent hc he hDiv)


end Erdos1052OddSupplierSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1

open Erdos1052OddSupplierSupport

/-- The even supplier exponent has odd quotient after division by two, with quadratic seed support. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ S, q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      (q % 5 = 2 ∨ q % 5 = 3) ∧ n.factorization q % 4 = 2 ∧
      (∀ j : ℕ, 5^j ∣ n.factorization q →
        j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card = j+1 ∧
          ∀ r ∈ U, r % 3 = 2 ∧ r ∣ 1+q^n.factorization q)) →
    padicValNat 2 n ≤ A

/-- The odd supplier exponent uses the linear seed and has the same repeated-prime lower bound. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ S, q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      q % 30 = 19 ∧ n.factorization q % 2 = 1 ∧ 3 ≤ n.factorization q ∧
      (∀ j : ℕ, 5^j ∣ n.factorization q →
        j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card = j+1 ∧
          ∀ r ∈ U, r % 3 = 2 ∧ r ∣ 1+q^n.factorization q)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  rintro ⟨A1,h1⟩ ⟨A2,h2⟩
  refine ⟨max A1 A2,?_⟩
  intro n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSources ha4 ha20 hNot25 h5 hQ
  obtain ⟨q,hq,hq5,hqD,hCase⟩ := hQ
  rcases hCase with ⟨hRes,he⟩ | ⟨hRes,he,hLarge⟩
  · have hSupport := quadratic_five_supplier_support h hS hEven h3n hq hRes he
    exact (h1 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSources
      ha4 ha20 hNot25 h5 ⟨q,hq,hq5,hqD,hRes,he,hSupport⟩).trans (le_max_left _ _)
  · have hSupport := linear_five_supplier_support h hS hEven hq hRes he
    exact (h2 n h S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSources
      ha4 ha20 hNot25 h5 ⟨q,hq,hq5,hqD,hRes,he,hLarge,hSupport⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
