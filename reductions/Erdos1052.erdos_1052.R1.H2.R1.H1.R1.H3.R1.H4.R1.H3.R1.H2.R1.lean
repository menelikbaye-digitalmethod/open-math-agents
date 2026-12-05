import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Exact source multiplicity and primitive-prime support for the fourth Fermat prime.
The primitive-prime argument extends the merged proof in #40529 using the odd-base
version developed in #46397. -/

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

namespace Erdos1052FermatFourSource

open Finset
open Erdos1052AnySeedAmplification (seed_has_distinct_primes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem odd_cofactor_of_seed_exponent {e c p j : ℕ}
    (hCoprime : (p^j).Coprime c) (hOddExponent : ∃ k, Odd k ∧ e=c*k)
    (hDiv : p^j ∣ e) : ∃ k, Odd k ∧ e=c*(p^j)*k := by
  obtain ⟨k,hOdd,he⟩ := hOddExponent
  obtain ⟨m,hm⟩ := hCoprime.dvd_of_dvd_mul_left (he ▸ hDiv)
  have hmOdd := (Nat.odd_mul.mp (hm ▸ hOdd)).2
  exact ⟨m,hmOdd,by rw [he,hm]; ring⟩

/-- A source component supplies a distinct repeated prime at each seed stage. -/
theorem source_seed_set {n q c p j : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (hqPF : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2)
    (hBase : (q^c)%3=1) (hSeed : p ∣ q^c+1)
    (hExponent : ∃ k, Odd k ∧ n.factorization q = c*(p^j)*k) :
    ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card=j+1 ∧
      ∀ r ∈ U, r%3=2 ∧ r ∣ 1+q^n.factorization q := by
  obtain ⟨k,hk,he⟩ := hExponent
  have hqP := Nat.prime_of_mem_primeFactors hqPF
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
  exact ⟨U,hSubset,hqOutside,hUCard,fun r hr => (hFacts r hr).2.2⟩

end Erdos1052FermatFourSource

namespace Erdos1052FermatFour

open Finset
open Erdos1052FermatFourSource (source_seed_set odd_cofactor_of_seed_exponent)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem fermat_four_prime : (65537 : ℕ).Prime := by norm_num

private theorem even_base_at_fermat_four {a : ℕ} (ha : a%32=16) :
    ∃ k, Odd k ∧ a=16*k := by
  refine ⟨a/16,Nat.odd_iff.mpr (by omega),by omega⟩

/-- The source `2^a+1` contributes precisely one copy plus the copies in `a`. -/
theorem fermat_four_source_valuation {a : ℕ} (ha : a%32=16) :
    padicValNat 65537 (2^a+1) = padicValNat 65537 a+1 := by
  let : Fact (Nat.Prime 65537) := ⟨fermat_four_prime⟩
  obtain ⟨k,hk,hEq⟩ := even_base_at_fermat_four ha
  have hNot : ¬ (65537 : ℕ) ∣ 2^16 := by decide
  have hSeed : (65537 : ℕ) ∣ 2^16+1 := by decide
  have hv := padicValNat.pow_add_pow (x := 2^16) (y := 1)
    (fermat_four_prime.odd_of_ne_two (by decide)) hSeed hNot hk
  rw [one_pow,← pow_mul,← hEq,show (2:ℕ)^16+1=65537 by decide,padicValNat_self] at hv
  have hSmall : padicValNat 65537 16 = 0 := by
    by_contra hn
    exact (by decide : ¬ (65537 : ℕ) ∣ 16) ((dvd_iff_padicValNat_ne_zero (by decide)).mpr hn)
  have hV : padicValNat 65537 a = padicValNat 65537 k := by
    rw [hEq,padicValNat.mul (by decide) hk.pos.ne',hSmall,zero_add]
  omega

private theorem pow_mod_three_of_one {x : ℕ} (hx : x%3=1) (e : ℕ) : x^e%3=1 := by
  rw [Nat.pow_mod,hx,one_pow]
  decide

/-- Odd powers are invertible on the group of order `2^16`. A supplier
has already reached `-1` after the power-of-two part of its exponent. -/
theorem fermat_four_supplier_order {q e : ℕ} (he0 : e ≠ 0)
    (hSupply : 65537 ∣ 1+q^e) :
    ∃ t < 16, ∃ k, Odd k ∧ e=2^t*k ∧ 65537 ∣ q^(2^t)+1 := by
  let : Fact (Nat.Prime 65537) := ⟨fermat_four_prime⟩
  obtain ⟨t,k,hK,hE⟩ := Nat.exists_eq_two_pow_mul_odd he0
  let x := (q : ZMod 65537)^(2^t)
  have hEval := (ZMod.natCast_eq_zero_iff (1+q^e) 65537).mpr hSupply
  push_cast at hEval
  rw [hE,pow_mul] at hEval
  have hPlus : x^k+1=0 := by simpa only [x,add_comm] using hEval
  have hPower : (-x)^k=1 := by
    rw [hK.neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hPlus)
  have hNonzero : -x ≠ 0 := by
    intro hz
    rw [hz,zero_pow hK.pos.ne'] at hPower
    exact zero_ne_one hPower
  have hCoprime : Nat.Coprime (65537-1) k := by
    change Nat.Coprime (2^16) k
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => Nat.not_even_iff_odd.mpr hK (even_iff_two_dvd.mpr h))
  have hOrder := Nat.eq_one_of_dvd_coprimes hCoprime
    (ZMod.orderOf_dvd_card_sub_one hNonzero) (orderOf_dvd_of_pow_eq_one hPower)
  have hX : x = -1 := neg_eq_iff_eq_neg.mp (orderOf_eq_one_iff.mp hOrder)
  have hT : t < 16 := by
    by_contra! hTLarge
    have hQ : (q : ZMod 65537) ≠ 0 := by
      intro hz
      apply hNonzero
      dsimp [x]
      rw [hz,zero_pow (pow_ne_zero _ (by decide)),neg_zero]
    have hF := ZMod.pow_card_sub_one_eq_one hQ
    have hDiv : (65537-1) ∣ (2:ℕ)^t := by
      change (2:ℕ)^16 ∣ 2^t
      exact pow_dvd_pow _ hTLarge
    obtain ⟨m,hm⟩ := hDiv
    have hOne : x=1 := by
      dsimp [x]
      rw [hm,pow_mul,hF,one_pow]
    exact (by decide : (1 : ZMod 65537) ≠ -1) (hOne ▸ hX)
  refine ⟨t,hT,k,hK,hE,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  change x+1=0
  rw [hX,neg_add_cancel]

private theorem normalized_base_mod_three {q e t k : ℕ}
    (hQ0 : q%3≠0) (hEven : q%3=2 → e%2=0) (hk : Odd k) (he : e=2^t*k) :
    (q^(2^t))%3=1 := by
  by_cases hQ1 : q%3=1
  · exact pow_mod_three_of_one hQ1 _
  have hQ2 : q%3=2 := by omega
  have hT : t ≠ 0 := by
    intro hz
    have hEvenE := hEven hQ2
    have hOddK := Nat.odd_iff.mp hk
    rw [hz,pow_zero,one_mul] at he
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT
  have hSq : q^2%3=1 := by rw [Nat.pow_mod,hQ2]
  rw [pow_succ' 2 u,pow_mul]
  exact pow_mod_three_of_one hSq _

/-- For the Fermat prime already in the even component, every new
prime-power stage contributes one more repeated prime. -/
theorem fermat_four_two_support {n j : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (ha : padicValNat 2 n%32=16) (hj : 65537^j ∣ padicValNat 2 n) :
    j+1 ≤ S.card := by
  have hn2 : 2 ∣ n := (dvd_iff_padicValNat_ne_zero h.2.ne').mpr (by omega)
  have hnF := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hn2,h.2.ne'⟩
  have hFact : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hCoprime : (65537^j).Coprime 16 := (by decide : Nat.Coprime 65537 16).pow_left j
  obtain ⟨k,hk,hE⟩ :=
    odd_cofactor_of_seed_exponent hCoprime (even_base_at_fermat_four ha) hj
  obtain ⟨U,hU,_,hCard,_⟩ := source_seed_set (c := 16) (p := 65537) (j := j)
    h hS hEven hnF fermat_four_prime (by decide) (by decide) (by decide) (by decide)
    ⟨k,hk,hFact.trans hE⟩
  rw [← hCard]
  exact card_le_card hU

/-- A repeated odd supplier provides a normalized seed and further repeated primes. -/
theorem fermat_four_repeated_supply {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0)
    (hNoThree : ¬3 ∣ n) (hq : q ∈ S)
    (hSupply : 65537 ∣ 1+q^n.factorization q) :
    (∃ t < 16, ∃ k, Odd k ∧ n.factorization q=2^t*k ∧ 65537 ∣ q^(2^t)+1) ∧
      ∀ j, 65537^j ∣ n.factorization q → j+2 ≤ S.card := by
  obtain ⟨hqP,_,hqSq⟩ := (hS q).mp hq
  have hqD : q ∣ n := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hqSq
  have hqF := Nat.mem_primeFactors.mpr ⟨hqP,hqD,h.2.ne'⟩
  have he0 : n.factorization q ≠ 0 := Nat.ne_of_gt (fact_pos hqF)
  have hNormalized := fermat_four_supplier_order he0 hSupply
  refine ⟨hNormalized,fun j hj => ?_⟩
  obtain ⟨t,_,k,hk,hE,hSeed⟩ := hNormalized
  have hQ0 : q%3≠0 := fun h0 => hNoThree ((Nat.dvd_of_mod_eq_zero h0).trans hqD)
  have hBase := normalized_base_mod_three hQ0 (hEven q hqF) hk hE
  have hCoprime : (65537^j).Coprime (2^t) :=
    ((by decide : Nat.Coprime 65537 2).pow_left j).pow_right t
  obtain ⟨U,hU,hOutside,hCard,_⟩ := source_seed_set (c := 2^t) (p := 65537) (j := j)
    h hS hEven hqF fermat_four_prime (by decide) (by decide) hBase hSeed
    (odd_cofactor_of_seed_exponent hCoprime ⟨k,hk,hE⟩ hj)
  have hBound := card_le_card (Finset.insert_subset hq hU)
  rw [Finset.card_insert_of_notMem hOutside,hCard] at hBound
  exact hBound

end Erdos1052FermatFour

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

open Erdos1052FermatFour

/-- The even component supplies at least two copies. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    padicValNat 2 n ≤ A

/-- The even component supplies one copy and an unrepeated odd prime supplies another. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    padicValNat 2 n ≤ A

/-- The even component supplies one copy and a repeated odd prime supplies another. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro hFirst hSecond hThird
  obtain ⟨A₁,h₁⟩ := hFirst
  obtain ⟨A₂,h₂⟩ := hSecond
  obtain ⟨A₃,h₃⟩ := hThird
  refine ⟨max A₁ (max A₂ A₃),?_⟩
  intro n h S hS hCard hBad hNo3 ha hSimple hEven hSource hParity hEvery ha16 hFer hCase
  let : Fact (Nat.Prime 65537) := ⟨fermat_four_prime⟩
  have hv := fermat_four_source_valuation ha16
  by_cases hDiv : 65537 ∣ padicValNat 2 n
  · have hSupport (j : ℕ) (hj : 65537^j ∣ padicValNat 2 n) : j+1 ≤ S.card :=
      fermat_four_two_support h hS hEven ha16 hj
    exact (h₁ n h S hS hCard hBad hNo3 ha hSimple hEven hSource hParity hEvery
      ha16 hFer hDiv hv hSupport).trans (le_max_left _ _)
  have hvZero : padicValNat 65537 (padicValNat 2 n) = 0 := by
    by_contra hMore
    exact hDiv ((dvd_iff_padicValNat_ne_zero (by omega)).mpr hMore)
  have hvOne : padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 := by
    rw [hv,hvZero,zero_add]
  rcases hCase with hSquare | hSimpleSupply | ⟨q,hq,hqNe,hqDiv⟩
  · have hAtLeast : 2 ≤ padicValNat 65537 (2 ^ padicValNat 2 n + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp hSquare
    rw [hvOne] at hAtLeast
    omega
  · exact (h₂ n h S hS hCard hBad hNo3 ha hSimple hEven hSource hParity hEvery
      ha16 hFer hvOne hSimpleSupply).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨hNorm,hSupport⟩ := fermat_four_repeated_supply h hS hEven hNo3 hq hqDiv
    exact (h₃ n h S hS hCard hBad hNo3 ha hSimple hEven hSource hParity hEvery
      ha16 hFer hvOne ⟨q,hq,hqNe,hqDiv,hNorm,hSupport⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
