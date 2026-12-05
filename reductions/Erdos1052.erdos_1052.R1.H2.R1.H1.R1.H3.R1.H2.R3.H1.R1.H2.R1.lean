import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1
import Mathlib

/-!
# Counting repeated primes in the binary term of the unitary-perfect equation

Let a be the exponent of two, and let L consist of the positive powers of the
prime factors of a that are two modulo three. Distinct members of L require
distinct repeated primes in 2^a+1. The prime 5 lies outside this set.
When I is the nonempty set of such index primes, at least |L|-|I|+1
distinct witnesses do not divide a and receive an odd valuation from some
other odd prime. The smallest prime of I cannot be a witness.

When these witnesses and 5 fill the repeated support, every repeated odd
prime has even exponent. At every prime congruent to three modulo four,
the residual valuation is a sum over simple primes. For targets congruent
to eleven modulo twenty-four, their simple suppliers lie in an explicit
arithmetic progression. With additional places in the support, we count
every excluded prime, including forced primes of 5^e+1, and show that at
least one supplier of five must itself be supplied by another component.

The primitive order witness and binary exclusion of five are from PR #51743,
using the primitive order argument of PR #41188. The 17 and 11489 divisors
of the five component also occur in the neighboring H4.R3 reduction.
The residual sum and six-times-an-integer-plus-four cofactor have related
special cases in PRs #43234, #54746 and #42597. Here odd-prime LTE also
covers higher odd valuations in the binary term.
Both uniform upper bounds for a remain open.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

/-
Each prime-power layer with base two modulo three has a distinct repeated
binary seed prime in the same residue class. The multiplicative order of −2
recovers the layer. The individual primitive witness is from the parent
reduction #51743, using @PianothShaveck’s #41188.
-/
namespace SeventhLayers

open Finset

theorem layers_inject {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
    let D := S.filter fun r => r%3=2 ∧ r ∣ 2^a+1
    ∃ f : ℕ → ℕ, Set.InjOn f (L : Set ℕ) ∧
      ∀ v ∈ L, f v ∈ D ∧ orderOf (-2 : ZMod (f v)) = v := by
  classical
  intro a L D
  have witness (v : ℕ) (hv : v ∈ L) : ∃ r ∈ D, orderOf (-2 : ZMod r) = v := by
    obtain ⟨dv, p, ps, residue, j, _, rfl⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, rs, rc, root, ord⟩ := SimpleThreeLayers.primitiveWitness hn hS simple ha
      (Nat.prime_of_mem_primeFactors ps) residue (Nat.mem_divisors.mp dv).1
    exact ⟨r, Finset.mem_filter.mpr ⟨rs, rc, root⟩, ord⟩
  let f (v : ℕ) := if hv : v ∈ L then (witness v hv).choose else 0
  have right (v : ℕ) (hv : v ∈ L) : f v ∈ D ∧ orderOf (-2 : ZMod (f v)) = v := by
    have chosen : f v = (witness v hv).choose := dif_pos hv
    rw [chosen]
    exact (witness v hv).choose_spec
  refine ⟨f, ?_, right⟩
  intro u hu v hv same
  have equalOrders := congrArg (fun r => orderOf (-2 : ZMod r)) same
  exact (right u hu).2.symm.trans (equalOrders.trans (right v hv).2)

theorem layer_count {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : Odd (padicValNat 2 n)) :
    ((padicValNat 2 n).divisors.filter fun v =>
      ∃ p ∈ (padicValNat 2 n).primeFactors, p%3=2 ∧
        ∃ j ∈ Finset.range ((padicValNat 2 n).factorization p), v=p^(j+1)).card ≤
      (S.filter fun r => r%3=2 ∧ r ∣ 2^(padicValNat 2 n)+1).card := by
  obtain ⟨f, injective, witness⟩ := layers_inject hn hS simple ha
  exact Finset.card_le_card_of_injOn f (fun v hv => (witness v hv).1) injective

end SeventhLayers

/- The cardinality of the prime-power layers is the total multiplicity of
the index primes in the residue class two modulo three. -/
namespace SeventhLayers

open Finset

theorem layer_multiplicity (a : ℕ) (nz : a ≠ 0) :
    (a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
        ∃ j ∈ range (a.factorization p), v=p^(j+1)).card =
      ∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p := by
  classical
  let P := a.primeFactors.filter (fun p => p%3=2)
  let powers (p : ℕ) := (range (a.factorization p)).image (fun j => p^(j+1))
  have representation : (a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ range (a.factorization p), v=p^(j+1)) = P.biUnion powers := by
    ext v
    constructor
    · intro hv
      obtain ⟨_,p,pm,pr,j,jm,eq⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨pm,pr⟩,mem_image.mpr ⟨j,jm,eq.symm⟩⟩
    · intro hv
      obtain ⟨p,ps,vp⟩ := mem_biUnion.mp hv
      obtain ⟨j,jm,rfl⟩ := mem_image.mp vp
      obtain ⟨pm,pr⟩ := mem_filter.mp ps
      have pp := Nat.prime_of_mem_primeFactors pm
      have dv := (pp.pow_dvd_iff_le_factorization nz).mpr (show j+1 ≤ _ from mem_range.mp jm)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,nz⟩,p,pm,pr,j,jm,rfl⟩
  rw [representation, card_biUnion]
  · apply sum_congr rfl
    intro p ps
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
    have inj : Function.Injective (fun j : ℕ => p^(j+1)) := by
      intro i j eq
      have same := (Nat.pow_right_injective pp.one_lt) eq
      omega
    simp [powers, card_image_of_injective _ inj]
  · intro p hp q hq distinct
    apply disjoint_left.mpr
    intro x xp xq
    obtain ⟨i,_,pi⟩ := mem_image.mp xp
    obtain ⟨j,_,qj⟩ := mem_image.mp xq
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hit : p ∣ q^(j+1) := by rw [qj,←pi,pow_succ]; exact dvd_mul_left _ _
    exact distinct ((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow hit))

end SeventhLayers

/- The binary exponent is one modulo three, so its prime factors that are
two modulo three occur with even total multiplicity. -/

namespace SeventhLayers

open Finset

theorem even_exceptional_multiplicity {a : ℕ} (ha : a % 3 = 1) :
    Even (∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p) := by
  classical
  have nz : a ≠ 0 := by omega
  have az : (a : ZMod 3) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact ha
  have primeprod := congrArg (fun t : ℕ => (t : ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at primeprod
  have signs : (a : ZMod 3) = (-1)^(∑ p ∈ a.primeFactors.filter (fun p => p%3=2),
      a.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum,Finset.prod_filter]
    refine primeprod.trans (Finset.prod_congr rfl ?_)
    intro p hp
    have no : p%3≠0 := by
      intro h
      have := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    by_cases neg : p%3=2
    · rw [if_pos neg]
      have z : (p : ZMod 3) = 2 := by
        change (p : ZMod 3) = ((2:ℕ):ZMod 3)
        exact (ZMod.natCast_eq_natCast_iff ..).mpr neg
      rw [z,show (2:ZMod 3) = -1 by decide]
    · rw [if_neg neg]
      have z : (p : ZMod 3) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        show p%3=1
        omega
      rw [z,one_pow]
  by_contra not_even
  have odd := Nat.not_even_iff_odd.mp not_even
  rw [az,odd.neg_one_pow] at signs
  exact (by decide : (1 : ZMod 3) ≠ -1) signs

theorem even_layer_count {a : ℕ} (ha : a % 3 = 1) :
    Even ((a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ range (a.factorization p), v=p^(j+1)).card) := by
  rw [layer_multiplicity a (by omega)]
  exact even_exceptional_multiplicity ha

end SeventhLayers

/- A primitive seed can be chosen with odd valuation in its cyclotomic block.
Lifting the exponent transfers the parity to the full binary seed. The
primitive-order argument is from #41188 and the canonical parent #51743. -/
namespace SeventhParity

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

private theorem odd_residue_factor {Q : ℕ} (residue : Q%3=2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ Q ∧ r%3=2 ∧ Odd (Q.factorization r) := by
  by_contra! none
  have nz : Q ≠ 0 := by omega
  have per (r : ℕ) (mem : r ∈ Q.primeFactors) : r^Q.factorization r ≡ 1 [MOD 3] := by
    obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp mem
    have nonzero : r%3 ≠ 0 := by
      intro zero
      have bad := (Nat.dvd_iff_mod_eq_zero.mpr zero).trans div
      omega
    by_cases one : r%3=1
    · have base : r ≡ 1 [MOD 3] := one
      simpa using base.pow (Q.factorization r)
    · have two : r%3=2 := by omega
      have odd := none r prime div two
      have even : Even (Q.factorization r) := by
        rw [Nat.odd_iff] at odd
        apply Nat.even_iff.mpr
        omega
      obtain ⟨k,hk⟩ := even
      have base : r ≡ 2 [MOD 3] := two
      have square : r^2 ≡ 1 [MOD 3] := (base.pow 2).trans (by decide)
      rw [show Q.factorization r=2*k by omega,pow_mul]
      simpa using square.pow k
  have allFactors := Nat.ModEq.prod_one per
  rw [← Nat.prod_primeFactors_pow_factorization nz] at allFactors
  change Q%3=1 at allFactors
  omega

theorem primitive_parity {n p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ^ (k+1) ∣ padicValNat 2 n) :
    ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      orderOf (-2 : ZMod r) = p ^ (k+1) ∧
      ∃ u : ℕ, (2 ^ padicValNat 2 n + 1).factorization r =
        (padicValNat 2 n).factorization r + (2*u+1) := by
  have hpodd : Odd p := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_succ] at ha
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp ha).1).2
  let z := 2 ^ (p ^ k)
  obtain ⟨Q, heq, hmod⟩ := exists_quot_mod (z := z) hpodd
  have hcon : Q ≡ p [MOD z+1] := hmod
  have hthree : 3 ∣ z+1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp (hpodd.pow))
  obtain ⟨r, hr, hrQ, hr3, oddQ⟩ := odd_residue_factor (Eq.trans (hcon.of_dvd hthree) hp3)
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
    hr3, hroot, ?_, ?_⟩
  · let : Fact p.Prime := ⟨hp⟩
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
  · let : Fact r.Prime := ⟨hr⟩
    have rp : r ≠ p := by
      intro eq
      subst r
      let : Fact p.Prime := ⟨hp⟩
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hlarge
      push_cast at hz
      rw [ZMod.pow_card_pow] at hz
      have div : p ∣ 3 := (ZMod.natCast_eq_zero_iff (3 : ℕ) p).mp (by norm_num at hz ⊢; exact hz)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp div
      omega
    have noP : ¬r ∣ p^(k+1) := fun h => rp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    obtain ⟨t,ht⟩ := hd
    have tOdd : Odd t := (Nat.odd_mul.mp (ht ▸ ha : Odd (p^(k+1)*t))).2
    have xunit : ¬ r ∣ 2 ^ (p^(k+1)) := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    have lte := padicValNat.pow_add_pow (p:=r) (x:=2^(p^(k+1))) (y:=1)
      (hr.odd_of_ne_two hr2) hlarge xunit tOdd
    simp only [one_pow,←pow_mul,←ht,←Nat.factorization_def _ hr] at lte
    have first : 2^(p^(k+1))+1=(z+1)*Q := by
      simpa [z,pow_succ,pow_mul, Nat.add_comm 1] using heq
    have factorA : (padicValNat 2 n).factorization r=t.factorization r := by
      rw [ht, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) tOdd.pos.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd noP,zero_add]
    have qnz : Q ≠ 0 := by rintro rfl; simp at first
    rw [first,Nat.factorization_mul (by positivity) qnz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hsmall,zero_add] at lte
    obtain ⟨u,hu⟩ := oddQ
    exact ⟨u, by omega⟩

theorem source_ledger {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) :
    n.factorization r = (2^(padicValNat 2 n)+1).factorization r +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r := by
  have npos := hn.2.ne'
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,npos⟩
  have no : ¬r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have ledger := congrArg (fun m : ℕ => m.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Nat.factorization_mul (by decide) npos, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add,
    ←Finset.add_sum_erase n.primeFactors _ two] at ledger
  simpa only [fact2_eq, Nat.add_comm 1] using ledger.symm

/-- A primitive seed whose index and full-number valuations are even must
receive an odd number of copies from at least one other odd prime source. -/
theorem secondary_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (evenFull : n.factorization r % 2 = 0)
    (oddDifference : ∃ u, (2^(padicValNat 2 n)+1).factorization r =
      (padicValNat 2 n).factorization r + (2*u+1))
    (evenIndex : (padicValNat 2 n).factorization r % 2 = 0) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ r ∧ r ∣ 1+q^n.factorization q ∧
      Odd ((1+q^n.factorization q).factorization r) := by
  classical
  obtain ⟨u,eq⟩ := oddDifference
  have ledger := source_ledger hn hr hr2
  obtain ⟨q, qm, parity⟩ : ∃ q ∈ n.primeFactors.erase 2,
      Odd ((1+q^n.factorization q).factorization r) := by
    by_contra! allEven
    have divides : 2 ∣ ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r := by
      apply Finset.dvd_sum
      intro q hq
      have even := allEven q hq
      rw [Nat.odd_iff] at even
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    omega
  obtain ⟨q2, qmem⟩ := mem_erase.mp qm
  have valuation := parity.pos
  have hit := Nat.dvd_of_factorization_pos valuation.ne'
  refine ⟨q,qmem,q2,?_,hit,parity⟩
  rintro rfl
  have base := dvd_pow_self q (show n.factorization q ≠ 0 by have := fact_pos qmem; omega)
  exact hr.not_dvd_one ((Nat.dvd_add_left base).mp hit)

/-- Each layer has a distinct larger repeated binary seed. At every seed with
even multiplicity in the index, an odd prime different from the seed supplies
an odd number of copies in the unitary product. -/
theorem layer_sources {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (evenFull : ∀ r ∈ S, r%3=2 → n.factorization r % 2 = 0)
    (ha : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
    ∃ f : ℕ → ℕ, Set.InjOn f (L : Set ℕ) ∧ ∀ v ∈ L,
      let r := f v
      r ∈ S ∧ r%3=2 ∧ r ∣ 2^a+1 ∧ orderOf (-2 : ZMod r) = v ∧ v < r ∧
      (∃ u, (2^a+1).factorization r = a.factorization r + (2*u+1)) ∧
      (a.factorization r % 2 = 0 → ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ r ∧
        r ∣ 1+q^n.factorization q ∧ Odd ((1+q^n.factorization q).factorization r)) := by
  classical
  intro a L
  let good (v r : ℕ) : Prop := r ∈ S ∧ r%3=2 ∧ r ∣ 2^a+1 ∧
    orderOf (-2 : ZMod r) = v ∧ v < r ∧
    (∃ u, (2^a+1).factorization r = a.factorization r + (2*u+1)) ∧
    (a.factorization r % 2 = 0 → ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ r ∧
      r ∣ 1+q^n.factorization q ∧ Odd ((1+q^n.factorization q).factorization r))
  have witness (v : ℕ) (hv : v ∈ L) : ∃ r, good v r := by
    obtain ⟨dv,p,ps,rc,j,_,rfl⟩ := mem_filter.mp hv
    obtain ⟨r,rs,r3,root,ord,parity⟩ := primitive_parity hn hS simple ha
      (Nat.prime_of_mem_primeFactors ps) rc (Nat.mem_divisors.mp dv).1
    obtain ⟨rp,r2,_⟩ := (hS r).mp rs
    let : Fact r.Prime := ⟨rp⟩
    have two : (2 : ZMod r) ≠ 0 := by
      intro zero
      have div := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using zero)
      exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp div)
    have ordSize := Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt)
      (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr two))
    refine ⟨r,rs,r3,root,ord,by omega,parity,?_⟩
    exact secondary_source hn rp r2 (evenFull r rs r3) parity
  let f (v : ℕ) := if hv : v ∈ L then (witness v hv).choose else 0
  have right (v : ℕ) (hv : v ∈ L) : good v (f v) := by
    have chosen : f v = (witness v hv).choose := dif_pos hv
    rw [chosen]
    exact (witness v hv).choose_spec
  refine ⟨f, ?_, right⟩
  intro u hu v hv eq
  have ordEq := congrArg (fun p => orderOf (-2 : ZMod p)) eq
  exact (right u hu).2.2.2.1.symm.trans (ordEq.trans (right v hv).2.2.2.1)

end SeventhParity

namespace SeventhParity

open Finset

/-- The largest prime-power layer has a primitive seed outside the prime
divisors of the binary index. That seed must have another, odd source. -/
theorem terminal_layer {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (evenFull : ∀ r ∈ S, r%3=2 → n.factorization r % 2 = 0)
    (ha : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ range (a.factorization p), v=p^(j+1)
    ∀ now : L.Nonempty, ∃ r ∈ S, r%3=2 ∧ r ∣ 2^a+1 ∧
      orderOf (-2 : ZMod r) = L.max' now ∧ ¬ r ∣ a ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ r ∧ r ∣ 1+q^n.factorization q ∧
        Odd ((1+q^n.factorization q).factorization r) := by
  classical
  intro a L now
  obtain ⟨f,_,good⟩ := layer_sources hn hS simple evenFull ha
  let v := L.max' now
  let r := f v
  obtain ⟨rs,rc,root,ord,lt,_,secondary⟩ := good v (max'_mem _ _)
  change r ∈ S at rs
  have no : ¬r ∣ a := by
    intro hit
    have pr := ((hS r).mp rs).1
    have fm : r ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,hit,ha.pos.ne'⟩
    have rl : r ∈ L := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hit,ha.pos.ne'⟩,
      r,fm,rc,0,mem_range.mpr (pr.factorization_pos_of_dvd ha.pos.ne' hit),by simp⟩
    exact (Nat.not_lt_of_ge (le_max' L r rl)) lt
  have zero := Nat.factorization_eq_zero_of_not_dvd no
  exact ⟨r,rs,rc,root,ord,no,secondary (by change a.factorization r % 2=0; rw [zero])⟩

end SeventhParity

namespace SeventhParity

open Finset

/-- Prime-power layers beyond the first layer at each index prime force
distinct externally supplied seeds. One additional such seed is unavoidable,
because the smallest index prime cannot be the image of any layer. -/
theorem external_count {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (evenFull : ∀ r ∈ S, r%3=2 → n.factorization r % 2 = 0)
    (ha : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    let I := a.primeFactors.filter (fun p => p%3=2)
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ range (a.factorization p), v=p^(j+1)
    let E := S.filter fun r => r%3=2 ∧ r ∣ 2^a+1 ∧ ¬r ∣ a ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ r ∧ r ∣ 1+q^n.factorization q ∧
        Odd ((1+q^n.factorization q).factorization r)
    I.Nonempty → L.card+1 ≤ I.card+E.card := by
  classical
  intro a I L E somePrime
  let m := I.min' somePrime
  have mm : m ∈ I := min'_mem _ _
  obtain ⟨f,injective,good⟩ := layer_sources hn hS simple evenFull ha
  have sub : L.image f ⊆ (I.erase m) ∪ E := by
    intro r image
    obtain ⟨v,vl,rfl⟩ := mem_image.mp image
    obtain ⟨rs,rc,seed,_,bigger,_,source⟩ := good v vl
    by_cases hit : f v ∣ a
    · obtain ⟨_,p,pa,pc,j,_,eq⟩ := mem_filter.mp vl
      have pp := Nat.prime_of_mem_primeFactors pa
      have base : m ≤ p := I.min'_le _ (mem_filter.mpr ⟨pa,pc⟩)
      have pv : p ≤ v := by rw [eq]; simpa using Nat.pow_le_pow_right pp.pos (show 1 ≤ j+1 by omega)
      have fm : f v ∈ I := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨((hS _).mp rs).1,hit,ha.pos.ne'⟩,rc⟩
      exact mem_union_left _ (mem_erase.mpr ⟨by omega,fm⟩)
    · have zero := Nat.factorization_eq_zero_of_not_dvd hit
      have event := source (by change a.factorization (f v) % 2 = 0; rw [zero])
      exact mem_union_right _ (mem_filter.mpr ⟨rs,rc,seed,hit,event⟩)
  have count := (card_le_card sub).trans (card_union_le (I.erase m) E)
  rw [card_image_of_injOn injective] at count
  change L.card ≤ (I.erase m).card + E.card at count
  have minErase := card_erase_add_one mm
  omega

end SeventhParity

namespace SeventhOutside

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_of_dvd_two_mul cop2 dvd_two_mul_of_src fact_pos)

/-- Each repeated prime outside the possible binary witnesses consumes a
separate place in the repeated support. -/
theorem outside_bound {a l : ℕ} {S : Finset ℕ}
    (h : l ≤ (S.filter fun r => r % 3 = 2 ∧ r ∣ 2^a+1).card) :
    l + (S.filter fun r => ¬ (r % 3 = 2 ∧ r ∣ 2^a+1)).card ≤ S.card := by
  have eq := Finset.card_filter_add_card_filter_not (s := S)
    (fun r => r % 3 = 2 ∧ r ∣ 2^a+1)
  omega

private theorem nonseed {p k a : ℕ} (pbig : 2 < p) (he : Even k) (ho : Odd a)
    (cert : (2 : ZMod p)^k = -1) : ¬p ∣ 2^a+1 := by
  intro hd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  have bad : (2 : ZMod p)^a = -1 := by linear_combination zero
  have eq : (-1 : ZMod p) = 1 := calc
    (-1 : ZMod p) = ((2 : ZMod p)^k)^a := by rw [cert,ho.neg_one_pow]
    _ = ((2 : ZMod p)^a)^k := by rw [←pow_mul, ←pow_mul,Nat.mul_comm k a]
    _ = 1 := by rw [bad,he.neg_one_pow]
  have pd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
    change (2 : ZMod p) = 0
    linear_combination -eq)
  have := Nat.le_of_dvd (by decide : 0 < 2) pd
  omega

private theorem shifted_repeat {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (five : 5 ∈ S) (he : n.factorization 5 % (2*d) = d)
    (rp : r.Prime) (r2 : r ≠ 2) (r3 : r % 3 = 2) (cert : r ∣ 1+5^d) : r ∈ S := by
  have fiven : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((hS 5).mp five).2.2
  have fivem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,fiven,hn.2.ne'⟩
  have rd : r ∣ n := dvd_of_dvd_two_mul (cop2 rp r2)
    (dvd_two_mul_of_src hn fivem (cert.trans (one_add_pow_dvd_of_odd_mul he)))
  have rm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,hn.2.ne'⟩
  have pos := fact_pos rm
  have ne : n.factorization r ≠ 1 := fun h => simple r rm r2 h r3
  exact (hS r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- The primes 17 and 11489 from the shift of 5 already appear in the nearby
H4.R3 reduction. Their nonmembership in the binary seed also yields a
cardinality bound here, as do the primes 641 and 257 at higher exponents. -/
theorem forced_outside {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (five : 5 ∈ S) (ho : Odd (padicValNat 2 n)) :
    let D := S.filter (fun r => ¬ (r % 3 = 2 ∧ r ∣ 2^(padicValNat 2 n)+1))
    (n.factorization 5 % 16 = 8 → ({5,17,11489} : Finset ℕ) ⊆ D) ∧
    (n.factorization 5 % 64 = 32 → ({5,641} : Finset ℕ) ⊆ D) ∧
    (n.factorization 5 % 256 = 128 → ({5,257} : Finset ℕ) ⊆ D) := by
  dsimp only
  let D := S.filter (fun r => ¬ (r % 3 = 2 ∧ r ∣ 2^(padicValNat 2 n)+1))
  have mark (r : ℕ) (mem : r ∈ S) (off : ¬r ∣ 2^(padicValNat 2 n)+1) : r ∈ D :=
    Finset.mem_filter.mpr ⟨mem, fun h => off h.2⟩
  have fiveD := mark 5 five (SimpleThreeLayers.five_not_seed (Nat.odd_iff.mp ho))
  constructor
  · intro he z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact fiveD
    · exact mark 17 (shifted_repeat hn hS simple five (d := 8) he
        (by decide) (by decide) (by decide) (by decide))
        (nonseed (by decide) (by decide : Even 4) ho (by decide))
    · exact mark 11489 (shifted_repeat hn hS simple five (d := 8) he
        (by norm_num) (by decide) (by decide) (by decide))
        (nonseed (by decide) (by decide : Even 2872) ho (by decide +kernel))
  constructor
  · intro he z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fiveD
    · exact mark 641 (shifted_repeat hn hS simple five (d := 32) he
        (by decide +kernel) (by decide) (by decide) (by decide +kernel))
        (nonseed (by decide) (by decide : Even 32) ho (by decide +kernel))
  · intro he z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fiveD
    · exact mark 257 (shifted_repeat hn hS simple five (d := 128) he
        (by decide +kernel) (by decide) (by decide) (by decide +kernel))
        (nonseed (by decide) (by decide : Even 8) ho (by decide))

theorem forced_counts {n l : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (five : 5 ∈ S) (ho : Odd (padicValNat 2 n))
    (layers : l ≤ (S.filter fun r => r % 3 = 2 ∧ r ∣ 2^(padicValNat 2 n)+1).card) :
    (n.factorization 5 % 16 = 8 → l + 3 ≤ S.card) ∧
    (n.factorization 5 % 64 = 32 → l + 2 ≤ S.card) ∧
    (n.factorization 5 % 256 = 128 → l + 2 ≤ S.card) := by
  obtain ⟨first, second, third⟩ := forced_outside hn hS simple five ho
  have total := outside_bound layers
  constructor
  · intro he
    have cards := Finset.card_le_card (first he)
    rw [show ({5,17,11489} : Finset ℕ).card = 3 by decide] at cards
    omega
  constructor
  · intro he
    have cards := Finset.card_le_card (second he)
    rw [show ({5,641} : Finset ℕ).card = 2 by decide] at cards
    omega
  · intro he
    have cards := Finset.card_le_card (third he)
    rw [show ({5,257} : Finset ℕ).card = 2 by decide] at cards
    omega

end SeventhOutside

namespace SimpleSuppliers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

theorem no_even_source {r q e : ℕ} (hr : r.Prime) (hfour : r % 4 = 3)
    (he : e % 2 = 0) : ¬ r ∣ 1 + q ^ e := by
  intro hd
  let : Fact r.Prime := ⟨hr⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have heq : e = (e / 2) * 2 := by omega
  rw [heq, pow_mul] at h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (q : ZMod r) ^ (e / 2))
    (by linear_combination h) hfour

/-- The ordinary prime q is 1 modulo 3. When r is 2 modulo 3, this
    puts the quotient (q+1)/r in the class 4 modulo 6. -/
theorem cofactor {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q % 3 ≠ 2) (hr3 : r % 3 = 2) (hr2 : Odd r)
    (hrbig : 4 < r) (hd : r ∣ q+1) : ∃ t : ℕ, q+1 = r*(6*t+4) := by
  have hqneq : q ≠ 3 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 3+1) hd
    omega
  have hqmod : q%3=1 := by
    have hnot : ¬3 ∣ q := fun h => hqneq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hnot
    omega
  obtain ⟨k, hk⟩ := hd
  have hmod3 : (q+1)%3 = ((r%3)*(k%3))%3 := by rw [hk,Nat.mul_mod]
  have hmod2 : (q+1)%2 = ((r%2)*(k%2))%2 := by rw [hk,Nat.mul_mod]
  rw [hr3] at hmod3
  rw [Nat.odd_iff.mp hr2,one_mul,Nat.mod_mod] at hmod2
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  refine ⟨k/6, ?_⟩
  rw [hk]
  congr 1
  omega

/-- For each target prime that is 3 modulo 4, even-exponent sources
    contribute nothing. The entire residual valuation therefore occurs on
    shifts of ordinary primes when every repeated odd prime has even exponent. -/
theorem valuation {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (he : ∀ q ∈ S, n.factorization q % 2 = 0)
    (hr : r.Prime) (hfour : r % 4 = 3) :
    n.factorization r = (2 ^ padicValNat 2 n + 1).factorization r +
      ∑ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1),
        (q+1).factorization r := by
  classical
  have hn0 := hn.2.ne'
  have hr2 : r ≠ 2 := by omega
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have bal := congrArg (fun m : ℕ => m.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization r =
    (2*n).factorization r at bal
  rw [Nat.factorization_prod_apply (by intros; omega), Nat.factorization_mul (by decide) hn0,
    Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two] at bal
  simp [Ne.symm hr2] at bal
  rw [← Finset.add_sum_erase _ _ h2,fact2_eq,add_comm 1] at bal
  rw [← bal]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hq2,hpf⟩ := Finset.mem_erase.mp hq
  by_cases h1 : n.factorization q = 1
  · simp [h1,add_comm]
  · have hpos := fact_pos hpf
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hmem : q ∈ S := (hs q).mpr ⟨hprime,hq2,
      (hprime.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp [h1, Nat.factorization_eq_zero_of_not_dvd (no_even_source hr hfour (he q hmem))]


end SimpleSuppliers

namespace TightLayers

/-- If there is only the one spare slot occupied by 5, the order map on
    all other repeated primes is a bijection onto the prime-power layers. -/
theorem complete {S L D : Finset ℕ} {f : ℕ → ℕ} (five : 5 ∈ S)
    (sub : D ⊆ S.erase 5) (tight : L.card + 1 = S.card)
    (inj : Set.InjOn f (L : Set ℕ)) (maps : ∀ v ∈ L, f v ∈ D) :
    L.image f = S.erase 5 := by
  have inside : L.image f ⊆ S.erase 5 := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hr
    exact sub (maps v hv)
  apply Finset.eq_of_subset_of_card_le inside
  rw [Finset.card_image_of_injOn inj]
  have := Finset.card_erase_add_one five
  omega


end TightLayers

namespace Saturated

/-- Every prime power layer has a different marked prime. At equality,
    every repeated prime other than 5 is marked and has the assigned order. -/
theorem all_marked {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q%3 ≠ 2)
    (he : ∀ r ∈ S, r%3=2 → n.factorization r%2=0)
    (ho : Odd (padicValNat 2 n)) (five : 5 ∈ S) :
    let a := padicValNat 2 n
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
    L.card+1=S.card →
    (∀ r ∈ S.erase 5, r%3=2 ∧ r ∣ 2^a+1 ∧ orderOf (-2 : ZMod r) ∈ L ∧
      ∃ k : ℕ, (2^a+1).factorization r = a.factorization r + (2*k+1)) ∧
    (∀ r ∈ S, n.factorization r%2=0) := by
  classical
  intro a L tight
  let D := S.filter fun r => r%3=2 ∧ r ∣ 2^a+1
  have fiveOff := SimpleThreeLayers.five_not_seed (Nat.odd_iff.mp ho)
  have sub : D ⊆ S.erase 5 := by
    intro r hr
    obtain ⟨mem,_,seed⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨fun eq => fiveOff (eq ▸ seed),mem⟩
  obtain ⟨f,inj,maps⟩ := SeventhParity.layer_sources hn hs simple he ho
  have into (v : ℕ) (hv : v ∈ L) : f v ∈ D := by
    obtain ⟨mem,res,seed,_⟩ := maps v hv
    exact Finset.mem_filter.mpr ⟨mem,res,seed⟩
  have full := TightLayers.complete (L:=L) five sub tight inj into
  have all (r : ℕ) (hr : r ∈ S.erase 5) : r%3=2 ∧ r ∣ 2^a+1 ∧ orderOf (-2 : ZMod r) ∈ L ∧
      ∃ k : ℕ, (2^a+1).factorization r = a.factorization r + (2*k+1) := by
    rw [←full] at hr
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_,res,seed,eqn,_,difference,_⟩ := maps v hv
    exact ⟨res,seed,eqn.symm ▸ hv,difference⟩
  refine ⟨all,?_⟩
  intro r hr
  by_cases eq : r=5
  · exact he r hr (by rw [eq])
  · exact he r hr (all r (Finset.mem_erase.mpr ⟨eq,hr⟩)).1

/-- The binary valuation is odd if the index valuation is even.
    At a target that is three modulo four, the supplying prime is simple. -/
theorem progression {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (he : ∀ q ∈ S, n.factorization q % 2 = 0)
    (simple : ∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2)
    (mem : r ∈ S) (hr24 : r%24=11)
    (diff : ∃ k : ℕ, (2^(padicValNat 2 n)+1).factorization r =
      (padicValNat 2 n).factorization r + (2*k+1))
    (idx : (padicValNat 2 n).factorization r % 2 = 0) :
    ∃ q ∈ n.primeFactors, n.factorization q=1 ∧ Odd ((q+1).factorization r) ∧
      ∃ t : ℕ, q+1=r*(6*t+4) := by
  obtain ⟨pr,not2,_⟩ := (hs r).mp mem
  obtain ⟨q,hq,hq2,_,hit,odd⟩ := SeventhParity.secondary_source hn pr not2 (he r mem) diff idx
  have pq := Nat.prime_of_mem_primeFactors hq
  have simpleQ : n.factorization q = 1 := by
    by_contra other
    have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hq
    have repeatQ := (hs q).mpr ⟨pq,hq2,(pq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact SimpleSuppliers.no_even_source pr (by omega) (he q repeatQ) hit
  rw [simpleQ,pow_one,add_comm] at hit odd
  exact ⟨q,hq,simpleQ,odd,SimpleSuppliers.cofactor pq hq2 (simple q hq hq2 simpleQ)
    (by omega) (pr.odd_of_ne_two not2) (by omega) hit⟩

end Saturated

/- Strict bounds on the five-adic mass returned by the prime divisors of the
five component, with arbitrary multiplicities in a unitary perfect number. -/

namespace FiveSupply
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- Summing incoming valuations for an odd prime, as in the `SimpleFiveBalance`
proof for the simple-five branch. -/
theorem balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : ¬ r ∣ 2) :
    (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization r) = n.factorization r := by
  rw [← Nat.factorization_prod_apply (fun q (_ : q ∈ n.primeFactors) =>
    show 1+q^n.factorization q ≠ 0 by positivity), prod_eq_two_mul hn,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr, zero_add]

/-- The full 5-adic contribution of a set of components absorbed in `5^e+1`
is strictly less than `e`. Oddness is essential for the loss of a factor of two. -/
theorem contained_sum_lt {e : ℕ} (he : 0 < e) {D : Finset ℕ} {w : ℕ → ℕ}
    (pr : ∀ q ∈ D, q.Prime) (odd : ∀ q ∈ D, q ≠ 2) (pos : ∀ q ∈ D, 0 < w q)
    (contained : ∀ q ∈ D, q^(w q) ∣ 5^e+1) :
    (∑ q ∈ D, (1+q^(w q)).factorization 5) < e := by
  let F := (5^e+1)/2
  obtain ⟨v,hv⟩ := (show Odd (5:ℕ) by decide).pow (n:=e)
  have hF : 2*F = 5^e+1 := by dsimp [F]; omega
  have Fpos : 0 < F := by omega
  have Flt : F < 5^e := by
    have high : 1 < 5^e := Nat.one_lt_pow he.ne' (by decide)
    omega
  have absorbed (q : ℕ) (hq : q∈D) : q^(w q) ∣ F := by
    have h := contained q hq
    rw [←hF] at h
    have cop : q.Coprime 2 := ((pr q hq).coprime_iff_not_dvd).mpr (fun z =>
      odd q hq ((Nat.prime_dvd_prime_iff_eq (pr q hq) Nat.prime_two).mp z))
    exact (cop.pow_left _).dvd_of_dvd_mul_left h
  have sub : D ⊆ F.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨pr q hq,
      (dvd_pow_self q (pos q hq).ne').trans (absorbed q hq),Fpos.ne'⟩
  have bound (q : ℕ) (hq : q∈D) : 5^(1+q^(w q)).factorization 5 ≤ q^(w q) := by
    have weak := Nat.le_of_dvd (show 0 < 1+q^(w q) by positivity)
      (Nat.ordProj_dvd (1+q^(w q)) 5)
    change 5^(1+q^(w q)).factorization 5 ≤ 1+q^(w q) at weak
    obtain ⟨u,hu⟩ := ((pr q hq).odd_of_ne_two (odd q hq)).pow (n:=w q)
    obtain ⟨v,hv⟩ := (show Odd (5:ℕ) by decide).pow (n:=(1+q^(w q)).factorization 5)
    omega
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
  calc 5^(∑ q ∈ D, (1+q^(w q)).factorization 5) =
      ∏ q ∈ D, 5^(1+q^(w q)).factorization 5 := (Finset.prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ q ∈ D, q^(w q) := prod_le_prod' bound
    _ ≤ ∏ q ∈ D, q^F.factorization q := prod_le_prod' (fun q hq =>
      Nat.pow_le_pow_right (pr q hq).pos (((pr q hq).pow_dvd_iff_le_factorization Fpos.ne').mp (absorbed q hq)))
    _ ≤ ∏ q ∈ F.primeFactors, q^F.factorization q :=
      prod_le_prod_of_subset_of_one_le' sub (fun q hq _ => Nat.pow_pos (Nat.prime_of_mem_primeFactors hq).pos)
    _ = F := Nat.prod_factorization_pow_eq_self Fpos.ne'
    _ < 5^e := Flt

/-- Some supplier of five has greater multiplicity in `n` than the component
of five can return. This gives a two-step supply chain even with many repeated primes. -/
theorem external_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : 0 < n.factorization 5) (h2 : ¬5 ∣ 1+2^(n.factorization 2)) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 5 ∣ 1+q^(n.factorization q) ∧
      ¬ q^(n.factorization q) ∣ 5^(n.factorization 5)+1 := by
  classical
  let D := n.primeFactors.filter fun q => 5 ∣ 1+q^(n.factorization q)
  have inP {q : ℕ} (h : q∈D) : q∈n.primeFactors := (mem_filter.mp h).1
  have odd (q : ℕ) (h : q∈D) : q ≠ 2 := fun eq => h2 (eq ▸ (mem_filter.mp h).2)
  by_contra! none
  have bound := contained_sum_lt he (D:=D) (w:=n.factorization)
    (fun q h => Nat.prime_of_mem_primeFactors (inP h)) odd
    (fun q h => (Nat.prime_of_mem_primeFactors (inP h)).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (inP h)))
    (fun q h => none q (inP h) (odd q h) (mem_filter.mp h).2)
  have total : (∑ q ∈ D, (1+q^(n.factorization q)).factorization 5) = n.factorization 5 := by
    rw [← balance hn (by decide : ¬5 ∣ 2)]
    apply sum_subset (filter_subset ..)
    intro q hq ho
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => ho (mem_filter.mpr ⟨hq,hd⟩))
  omega

theorem two_step_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : 0 < n.factorization 5) (h2 : ¬5 ∣ 1+2^(n.factorization 2)) :
    ∃ q ∈ n.primeFactors, 5 ∣ 1+q^(n.factorization q) ∧ q ≠ 2 ∧
      ¬q^(n.factorization q) ∣ 5^(n.factorization 5)+1 ∧
      ∃ r ∈ n.primeFactors, r ≠ 5 ∧ r ≠ q ∧ q ∣ 1+r^(n.factorization r) := by
  obtain ⟨q, hq, q2, h5q, off⟩ := external_component hn he h2
  refine ⟨q,hq,h5q,q2,off,?_⟩
  have pq := Nat.prime_of_mem_primeFactors hq
  have qn := Nat.dvd_of_mem_primeFactors hq
  have qpos := pq.factorization_pos_of_dvd hn.2.ne' qn
  have qself : ¬ q ∣ 1+q^n.factorization q := by
    intro z
    exact pq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q qpos.ne')).mp z)
  by_contra! none
  have no {r : ℕ} (hr : r∈n.primeFactors) (hr5 : r≠5) : ¬q ∣ 1+r^(n.factorization r) := by
    rcases eq_or_ne r q with rfl|hne
    · exact qself
    · exact none r hr hr5 hne
  have qn2 : ¬ q ∣ 2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp d)
  have eq := balance hn qn2
  rw [Finset.sum_eq_single 5 (fun r hr hr5 => Nat.factorization_eq_zero_of_not_dvd (no hr hr5))] at eq
  · apply off
    apply (pq.pow_dvd_iff_le_factorization (by positivity)).mpr
    simpa [Nat.add_comm] using eq.ge
  · intro missing
    exact (missing (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, Nat.dvd_of_factorization_pos he.ne', hn.2.ne'⟩)).elim


end FiveSupply

/-- Bound the binary exponent when 5 and the layer witnesses fill the repeated support. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) →
    let a := padicValNat 2 n
    let e := n.factorization
    let u := 2^a+1
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
    let I := a.primeFactors.filter fun p => p%3=2
    let E := S.filter fun r => r%3=2 ∧ r ∣ u ∧ ¬r ∣ a ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠r ∧ r ∣ 1+q^(e q) ∧ Odd ((1+q^(e q)).factorization r)
    a%6=1 → 19≤a → e 3=1 → 5∈S → 3≤S.card →
    n.primeFactors.card%2=0 →
    (∀ q ∈ n.primeFactors, q≠2 → e q=1 → q%3≠2) →
    (∀ r ∈ S, r%3=2 → e r%2=0) → Even L.card →
    (I.Nonempty → L.card+1 ≤ I.card+E.card) →
    (∀ h : L.Nonempty, ∃ r ∈ S, r%3=2 ∧ r ∣ u ∧ orderOf (-2 : ZMod r)=L.max' h ∧
      ¬r ∣ a ∧ ∃ q ∈ n.primeFactors, q≠2 ∧ q≠r ∧ r ∣ 1+q^(e q) ∧
        Odd ((1+q^(e q)).factorization r)) →
    L.card+1=S.card →
    (∀ r ∈ S.erase 5, r%3=2 ∧ r ∣ u ∧ orderOf (-2 : ZMod r) ∈ L ∧
      ∃ k : ℕ, u.factorization r = a.factorization r + (2*k+1)) →
    (∀ r ∈ S, e r%2=0) →
    e 5%16≠8 → e 5%64≠32 → e 5%256≠128 →
    (∀ r : ℕ, r.Prime → r%4=3 →
      e r = u.factorization r +
        ∑ q ∈ (n.primeFactors.erase 2).filter (fun q => e q=1), (q+1).factorization r) →
    (∀ r ∈ S, r%24=11 → a.factorization r%2=0 →
      ∃ q ∈ n.primeFactors, e q=1 ∧ Odd ((q+1).factorization r) ∧
        ∃ t : ℕ, q+1=r*(6*t+4)) →
    a≤A

/-- Bound the binary exponent with spare repeated primes and the external supplier of five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) →
    let a := padicValNat 2 n
    let e := n.factorization
    let u := 2^a+1
    let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
      ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
    let I := a.primeFactors.filter fun p => p%3=2
    let E := S.filter fun r => r%3=2 ∧ r ∣ u ∧ ¬r ∣ a ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠r ∧ r ∣ 1+q^(e q) ∧ Odd ((1+q^(e q)).factorization r)
    a%6=1 → 19≤a → e 3=1 → 5∈S → 3≤S.card →
    n.primeFactors.card%2=0 →
    (∀ q ∈ n.primeFactors, q≠2 → e q=1 → q%3≠2) →
    (∀ r ∈ S, r%3=2 → e r%2=0) → Even L.card →
    (I.Nonempty → L.card+1 ≤ I.card+E.card) →
    (∀ h : L.Nonempty, ∃ r ∈ S, r%3=2 ∧ r ∣ u ∧ orderOf (-2 : ZMod r)=L.max' h ∧
      ¬r ∣ a ∧ ∃ q ∈ n.primeFactors, q≠2 ∧ q≠r ∧ r ∣ 1+q^(e q) ∧
        Odd ((1+q^(e q)).factorization r)) →
    L.card+2≤S.card →
    L.card + (S.filter fun r => ¬(r%3=2 ∧ r ∣ u)).card ≤ S.card →
    (e 5%16=8 → L.card+3≤S.card) →
    (e 5%16=8 → ({5,17,11489} : Finset ℕ) ⊆ S.filter fun r => ¬(r%3=2 ∧ r ∣ u)) →
    (e 5%64=32 → ({5,641} : Finset ℕ) ⊆ S.filter fun r => ¬(r%3=2 ∧ r ∣ u)) →
    (e 5%256=128 → ({5,257} : Finset ℕ) ⊆ S.filter fun r => ¬(r%3=2 ∧ r ∣ u)) →
    (∃ q ∈ n.primeFactors, 5 ∣ 1+q^(e q) ∧ q≠2 ∧ ¬q^(e q) ∣ 5^(e 5)+1 ∧
      ∃ r ∈ n.primeFactors, r≠5 ∧ r≠q ∧ q ∣ 1+r^(e r)) →
    a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1.H2 := by
  classical
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hs _ _ h3 h6 low parity _ five _ _ _ _ _ _ simple even _ _ size count
  let a := padicValNat 2 n
  let L := a.divisors.filter fun v => ∃ p ∈ a.primeFactors, p%3=2 ∧
    ∃ j ∈ Finset.range (a.factorization p), v=p^(j+1)
  have odd : Odd a := Nat.odd_iff.mpr (by change padicValNat 2 n % 2 = 1; omega)
  have parityL : Even L.card := SeventhLayers.even_layer_count (a:=a)
    (by change padicValNat 2 n % 3 = 1; omega)
  have terminal := SeventhParity.terminal_layer hn hs simple even odd
  have external := SeventhParity.external_count hn hs simple even odd
  change L.card+1≤S.card at count
  have bound := SeventhLayers.layer_count hn hs simple odd
  have ⟨cut, cut32, cut128⟩ := SeventhOutside.forced_counts hn hs simple five odd bound
  change (n.factorization 5%16=8 → L.card+3≤S.card) at cut
  change (n.factorization 5%64=32 → L.card+2≤S.card) at cut32
  change (n.factorization 5%256=128 → L.card+2≤S.card) at cut128
  by_cases tight : L.card+1=S.card
  · obtain ⟨orders,allEven⟩ := Saturated.all_marked hn hs simple even odd five tight
    apply le_trans _ (le_max_left A B)
    apply first n hn S hs h6 low h3 five size parity simple even parityL external terminal tight orders allEven
      (by omega) (by omega) (by omega) (fun _ pr h4 => SimpleSuppliers.valuation hn hs allEven pr h4)
    intro r mem h24 idx
    have mark := orders r (Finset.mem_erase.mpr ⟨by omega,mem⟩)
    exact Saturated.progression hn hs allEven simple mem h24 mark.2.2.2 idx
  · have ⟨off8,off32,off128⟩ := SeventhOutside.forced_outside hn hs simple five odd
    have exp5 := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 5).mp five).2.2
    have nseed : ¬5 ∣ 1+2^(n.factorization 2) := by
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq,add_comm]
      exact SimpleThreeLayers.five_not_seed (Nat.odd_iff.mp odd)
    apply le_trans _ (le_max_right A B)
    exact second n hn S hs h6 low h3 five size parity simple even parityL external terminal (show L.card+2≤S.card by omega)
      (SeventhOutside.outside_bound bound) cut off8 off32 off128
      (FiveSupply.two_step_source hn (by omega) nseed)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1
