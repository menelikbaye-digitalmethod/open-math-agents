import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-!
# Prime factors of the odd-part quotient, grouped by multiplicative order

For an admissible exponent a, put m = oddpart(a) and x = 2^(2^v₂(a)). The
quotient is (x^m+1)/(x+1). Every simple prime counted by the parent belongs
to precisely one order 2d with d>1 dividing m. Conversely the primes of each
such order divide the quotient. The goal separates into a bound on the number
of divisor indices and a uniform bound on the simple primes of any one order.

Both estimates are necessary. The divisor bound follows by counting the
integral cyclotomic factors of the quotient with multiplicity. This still
works when different cyclotomic factors share primes in the fixed core.
The seed divisibility and simplicity of primes outside that core come from
the parent reduction by DPS0340, PR #40152.
-/


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1

/-- Number of positive divisors of the odd part of an admissible exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (ordCompl[2] a).divisors.card ≤ K

/-- Number of simple primes of one specified nontrivial order. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ d : ℕ, 1 < d → d ∣ ordCompl[2] a →
        (S.filter (fun p => orderOf (((2^(2^a.factorization 2) : ℕ) : ZMod p)) = 2*d)).card ≤ K

/- Counting complementary cyclotomic factors with multiplicity, without any
primitive-prime-divisor theorem. -/
namespace CyclotomicCount

open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem omega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hz : ∀ i ∈ s, f i ≠ 0) : Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx,sum_insert hx,cardFactors_mul (hz _ (mem_insert_self ..))
      (prod_ne_zero_iff.mpr fun i hi => hz i (mem_insert_of_mem hi)),
      ih (fun i hi => hz i (mem_insert_of_mem hi))]

private theorem omega_mono {u v : ℕ} (hv : v ≠ 0) (h : u ∣ v) : Ω u ≤ Ω v := by
  obtain ⟨w,rfl⟩ := h
  rw [cardFactors_mul (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)]
  omega

/-- Every nontrivial divisor of odd m contributes a nontrivial integral
cyclotomic factor of (x^m + 1)/(x+1). Their prime factors may repeat. -/
theorem divisors_le_quotient_omega {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    m.divisors.card ≤ 1 + Ω ((x^m+1)/(x+1)) := by
  classical
  let D := (2*m).divisors \ m.divisors
  let ev : ℤ[X] →* ℕ := Int.natAbsHom.toMonoidHom.comp (evalRingHom (x:ℤ)).toMonoidHom
  let v (i : ℕ) := ev (cyclotomic i ℤ)
  have mpos : 0 < m := hm.pos
  have both {d : ℕ} (hd : d ∈ m.divisors) : 2*d ∈ D := by
    refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1,by positivity⟩, ?_⟩
    intro h
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr
      ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1))
  have hcard : m.divisors.card ≤ D.card :=
    card_le_card_of_injOn (fun d => 2*d) (fun _ h => both h)
      (fun _ _ _ _ e => by dsimp at e; omega)
  have two : 2 ∈ D := by simpa using both (Nat.one_mem_divisors.mpr mpos.ne')
  have big {t : ℕ} (ht : t ∈ D) : 1 < v t := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ht
    have tpos := Nat.pos_of_mem_divisors h1
    have t1 : t ≠ 1 := fun he => h2 (he ▸ Nat.one_mem_divisors.mpr mpos.ne')
    have hh := sub_one_lt_natAbs_cyclotomic_eval (n:=t) (q:=x) (by omega) hx.ne'
    change 1 < ((cyclotomic t ℤ).eval (x:ℤ)).natAbs
    omega
  have hsub (j : ℕ) : ev ((X:ℤ[X])^j - 1) = x^j-1 := by
    change ((eval (x:ℤ) ((X:ℤ[X])^j - 1))).natAbs = x^j-1
    rw [eval_sub,eval_pow,eval_X,eval_one,← Nat.cast_pow,
      ← Nat.cast_one (R:=ℤ), ← Nat.cast_sub (show 1≤x^j from pow_pos (show 0<x by omega) j)]
    simp
  have fac := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d:=m) (n:=2*m) (dvd_mul_left _ _) (by positivity)
  have natfac := congrArg ev fac
  simp only [map_mul,map_prod,hsub] at natfac
  change (x^m-1) * (∏ t ∈ D, v t) = x^(2*m)-1 at natfac
  have cancel : x^(2*m)-1 = (x^m-1)*(x^m+1) := by
    rw [two_mul,pow_add]
    have hpos : 0 < x^m := pow_pos (by omega) _
    obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hw]
    have e : (w+1)*(w+1)=w*((w+1)+1)+1 := by ring
    simp only [Nat.succ_eq_add_one,e,Nat.add_sub_cancel]
  rw [cancel] at natfac
  have all := Nat.eq_of_mul_eq_mul_left (show 0 < x^m-1 by
    have := one_lt_pow₀ hx mpos.ne'; omega) natfac
  have v2 : v 2 = x+1 := by
    change ((cyclotomic 2 ℤ).eval (x:ℤ)).natAbs = x+1
    rw [cyclotomic_two,eval_add,eval_X,eval_one]
    exact_mod_cast Int.natAbs_natCast (x+1)
  have quotient : (x^m+1)/(x+1) = ∏ i ∈ D.erase 2, v i := by
    have e := (prod_erase_mul D v two).trans all
    rw [v2] at e
    rw [←e,Nat.mul_div_cancel _ (by omega)]
  have bound : (D.erase 2).card ≤ Ω ((x^m+1)/(x+1)) := by
    rw [quotient, omega_prod _ _ (fun i hi => (big (mem_of_mem_erase hi)).ne_zero)]
    simpa using (sum_le_sum (s:=D.erase 2) (f:=fun _ => 1) (g:=fun i => Ω (v i))
      fun i hi => cardFactors_pos_iff_one_lt.mpr (big (mem_of_mem_erase hi)))
  have := card_erase_add_one two
  omega

/-- A divisor can use only the squarefree support primes that actually divide it. -/
theorem omega_le_core_add_support {Q c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (hs : ∀ p ∈ S, Nat.Prime p) (hd : Q ∣ c * ∏ p ∈ S, p) :
    Ω Q ≤ Ω c + (S.filter fun p => p ∣ Q).card := by
  classical
  let T := S.filter fun p => p ∣ Q
  let U := S.filter fun p => ¬ p ∣ Q
  have hsplit : (∏ p ∈ T, p) * (∏ p ∈ U, p) = ∏ p ∈ S, p :=
    prod_filter_mul_prod_filter_not S (fun p => p ∣ Q) id
  have hcp : Q.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp =>
    ((hs p (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  rw [←hsplit, ←Nat.mul_assoc] at hd
  have ht : ∀ p ∈ T, p.Prime := fun p h => hs p (mem_filter.mp h).1
  have hT : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (ht p hp).ne_zero
  have bound := omega_mono (mul_ne_zero hc hT) (hcp.dvd_of_dvd_mul_right hd)
  rw [cardFactors_mul hc hT, omega_prod _ _ (fun p hp => (ht p hp).ne_zero)] at bound
  simpa only [sum_congr rfl (fun p hp => cardFactors_eq_one_iff_prime.mpr (ht p hp)),
    sum_const,smul_eq_mul,mul_one] using bound

/-- Applied to the seed divisibility proved by the registered reduction, this
bound requires no primitive-divisor assumption. -/
theorem odd_divisor_bound {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : c≠0)
    (hp : ∀ p ∈ S, Nat.Prime p) (hseed : 2^a+1 ∣ c * ∏ p ∈ S, p) :
    (ordCompl[2] a).divisors.card ≤ 1 + Ω c +
      (S.filter fun p => p ∣ (2^a+1)/(2^(2^a.factorization 2)+1)).card := by
  have hm := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have hpw : 1 < (2:ℕ)^(2^a.factorization 2) := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have lo := divisors_le_quotient_omega hpw hm
  rw [←pow_mul, Nat.ordProj_mul_ordCompl_eq_self] at lo
  have hf := hm.nat_add_dvd_pow_add_pow (2^(2^a.factorization 2)) 1
  simp only [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at hf
  have hi := omega_le_core_add_support hc hp ((Nat.div_dvd_of_dvd hf).trans hseed)
  omega

end CyclotomicCount

/- Multiplicative order layers for the odd-part quotient of a binary seed.
The factorization and squarefreeness of the simple seed primes are from
DPS0340's reduction #40152. The order classification below is elementary. -/
namespace SeedOrder

/-- Every odd prime divisor of x^m+1 outside x+1, for odd m, has a unique
nontrivial divisor d of m as half the order of x. -/
theorem unique_index {p x m : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : Odd m) (hseed : p ∣ x^m+1) (hF : ¬ p ∣ x+1) :
    ∃! d : ℕ, 1 < d ∧ d ∣ m ∧ orderOf (x : ZMod p) = 2*d := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : (2 : ZMod p) = 0 := by linear_combination -h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)))
  have hx : (x : ZMod p)^m = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  let t := orderOf (x : ZMod p)
  have ht : t ∣ 2*m := orderOf_dvd_of_pow_eq_one (by
    rw [mul_comm 2, pow_mul, hx]; norm_num)
  have htm : ¬ t ∣ m := fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have ht_even : 2 ∣ t := by
    by_contra h
    have hodd' := Nat.not_even_iff_odd.mp (fun even => h (even_iff_two_dvd.mp even))
    exact htm ((Nat.coprime_two_right.mpr hodd').dvd_of_dvd_mul_left ht)
  obtain ⟨d, hd⟩ := ht_even
  have hdm : d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hd ▸ ht)
  have hdpos : 0 < d := by
    by_contra! h
    have zero : d = 0 := by omega
    have : m = 0 := by simpa [zero] using hdm
    exact (by decide : ¬ Odd 0) (this ▸ hm)
  have hd1 : d ≠ 1 := by
    rintro rfl
    have ht2 : orderOf (x : ZMod p) = 2 := by simpa [t] using hd
    have hs := pow_orderOf_eq_one (x : ZMod p)
    rw [ht2, sq_eq_one_iff] at hs
    rcases hs with hs | hs
    · exact hne (by simpa [hs] using hx.symm)
    · apply hF
      exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hs]; simp)
  exact ⟨d, ⟨by omega, hdm, hd⟩, fun e he => by have h : t = 2 * e := he.2.2; omega⟩

/-- A simple prime in the quotient of the registered seed has just one
nontrivial order layer. For a prime in S the hypothesis hs is exactly
the conclusion of DPS0340's seed_factorization_eq_one from #40152. -/
theorem quotient_unique_index {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hq : p ∣ (2^a+1)/(2^(2^a.factorization 2)+1))
    (hs : (2^a+1).factorization p = 1) :
    ∃! d : ℕ, 1 < d ∧ d ∣ ordCompl[2] a ∧
      orderOf (((2^(2^a.factorization 2):ℕ) : ZMod p)) = 2*d := by
  let x := 2^(2^a.factorization 2)
  let m := ordCompl[2] a
  have hm : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have hx : x^m = 2^a := by
    dsimp [x,m]
    rw [← pow_mul,Nat.ordProj_mul_ordCompl_eq_self]
  have hF : x+1 ∣ 2^a+1 := by simpa only [hx,one_pow] using hm.nat_add_dvd_pow_add_pow x 1
  have hQdvd : p ∣ 2^a+1 := hq.trans (Nat.div_dvd_of_dvd hF)
  have ho : Odd p := ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat hQdvd
  have hnot : ¬p ∣ x+1 := by
    intro h
    have hsq := Nat.mul_dvd_mul h hq
    change p*p ∣ (x+1)*((2^a+1)/(x+1)) at hsq
    rw [Nat.mul_div_cancel' hF, ← sq] at hsq
    have hv := (hp.pow_dvd_iff_le_factorization (show 2^a+1 ≠ 0 by positivity)).mp hsq
    omega
  exact unique_index hp ho hm (hx ▸ hQdvd) hnot

end SeedOrder

namespace SeedOrder

/-- A nontrivial divisor of the odd exponent that occurs as half the exact order
of x puts the prime in the quotient, since it divides x^m+1 and misses x+1. -/
theorem quotient_of_order {p x m d : ℕ} (hp : p.Prime) (hm : Odd m) (hd : 1 < d)
    (hdm : d ∣ m) (hord : orderOf (x : ZMod p) = 2*d) :
    p ∣ (x^m+1)/(x+1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx2 : ((x : ZMod p)^d)^2 = 1 := by
    rw [← pow_mul,mul_comm d,← hord,pow_orderOf_eq_one]
  have hxd : (x : ZMod p)^d = -1 := by
    rcases sq_eq_one_iff.mp hx2 with h | h
    · have hdiv := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hord] at hdiv
      have := Nat.le_of_dvd (by omega : 0 < d) hdiv
      omega
    · exact h
  have hn : ¬p ∣ x+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    have hneg : (x : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hz
    have hdiv : orderOf (x : ZMod p) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [hneg]; norm_num)
    rw [hord] at hdiv
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  obtain ⟨k, hk⟩ := hdm
  have hko : Odd k := hm.of_dvd_nat ⟨d, by simpa [mul_comm] using hk⟩
  have hx : (x : ZMod p)^m = -1 := by rw [hk,pow_mul,hxd,hko.neg_one_pow]
  have hseed : p ∣ x^m+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hx]; simp)
  have hfac : x+1 ∣ x^m+1 := by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow x 1
  rw [← Nat.mul_div_cancel' hfac] at hseed
  exact (hp.dvd_mul.mp hseed).resolve_left hn

/-- The converse order test for the exact binary-seed quotient in reduction #40152. -/
theorem index_dvd_quotient {a p d : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hd : 1 < d) (hdm : d ∣ ordCompl[2] a)
    (hord : orderOf (((2^(2^a.factorization 2):ℕ) : ZMod p)) = 2*d) :
    p ∣ (2^a+1)/(2^(2^a.factorization 2)+1) := by
  have hm := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have h := quotient_of_order hp hm hd hdm hord
  simpa only [←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] using h

end SeedOrder

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-- The two estimates control the number of nontrivial divisor indices and the
number of simple primes of any one exact order, respectively. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro hd hl c hc hpw
  obtain ⟨D, hD⟩ := hd c hc hpw
  obtain ⟨L, hL⟩ := hl c hc hpw
  refine ⟨D*L, ?_⟩
  intro a S
  dsimp only
  intro ha hm h3 hcard hinc hpr bal
  let m := ordCompl[2] a
  let x := (2:ℕ)^(2^a.factorization 2)
  let T := S.filter (fun p => p ∣ (2^a+1)/(x+1))
  let I := m.divisors.erase 1
  let fiber := fun d : ℕ => S.filter (fun p => orderOf (x : ZMod p) = 2*d)
  have hI {d : ℕ} (hd : d ∈ I) : 1 < d ∧ d ∣ m := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    have hpos := Nat.pos_of_mem_divisors hmem
    exact ⟨by omega, (Nat.mem_divisors.mp hmem).1⟩
  have sub : T ⊆ I.biUnion fiber := by
    intro p h
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp h
    have hseed := hq.trans (Nat.div_dvd_of_dvd (fermat_dvd_seed (a:=a) (by omega)))
    have hval := seed_factorization_eq_one (by omega : 0<a) hc hpr bal hp hseed
    obtain ⟨d, ⟨hd, hdiv, horder⟩, _⟩ :=
      SeedOrder.quotient_unique_index (by omega : 0<a) (hpr p hp).1 hq hval
    apply Finset.mem_biUnion.mpr
    exact ⟨d, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdiv, by dsimp [m]; omega⟩⟩,
      Finset.mem_filter.mpr ⟨hp, horder⟩⟩
  have upper (d : ℕ) (hd : d ∈ I) : (fiber d).card ≤ L :=
    hL a S ha hm h3 hcard hinc hpr bal d (hI hd).1 (hI hd).2
  have count : I.card ≤ D := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (hD a S ha hm h3 hcard hinc hpr bal)
  calc
    T.card ≤ (I.biUnion fiber).card := Finset.card_le_card sub
    _ ≤ ∑ d ∈ I, (fiber d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ I, L := Finset.sum_le_sum upper
    _ = I.card*L := by simp
    _ ≤ D*L := Nat.mul_le_mul_right L count


open scoped ArithmeticFunction.Omega

/-- A bound for the original quotient also bounds the number of possible divisor indices. -/
theorem divisor_bound_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H2) : H1 := by
  intro c hc hpw
  obtain ⟨K, hK⟩ := h c hc hpw
  refine ⟨1 + Ω c + K, ?_⟩
  intro a S
  dsimp only
  intro ha hm h3 hcard hinc hpr bal
  have seed := seed_dvd_core_mul_S (by omega : 0<a) hc hpr bal
  have lower := CyclotomicCount.odd_divisor_bound (by omega : 0<a) hc.pos.ne'
    (fun p hp => (hpr p hp).1) seed
  have upper := hK a S ha hm h3 hcard hinc hpr bal
  exact lower.trans (Nat.add_le_add_left upper _)


/-- Every prime of an indexed order is counted by the original quotient. -/
theorem order_bound_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H2) :
    H2 := by
  intro c hc hpw
  obtain ⟨K, hK⟩ := h c hc hpw
  refine ⟨K, ?_⟩
  intro a S
  dsimp only
  intro ha hm h3 hcard hinc hpr bal d hd hdm
  apply le_trans _ (hK a S ha hm h3 hcard hinc hpr bal)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, horder⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp, SeedOrder.index_dvd_quotient (by omega : 0<a)
    (hpr p hp).1 hd hdm horder⟩


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1
