import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
# Isolated and paired largest primes in unitary perfect numbers

For every m >= 2, the full primary components with base above m simultaneously
divide the dyadic and repeated shifts together with simple shifts q+1 having
q >= 2m+1. Their valuations there equal those in n. If P is the largest
prime, the compact product C of only the dyadic and repeated shifts suffices
above (P+1)/2. For P+3 < 4p, a prime p of n missing C is simple and has the
unique simple supplier 2p-1 in C. The two strict endpoints are sharp in
the known unitary perfect numbers 87360 and 146361946186458562560000.

One residual estimate concerns a largest prime isolated in its upper half
with this second-layer constraint. The other concerns comparable odd prime
pairs whose full prime powers divide C jointly, without a maximality premise.

@Narden91 posed the step in #67970. @ubuwaits #5438 proved cancellation for
the largest simple prime and credited @adammcarter. The Euler identity below
is from @Salofe #60352. @weed1231's preceding #89116 uses the dyadic balance.
@mattdorman's #90484 isolates the highest prime's binary or repeated supplier.
The moving cutoff, exact simultaneous valuations, two sharp endpoints and
the isolated versus comparable pair reduction are by @Denyven.
-/

open Finset

namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring


end OddUnitaryComponents

/- A cutoff detects every large prime power in an Euler balance. The
unshifted part of the integer may have arbitrary factorization. -/

open Finset
namespace UnitaryPrimeTail

theorem double_le_shift {p q : ℕ} (prime : p.Prime) (oddP : p ≠ 2)
    (oddQ : Odd q) (div : p ∣ 1+q) : 2*p ≤ 1+q := by
  have two : 2 ∣ 1+q := by simpa only [Nat.add_comm 1] using even_iff_two_dvd.mp oddQ.add_one
  have cop := (Nat.coprime_primes Nat.prime_two prime).mpr oddP.symm
  exact Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd two div)

/-- No odd simple supplier at most twice the cutoff contributes even one
copy of an odd prime above it. -/
theorem omitted_coprime {n m p : ℕ} (base : 2 ≤ m) (high : m<p) (prime : p.Prime) :
    p.Coprime (∏ q ∈ n.primeFactors.filter
      (fun q => ¬(q=2 ∨ n.factorization q≠1 ∨ 2*m+1≤q)), (1+q^n.factorization q)) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨qN,miss⟩ := mem_filter.mp hq
  have qOdd : q≠2 := fun eq => miss (Or.inl eq)
  have simple : n.factorization q=1 := by
    by_contra ne
    exact miss (Or.inr (Or.inl ne))
  have small : q ≤ 2*m := by
    by_contra! low
    exact miss (Or.inr (Or.inr (by omega)))
  apply prime.coprime_iff_not_dvd.mpr
  rw [simple,pow_one]
  intro div
  have lower := double_le_shift prime (by omega) ((Nat.prime_of_mem_primeFactors qN).odd_of_ne_two qOdd) div
  omega

/-- The simultaneous product of full primary factors above m divides only
the binary and repeated shifts and the simple shifts starting at 2m+1. -/
theorem prime_power_tail {n m : ℕ} (nz : n ≠ 0) (base : 2 ≤ m)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    (∏ p ∈ n.primeFactors.filter (fun p => m<p), p^n.factorization p) ∣
      ∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1 ∨ 2*m+1≤q),
        (1+q^n.factorization q) := by
  classical
  let U := n.primeFactors.filter (fun p => m<p)
  let keep := fun q => q=2 ∨ n.factorization q≠1 ∨ 2*m+1≤q
  let f := fun q => 1+q^n.factorization q
  let T := ∏ p∈U,p^n.factorization p
  have inside : T ∣ n := by
    calc T ∣ ∏ p∈n.primeFactors,p^n.factorization p := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
         _ = n := (Nat.prod_primeFactors_pow_factorization nz).symm
  have cop : T.Coprime (∏ q ∈ n.primeFactors.filter (fun q => ¬keep q), f q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨pN,high⟩ := mem_filter.mp hp
    exact (omitted_coprime (n:=n) base high (Nat.prime_of_mem_primeFactors pN)).pow_left _
  apply cop.dvd_of_dvd_mul_right
  change T ∣ (∏ q ∈ n.primeFactors.filter keep, f q) *
    (∏ q ∈ n.primeFactors.filter (fun q => ¬keep q), f q)
  rw [prod_filter_mul_prod_filter_not,show (∏ q ∈ n.primeFactors, f q)=2*n from balance]
  exact dvd_mul_of_dvd_right inside 2

/-- The retained shifts have exactly the same valuation as n at each
prime above m, even when that prime is repeated. -/
theorem valuation_tail {n m p : ℕ} (nz : n ≠ 0) (base : 2 ≤ m) (high : m<p)
    (prime : p.Prime) (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    (∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1 ∨ 2*m+1≤q),
      (1+q^n.factorization q)).factorization p = n.factorization p := by
  classical
  let keep := fun q => q=2 ∨ n.factorization q≠1 ∨ 2*m+1≤q
  let f := fun q => 1+q^n.factorization q
  let s := ∏ q ∈ n.primeFactors.filter keep, f q
  let t := ∏ q ∈ n.primeFactors.filter (fun q => ¬keep q), f q
  have eq : s*t=2*n := (prod_filter_mul_prod_filter_not n.primeFactors keep f).trans balance
  have sn : s≠0 := prod_ne_zero_iff.mpr fun q _ => by dsimp [f]; omega
  have tn : t≠0 := prod_ne_zero_iff.mpr fun q _ => by dsimp [f]; omega
  have same := congrArg (fun z : ℕ => z.factorization p) eq
  rw [Nat.factorization_mul sn tn,Nat.factorization_mul (by decide : 2≠0) nz,
    Finsupp.add_apply,Finsupp.add_apply] at same
  have t0 : t.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (prime.coprime_iff_not_dvd.mp (omitted_coprime (n:=n) base high prime))
  have two0 : Nat.factorization 2 p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun pd => by have small := Nat.le_of_dvd (by decide : 0<2) pd; omega)
  change s.factorization p=n.factorization p
  omega

end UnitaryPrimeTail

/- The largest prime in the integer comes from a dyadic or repeated
component. Every full component in its upper half comes from those
same sources simultaneously. -/

open Finset
namespace UnitaryPrimeTail

theorem upper_half_filter {n P : ℕ} (maximal : ∀q∈n.primeFactors, q≤P) :
    n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1 ∨ 2*((P+1)/2)+1≤q) =
    n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1) := by
  ext q
  simp only [mem_filter]
  constructor
  · rintro ⟨qN,h|h|h⟩
    · exact ⟨qN,Or.inl h⟩
    · exact ⟨qN,Or.inr h⟩
    · have l := maximal q qN
      omega
  · rintro ⟨qN,h|h⟩
    · exact ⟨qN,Or.inl h⟩
    · exact ⟨qN,Or.inr (Or.inl h)⟩

theorem upper_half {n P : ℕ} (nz : n ≠ 0) (large : 3 ≤ P)
    (maximal : ∀q∈n.primeFactors, q≤P)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    (∏ p ∈ n.primeFactors.filter (fun p => (P+1)/2<p), p^n.factorization p) ∣
      ∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q) := by
  classical
  have tail := prime_power_tail (m:=(P+1)/2) nz (by omega) balance
  rwa [upper_half_filter maximal] at tail

theorem upper_half_valuation {n P p : ℕ} (nz : n≠0) (large : 3≤P)
    (maximal : ∀q∈n.primeFactors, q≤P) (high : (P+1)/2<p) (prime : p.Prime)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    (∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1),
      (1+q^n.factorization q)).factorization p=n.factorization p := by
  have val := valuation_tail (m:=(P+1)/2) nz (by omega) high prime balance
  rwa [upper_half_filter maximal] at val

theorem maximum_source_dvd {n P : ℕ} (nz : n ≠ 0) (pN : P∈n.primeFactors) (oddP : P≠2)
    (maximal : ∀q∈n.primeFactors, q≤P)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    P∣(∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q)) := by
  classical
  have prime := Nat.prime_of_mem_primeFactors pN
  have three : 3≤P := by have := prime.two_le; omega
  have epos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors pN)
  have pTail : P∈n.primeFactors.filter (fun p => (P+1)/2<p) := mem_filter.mpr ⟨pN,by omega⟩
  exact ((dvd_pow_self P epos.ne').trans (dvd_prod_of_mem
    (fun p => p^n.factorization p) pTail)).trans (upper_half nz three maximal balance)

theorem maximum_in_sources {n P : ℕ} (nz : n ≠ 0) (pN : P∈n.primeFactors) (oddP : P≠2)
    (maximal : ∀q∈n.primeFactors, q≤P)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    P∣1+2^n.factorization 2 ∨
      ∃ q∈n.primeFactors, q≠2 ∧ 2≤n.factorization q ∧ P∣1+q^n.factorization q := by
  classical
  have prime := Nat.prime_of_mem_primeFactors pN
  have inSource := maximum_source_dvd nz pN oddP maximal balance
  obtain ⟨q,qS,qDiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp inSource
  obtain ⟨qN,which⟩ := mem_filter.mp qS
  by_cases q2 : q=2
  · exact Or.inl (q2 ▸ qDiv)
  · apply Or.inr
    have qpos := (Nat.prime_of_mem_primeFactors qN).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors qN)
    exact ⟨q,qN,q2,by rcases which with h|h <;> omega,qDiv⟩

theorem source_smooth_iff {n B : ℕ} (nz : n ≠ 0)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n) :
    (∀ p∈n.primeFactors, p≠2 → p≤B) ↔
      ∀ p : ℕ, p.Prime → p≠2 → p∣(∏ q ∈ n.primeFactors.filter
        (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q)) → p≤B := by
  classical
  constructor
  · intro bound p prime oddP div
    have whole : p∣2*n := by
      rw [←balance]
      exact div.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    have pn : p∣n := (prime.dvd_mul.mp whole).resolve_left
      (fun d => oddP ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
    exact bound p (Nat.mem_primeFactors.mpr ⟨prime,pn,nz⟩) oddP
  · intro source p pN oddP
    let M := n.primeFactors.max' ⟨p,pN⟩
    have large (q : ℕ) (qN : q∈n.primeFactors) : q≤M := le_max' _ _ qN
    have mn : M∈n.primeFactors := max'_mem _ _
    have prime := Nat.prime_of_mem_primeFactors mn
    have m2 : M≠2 := by have := (Nat.prime_of_mem_primeFactors pN).two_le; have := large p pN; omega
    exact (large p pN).trans (source M prime m2 (maximum_source_dvd nz mn m2 large balance))

end UnitaryPrimeTail

/- The endpoint in the upper-half theorem is attained by a known
unitary perfect number with five distinct prime divisors. -/

open Finset
namespace UnitaryPrimeTail

theorem perfect_of_shift_product {n : ℕ} (pos : 0<n)
    (balance : (∏q∈n.primeFactors,(1+q^n.factorization q))=2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have h := OddUnitaryComponents.upy_sum_all n pos
  rw [OddUnitaryComponents.upy_sum_eq_prod n pos,balance] at h
  exact ⟨by omega,pos⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem half_endpoint :
    Erdos1052.IsUnitaryPerfect 87360 ∧
    4≤(87360 : ℕ).primeFactors.card ∧
    13∈(87360 : ℕ).primeFactors ∧ (∀q∈(87360 : ℕ).primeFactors, q≤13) ∧
    (13+1)/2∈(87360 : ℕ).primeFactors ∧
    ¬(13+1)/2 ∣ (∏ q ∈ (87360 : ℕ).primeFactors.filter
      (fun q => q=2 ∨ (87360 : ℕ).factorization q≠1), (1+q^(87360 : ℕ).factorization q)) := by
  constructor
  · exact perfect_of_shift_product (by decide) (by decide +kernel)
  · decide +kernel

end UnitaryPrimeTail

/- In the next range, an odd prime missing the compact source must be
simple and have the unique simple donor 2p-1 in the source. -/

open Finset
namespace UnitaryPrimeTail

theorem only_small_multiple {p q : ℕ} (prime : p.Prime) (oddP : p≠2) (oddQ : Odd q)
    (hit : p∣1+q) (before : 1+q<4*p) : 1+q=2*p := by
  have two : 2∣1+q := by simpa only [Nat.add_comm 1] using even_iff_two_dvd.mp oddQ.add_one
  have cop := (Nat.coprime_primes Nat.prime_two prime).mpr oddP.symm
  obtain ⟨u,eq⟩ := cop.mul_dvd_of_dvd_of_dvd two hit
  have positive : 0<u := by
    by_contra! no
    have z : u=0 := by omega
    simp [z] at eq
  have small : u<2 := by
    by_contra! large
    have bound := Nat.mul_le_mul_left (2*p) large
    rw [←eq] at bound
    omega
  have one : u=1 := by omega
  simpa only [one,mul_one] using eq

theorem quarter_source {n P p : ℕ} (nz : n≠0) (pN : p∈n.primeFactors) (oddP : p≠2)
    (maximal : ∀q∈n.primeFactors, q≤P) (close : P+3<4*p)
    (balance : (∏ q ∈ n.primeFactors, (1+q^n.factorization q))=2*n)
    (outside : ¬ p∣(∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q))) :
    n.factorization p=1 ∧ ∃ q∈n.primeFactors, n.factorization q=1 ∧ 1+q=2*p ∧
      q∣(∏ r ∈ n.primeFactors.filter (fun r => r=2 ∨ n.factorization r≠1), (1+r^n.factorization r)) ∧
      (∀r∈n.primeFactors, p∣1+r^n.factorization r → r=q) := by
  classical
  let f := fun r => 1+r^n.factorization r
  have prime := Nat.prime_of_mem_primeFactors pN
  have ppos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors pN)
  have donor (r : ℕ) (rN : r∈n.primeFactors) (h : p∣f r) : n.factorization r=1 ∧ 1+r=2*p := by
    have generic : ¬(r=2 ∨ n.factorization r≠1) := fun keep => outside
      (h.trans (dvd_prod_of_mem f (mem_filter.mpr ⟨rN,keep⟩)))
    have oddR : r≠2 := fun h => generic (Or.inl h)
    have simple : n.factorization r=1 := by by_contra ne; exact generic (Or.inr ne)
    have shifted : p∣1+r := by simpa only [f,simple,pow_one] using h
    exact ⟨simple,only_small_multiple prime oddP ((Nat.prime_of_mem_primeFactors rN).odd_of_ne_two oddR)
      shifted (by have := maximal r rN; omega)⟩
  have shift : p∣∏r∈n.primeFactors,f r := by
    change p∣∏r∈n.primeFactors,(1+r^n.factorization r)
    rw [balance]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pN) 2
  obtain ⟨q,qN,qh⟩ := (prime.prime.dvd_finsetProd_iff f).mp shift
  obtain ⟨simple,line⟩ := donor q qN qh
  have cop : p.Coprime (∏r∈n.primeFactors.erase q, f r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨diff,rN⟩ := mem_erase.mp hr
    apply prime.coprime_iff_not_dvd.mpr
    intro rh
    have other := (donor r rN rh).2
    omega
  have reconstruct : f q*(∏ r∈n.primeFactors.erase q,f r)=2*n :=
    (mul_prod_erase n.primeFactors f qN).trans balance
  have allpow : p^n.factorization p∣f q*(∏ r∈n.primeFactors.erase q,f r) := by
    rw [reconstruct]
    exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2
  have pq := (cop.pow_left _).dvd_of_dvd_mul_right allpow
  change p^n.factorization p∣1+q^n.factorization q at pq
  rw [simple,pow_one,line] at pq
  have dp : p^n.factorization p∣p := (((Nat.coprime_primes prime Nat.prime_two).mpr oddP).pow_left _).dvd_of_dvd_mul_left pq
  have le := (prime.pow_dvd_iff_le_factorization prime.ne_zero).mp dp
  have equal : p.factorization p=1 := by simp [prime.factorization]
  have upper : 3≤P := by have := maximal p pN; have := prime.two_le; omega
  have qTail : q∈n.primeFactors.filter (fun r => (P+1)/2<r) := mem_filter.mpr ⟨qN,by omega⟩
  have qpow := (dvd_prod_of_mem (fun r => r^n.factorization r) qTail).trans (upper_half nz upper maximal balance)
  refine ⟨by omega,q,qN,simple,line,by simpa only [simple,pow_one] using qpow,?_⟩
  intro r rN hit
  have other := (donor r rN hit).2
  omega

end UnitaryPrimeTail

/- The catalog credits @Sanexxxx777 for a proof of unitary perfection
of this number. We recheck it by the Euler product and show it attains
the excluded quarter endpoint along the simple edges 79, 157, 313. -/

open Finset
namespace UnitaryPrimeTail

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem quarter_endpoint :
    let n : ℕ := 146361946186458562560000
    let C := ∏ q ∈ n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1),
      (1+q^n.factorization q)
    Erdos1052.IsUnitaryPerfect n ∧
    79∈n.primeFactors ∧ 157∈n.primeFactors ∧ 313∈n.primeFactors ∧
    (∀q∈n.primeFactors, q≤313) ∧ 313+3=4*79 ∧ n.factorization 157=1 ∧ n.factorization 313=1 ∧
    313+1=2*157 ∧ 157+1=2*79 ∧
    C=164102770 ∧ ¬79∣C ∧ ¬157∣C ∧ 313∣C := by
  dsimp only
  constructor
  · exact perfect_of_shift_product (by decide) (by decide +kernel)
  · decide +kernel

end UnitaryPrimeTail

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R3

/-- Removing the exact primary factor at the maximum P leaves a compact
source cofactor all of whose primes are at most (P+1)/2. Each prime
missing C above the strict quarter threshold is simple and has a
unique simple supplier in C. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4≤n.primeFactors.card →
    let C := ∏ q∈n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q)
    ∀ P∈n.primeFactors, P≠2 → (∀r∈n.primeFactors, r≤P) → C.factorization P=n.factorization P →
    (∀ r : ℕ, r.Prime → r∣ordCompl[P] C → r≤(P+1)/2) →
    (∀p∈n.primeFactors, p≠2 → P+3<4*p → ¬p∣C → n.factorization p=1 ∧
      ∃q∈n.primeFactors, n.factorization q=1 ∧ 1+q=2*p ∧ q∣C ∧
        ∀r∈n.primeFactors, p∣1+r^n.factorization r → r=q) → P≤A

/-- A pair of comparable odd primes whose full primary factors divide C
jointly. This estimate has no maximality premise. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4≤n.primeFactors.card →
    let C := ∏ q∈n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q)
    ∀r∈n.primeFactors, ∀P∈n.primeFactors, 2<r → r<P → (P+1)/2<r →
      r^n.factorization r*P^n.factorization P∣C → P≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H1 := by
  classical
  rintro ⟨A,isolated⟩ ⟨B,paired⟩
  refine ⟨max A B,?_⟩
  intro n perfect size p pN p2
  let P := n.primeFactors.max' ⟨p,pN⟩
  let U := n.primeFactors.filter (fun r => (P+1)/2<r)
  let C := ∏ q∈n.primeFactors.filter (fun q => q=2 ∨ n.factorization q≠1), (1+q^n.factorization q)
  have maximal (r : ℕ) (rN : r∈n.primeFactors) : r≤P := le_max' _ _ rN
  have PN : P∈n.primeFactors := max'_mem _ _
  have P3 : 3≤P := by have := (Nat.prime_of_mem_primeFactors pN).two_le; have := maximal p pN; omega
  have PU : P∈U := mem_filter.mpr ⟨PN,by omega⟩
  have balance := OddUnitaryComponents.upy_formula n perfect
  have tail : (∏r∈U,r^n.factorization r)∣C :=
    UnitaryPrimeTail.upper_half perfect.2.ne' P3 maximal balance
  apply (maximal p pN).trans
  by_cases both : ∃r∈n.primeFactors, (P+1)/2<r ∧ r<P
  · obtain ⟨r,rN,above,below⟩ := both
    have rU : r∈U := mem_filter.mpr ⟨rN,above⟩
    have sub : ({r,P} : Finset ℕ)⊆U := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · simpa only [h] using rU
      · simpa only [mem_singleton.mp h] using PU
    have dvd : (∏z∈({r,P} : Finset ℕ),z^n.factorization z)∣C :=
      (prod_dvd_prod_of_subset _ _ _ sub).trans tail
    have diff : r∉({P} : Finset ℕ) := by simpa only [mem_singleton] using below.ne
    rw [prod_insert diff,prod_singleton] at dvd
    exact (paired n perfect size r rN P PN (by omega) below above dvd).trans (le_max_right _ _)
  · have alone (r : ℕ) (rN : r∈n.primeFactors) (high : (P+1)/2<r) : r=P := by
      have top := maximal r rN
      by_contra ne
      exact both ⟨r,rN,high,by omega⟩
    have val : C.factorization P=n.factorization P := UnitaryPrimeTail.upper_half_valuation
      perfect.2.ne' P3 maximal (by omega) (Nat.prime_of_mem_primeFactors PN) balance
    have Cnonzero : C≠0 := prod_ne_zero_iff.mpr fun r _ => by omega
    have Cdiv : C∣2*n := by
      rw [←balance]
      exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    have smooth (r : ℕ) (rp : r.Prime) (rd : r∣ordCompl[P] C) : r≤(P+1)/2 := by
      by_contra! high
      have whole := (rd.trans (Nat.ordCompl_dvd C P)).trans Cdiv
      have rdN := (rp.dvd_mul.mp whole).resolve_left (fun d => by
        have small := Nat.le_of_dvd (by decide : 0<2) d
        omega)
      have rn := Nat.mem_primeFactors.mpr ⟨rp,rdN,perfect.2.ne'⟩
      have same := alone r rn high
      apply Nat.not_dvd_ordCompl (Nat.prime_of_mem_primeFactors PN) Cnonzero
      simpa only [same] using rd
    exact (isolated n perfect size P PN (by omega) maximal val smooth
      (fun r rN r2 close missing => UnitaryPrimeTail.quarter_source perfect.2.ne' rN r2 maximal close balance missing)).trans
        (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R3
