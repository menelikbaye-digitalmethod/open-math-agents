import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2
-- Credit: @betaww

/-!
Let a be the exponent of 2 and write a = 2u. For odd u every t dividing u
gives 1 + 4^t dividing the binary seed 1 + 2^a. The two open arithmetic
tasks bound the primes dividing u and bound the powers of each fixed prime
which can occur. A finite product then bounds u.

The fourth core has an extra mandatory divisor 4845823 when a is at least
64. The first hypothesis isolates that finite search. Two certificates
below exclude thirteen prime divisors of u and the value 25 for the binary
valuation of the exponent of 23. Both certificates apply to every candidate
with single repeated odd prime 23 and a congruent to 2 modulo 4.

The Lucas certificates for the two exceptional rows use the prime
certificates in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.
The ten numerical divisor witnesses were obtained from FactorDB and are
checked by the kernel. The lemma selecting a factor congruent to 2 modulo 3
follows the proof in Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R3.
For index 1009 the witness 12109 was used in the repeated-3 theorem even_3
in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2

open Finset OMA.R_Erdos1052_erdos_1052_R1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_47392381 : Nat.Prime 47392381 := by
  refine lucas_primality 47392381 (6 : ZMod 47392381) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 47392381 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 1, 7 ^ 1, 29 ^ 1, 1297 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_35273039401 : Nat.Prime 35273039401 := by
  refine lucas_primality 35273039401 (7 : ZMod 35273039401) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 35273039401 - 1 = [2 ^ 3, 3 ^ 2, 5 ^ 2, 47 ^ 1, 293 ^ 1, 1423 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_111349165273 : Nat.Prime 111349165273 := by
  refine lucas_primality 111349165273 (5 : ZMod 111349165273) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 111349165273 - 1 = [2 ^ 3, 3 ^ 1, 47 ^ 1, 61 ^ 1, 331 ^ 1, 4889 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 165768537521 - 1 = [2 ^ 4, 5 ^ 1, 47 ^ 1, 2887 ^ 1, 15271 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_773339215189 : Nat.Prime 773339215189 := by
  refine lucas_primality 773339215189 (6 : ZMod 773339215189) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 773339215189 - 1 = [2 ^ 2, 3 ^ 1, 443 ^ 1, 9283 ^ 1, 15671 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  refine lucas_primality 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1 = [2 ^ 2, 3 ^ 3, 5 ^ 1, 11 ^ 1, 29 ^ 1, 31 ^ 1, 41 ^ 1, 43 ^ 1, 71 ^ 1, 113 ^ 1, 127 ^ 1, 281 ^ 1, 283 ^ 1, 86171 ^ 1, 122921 ^ 1, 1681003 ^ 1, 7416361 ^ 1, 47392381 ^ 1, 35273039401 ^ 1, 111349165273 ^ 1, 165768537521 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_47392381 | exact prime_35273039401 | exact prime_111349165273 | exact prime_165768537521 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=23)
    (h : p ∈ n.primeFactors) (h2 : p ≠ 2) (h23 : p ≠ 23) : n.factorization p=1 := by
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
  have pos := pp.factorization_pos_of_dvd hn.2.ne' pd
  by_contra he
  exact h23 ((rep _).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem paid {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (p2 : ¬p ∣ 2) (hr : r ∈ n.primeFactors) (hd : p ∣ 1+r^n.factorization r) :
    p ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨pp, (pp.dvd_mul.mp ?_).resolve_left p2, hn.2.ne'⟩
  rw [←prod_eq_two_mul hn]
  exact hd.trans (dvd_prod_of_mem _ hr)

private theorem no_collision {n q r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (qq : q.Prime) (q2 : ¬q ∣ 2)
    (q23 : q ≠ 23) (rs : r ≠ s) (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (dr : q ∣ 1+r^n.factorization r) (ds : q ∣ 1+s^n.factorization s) : False := by
  have sub : ({r,s} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hr hs
  have h : q^2 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ sub)
    simpa [pow_two, rs] using Nat.mul_dvd_mul dr ds
  have hcop : Nat.Coprime q 2 := qq.coprime_iff_not_dvd.mpr q2
  exact q23 ((rep _).mp ⟨qq, by rintro rfl; exact q2 dvd_rfl,
    (hcop.pow_left 2).dvd_of_dvd_mul_left h⟩)

private theorem prime_factor_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
    ∃ p ∈ x.primeFactors, p % 3 = 2 := by
  by_contra! no
  have hprod : (∏ p ∈ x.primeFactors, p ^ x.factorization p) ≡ 1 [MOD 3] := by
    apply Nat.ModEq.prod_one
    intro p hp
    have hn0 : p % 3 ≠ 0 := by
      intro hm
      have hd := (Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hp)
      have e := Nat.mod_eq_zero_of_dvd hd
      omega
    have m : p ≡ 1 [MOD 3] := by
      change p % 3 = 1
      have hl := Nat.mod_lt p (by decide : 0 < 3)
      have hn2 := no p hp
      omega
    simpa using m.pow (x.factorization p)
  rw [← Nat.prod_primeFactors_pow_factorization (show x ≠ 0 by omega)] at hprod
  exact (by decide : ¬ ((2 : ℕ) = 1)) (hx.symm.trans hprod)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem index_witnesses : ∃ rows : Finset (ℕ × ℕ),
    (∀ row ∈ rows, row.2 ∣ 1+4^row.1 ∧ row.2 % 3 = 2 ∧
      ¬2 ∣ row.2 ∧ ¬5 ∣ row.2 ∧ ¬23 ∣ row.2) ∧
    ({131,283,353,443,593,643,683,769,857,907,953,977,1009} : Finset ℕ) = ({283,443,1009} : Finset ℕ) ∪ rows.image Prod.fst := by
  refine ⟨{(131, 269665073),
   (353, 541028249071570661),
   (593, 23360190343863455255753897),
   (643, 5926025872693688636842717229),
   (683, 4247404264818657138999305956174050798533446150193040233),
   (769, 1508116661),
   (857, 6871169125116761),
   (907, 267301538121080056247956934369),
   (953, 2809306768001),
   (977, 415313933724293297909)}, ?_, ?_⟩ <;> decide +kernel

private theorem seed_lift {a d : ℕ} (ha : a%4 = 2) (hd : d ∣ a/2) :
    1+4^d ∣ 1+2^a := by
  obtain ⟨k,hk⟩ := hd
  have oddprod : Odd (d*k) := Nat.odd_iff.mpr (by omega)
  have oddk : Odd k := (Nat.odd_mul.mp oddprod).2
  have eq : a = 2*(d*k) := by omega
  have peq : 2^a = (4^d)^k := by rw [eq,pow_mul,pow_mul]; rfl
  rw [peq]
  simpa only [one_pow,Nat.add_comm] using oddk.nat_add_dvd_pow_add_pow (4^d) 1

/- Each of the thirteen primes is excluded without assumptions on the other simple divisors. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem index_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=23) (ha : n.factorization 2 % 4 = 2)
    {p : ℕ} (hp : p ∈ ({131,283,353,443,593,643,683,769,857,907,953,977,1009} : Finset ℕ)) : ¬ p ∣ n.factorization 2 / 2 := by
  intro hd
  have seed := seed_lift ha hd
  have m2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have seed5 : 5 ∣ 1+2^n.factorization 2 :=
    (by decide : 5 ∣ 1+4^1).trans (seed_lift ha (one_dvd _))
  have seed_mem {q : ℕ} (pr : q.Prime) (ne2 : q ≠ 2) (hit : q ∣ 1+2^n.factorization 2) :
      q ∈ n.primeFactors :=
    paid hn pr (fun h => ne2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)) m2 hit
  have m5 := seed_mem (by decide : Nat.Prime 5) (by decide) seed5
  have ordinary {q : ℕ} (mq : q ∈ n.primeFactors) (ne2 : q≠2) (ne5 : q≠5) (ne23 : q≠23)
      (mod3 : q%3=2) : False := by
    apply no_collision (q:=3) hn rep (by decide) (by decide) (by decide) ne5.symm m5 mq
    · rw [simple hn rep m5 (by decide) (by decide)]; decide
    · rw [simple hn rep mq ne2 ne23,pow_one]; omega
  obtain ⟨rows, checked_rows, cover⟩ := index_witnesses
  rw [cover] at hp
  rcases mem_union.mp hp with special | listed
  · rcases (show p = 283 ∨ p = 443 ∨ p = 1009 by simpa using special) with rfl | rfl | rfl
    · have pr := prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061
      have mq := seed_mem pr (by decide) ((by decide +kernel : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 ∣ 1+4^283).trans seed)
      have m449 := paid hn (by norm_num : Nat.Prime 449) (by decide) mq
        (by rw [simple hn rep mq (by decide) (by decide)]; decide +kernel)
      exact ordinary m449 (by decide) (by decide) (by decide) (by decide)
    · have mq := seed_mem prime_773339215189 (by decide)
        ((by decide +kernel : 773339215189 ∣ 1+4^443).trans seed)
      apply no_collision (q:=5) hn rep (by decide) (by decide) (by decide) (by decide) m2 mq seed5
      rw [simple hn rep mq (by decide) (by decide)]; decide +kernel
    · have mq := seed_mem (by norm_num : Nat.Prime 12109) (by decide)
        ((by decide +kernel : 12109 ∣ 1+4^1009).trans seed)
      apply no_collision (q:=5) hn rep (by decide) (by decide) (by decide) (by decide) m2 mq seed5
      rw [simple hn rep mq (by decide) (by decide)]; decide
  · obtain ⟨⟨d,B⟩,mem,rfl⟩ := mem_image.mp listed
    obtain ⟨hit,mod3,not2,not5,not23⟩ := checked_rows _ mem
    obtain ⟨q,hq,qmod⟩ := prime_factor_two_mod_three mod3
    obtain ⟨pr,dvdB,_⟩ := Nat.mem_primeFactors.mp hq
    have neq2 : q≠2 := by rintro rfl; exact not2 dvdB
    exact ordinary (seed_mem pr neq2 (dvdB.trans (hit.trans seed))) neq2
      (by rintro rfl; exact not5 dvdB) (by rintro rfl; exact not23 dvdB) qmod

private theorem witness_prime : Nat.Prime 3029763883009 := by
  refine lucas_primality 3029763883009 (7 : ZMod 3029763883009) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 3029763883009 - 1 = [2^26, 3^1, 101^1, 149^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, dvdx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow dvdx)]
    reduce_mod_char
    decide

private theorem exclude_odd_multiplier {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) (ha : n.factorization 2 % 4 = 2)
    (hk : Odd k) (he : n.factorization 23 = 2^25 * k) : False := by
  have m2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have m23 : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 23 (by decide : 2 ≠ 0)).trans ((rep 23).mpr rfl).2.2, hn.2.ne'⟩
  have seed5 : 5 ∣ 1 + 2^n.factorization 2 := by
    have shape : n.factorization 2 = 4 * (n.factorization 2 / 4) + 2 := by omega
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [shape, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow]
    decide
  have qpow : (23 : ZMod 3029763883009)^33554432 = -1 := by reduce_mod_char
  have qd : 3029763883009 ∣ 1 + 23^n.factorization 23 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [he, pow_mul, show (2:ℕ)^25 = 33554432 by decide, qpow, hk.neg_one_pow]
    simp
  have mq := paid hn witness_prime (by decide) m23 qd
  apply no_collision (q := 5) hn rep (by decide) (by decide) (by decide) (by decide) m2 mq seed5
  rw [simple hn rep mq (by decide) (by decide)]
  decide

/-- If the binary exponent is 2 modulo 4, the 2-adic valuation of the exponent of 23 differs from 25. -/
theorem valuation_ne_25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) (ha : n.factorization 2 % 4 = 2) :
    (n.factorization 23).factorization 2 ≠ 25 := by
  intro hv
  have he0 : n.factorization 23 ≠ 0 := by
    intro hz
    rw [hz] at hv
    simp at hv
  let k := ordCompl[2] (n.factorization 23)
  have kn : ¬ 2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two he0
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  have factor : 2 ^ (n.factorization 23).factorization 2 * k = n.factorization 23 :=
    Nat.ordProj_mul_ordCompl_eq_self _ 2
  rw [hv] at factor
  exact exclude_odd_multiplier hn rep ha ko factor.symm

/-- A bound on each prime divisor and its valuation gives a uniform bound on the integer. -/
theorem bounded_of_prime_power_exclusions (D : ℕ) (k : ℕ → ℕ) :
    ∃ B : ℕ, ∀ u : ℕ, u ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ u → p ≤ D ∧ ¬p ^ k p ∣ u) → u ≤ B := by
  let P := (range (D+1)).filter Nat.Prime
  refine ⟨∏ p ∈ P, p ^ (k p - 1), ?_⟩
  intro u hu limits
  have sub : u.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (limits p prime divides).1), prime⟩
  calc
    u = ∏ p ∈ u.primeFactors, p ^ u.factorization p := Nat.prod_primeFactors_pow_factorization hu
    _ ≤ ∏ p ∈ u.primeFactors, p ^ (k p - 1) := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
      have h := (prime.pow_dvd_iff_le_factorization hu).not.mp (limits p prime divides).2
      exact Nat.pow_le_pow_right prime.pos (by omega)
    _ ≤ ∏ p ∈ P, p ^ (k p - 1) := by
      apply prod_le_prod_of_subset_of_one_le' sub
      intro p hp _
      exact Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos

/-- A finite divisibility certificate for the fourth core. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 32 = 0 → padicValNat 2 n % 4 = 2 → 64 ≤ padicValNat 2 n →
    (∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∣ n) → 4845823 ∣ n

/-- Only boundedly large prime indices can contribute a binary seed divisor. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    64 ≤ padicValNat 2 n → (n.factorization 23).factorization 2 ≠ 25 →
    (16921 ∣ n → 135367 ∣ n → 4845823 ∣ n) → 
    ∀ p : ℕ, p.Prime → 1019 ≤ p →
    1 + 4 ^ p ∣ 1 + 2 ^ padicValNat 2 n → p ≤ D

/-- For each fixed prime, some prime-power index can never contribute a binary seed divisor.
A prime factor of the fixed value that contradicts the unitary balance suffices. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p ∉ ({131,283,353,443,593,643,683,769,857,907,953,977,1009} : Finset ℕ) → ∃ j : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    64 ≤ padicValNat 2 n → (n.factorization 23).factorization 2 ≠ 25 →
    (16921 ∣ n → 135367 ∣ n → 4845823 ∣ n) → ¬ 1 + 4 ^ (p ^ j) ∣ 1 + 2 ^ padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro fourth baseBound powers
  obtain ⟨D, hD⟩ := baseBound
  let k (p : ℕ) := if h : p.Prime ∧ p ∉ ({131,283,353,443,593,643,683,769,857,907,953,977,1009} : Finset ℕ) then
    Classical.choose (powers p h.1 h.2) else 0
  obtain ⟨B, hB⟩ := bounded_of_prime_power_exclusions (max D 1018) k
  refine ⟨max 63 (2 * B), ?_⟩
  intro n hn rep he h20 h28 ha pins absent cores
  by_cases big : 64 ≤ padicValNat 2 n
  · have haF : n.factorization 2 % 4 = 2 := by
      simpa only [Nat.factorization_def n Nat.prime_two] using ha
    have repeated := valuation_ne_25 hn rep haF
    have newpin (s : 16921 ∣ n) (t : 135367 ∣ n) : 4845823 ∣ n := by
      apply fourth n hn rep (Nat.mod_eq_zero_of_dvd ((by decide : 32 ∣ 2048).trans he)) ha big
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact s | exact t | exact pins _ (by decide)
    let u := padicValNat 2 n / 2
    have hu : u ≠ 0 := by dsimp [u]; omega
    have bound := hB u hu (by
      intro p pp pd
      have exc : p ∉ ({131,283,353,443,593,643,683,769,857,907,953,977,1009} : Finset ℕ) := by
        intro hit
        apply index_exclusions hn rep haF hit
        simpa only [Nat.factorization_def n Nat.prime_two] using pd
      constructor
      · by_cases large : 1019 ≤ p
        · have h := hD n hn rep he h20 h28 ha pins absent cores big repeated newpin p pp large
          exact (h (seed_lift ha pd)).trans (le_max_left _ _)
        · omega
      · intro hpow
        have ek : k p = Classical.choose (powers p pp exc) := by
          simp only [k, dif_pos (And.intro pp exc)]
        rw [ek] at hpow
        exact Classical.choose_spec (powers p pp exc) n hn rep he h20 h28 ha pins absent cores big repeated newpin
          (seed_lift ha hpow))
    dsimp [u] at bound
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2
