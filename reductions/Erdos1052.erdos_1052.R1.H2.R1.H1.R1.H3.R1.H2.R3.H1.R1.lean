import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
When 3 divides n exactly once and 5 is repeated, two repeated odd primes impose
restrictions on the binary exponent a = v₂(n). Its prime divisors are all 1 mod 3.
A seed prime q that is 2 mod 3 must satisfy the base-2 Wieferich congruence.
The explicit list excludes 125 divisors of a. It excludes 49, so pure powers of 7
are impossible here, and at most one of 7, 13, 19, 31, 37, 43 can divide a.
If every prime divisor of a is below 61, then a is 19, 31, 37, 43 or 361.
The other branch has at least three repeated primes and retains the prime-power count.

Credit: @billylubanski. The primitive order witness is from @PianothShaveck,
PR #41188. The five-adic exclusion uses @npnelson's note #238515. The parent
modulo-nine calculation and the propagation of divisibility are from PR #44760.
-/

namespace SimpleThreeLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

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


-- The five-adic budget of @npnelson (note #238515) also observes this exclusion.
theorem five_not_seed {a : ℕ} (ha : a % 2 = 1) : ¬5 ∣ 2^a + 1 := by
  have h4 : 2^4 ≡ 1 [MOD 5] := by decide
  have hc : 2^a ≡ 2^(a%4) [MOD 5] := calc
    2^a = 2^(a%4)*(2^4)^(a/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(a%4)*1^(a/4) [MOD 5] := Nat.ModEq.mul_left _ (h4.pow _)
    _ = _ := by simp
  rw [Nat.dvd_iff_mod_eq_zero, show (2^a+1)%5=(2^(a%4)+1)%5 from hc.add_right 1]
  rcases (show a%4=1 ∨ a%4=3 by omega) with h|h <;> rw [h] <;> decide

theorem count_layers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : padicValNat 2 n % 2 = 1) (hf : 5 ∈ S) :
    ((padicValNat 2 n).divisors.filter fun v => ∃ p ∈ (padicValNat 2 n).primeFactors, p%3=2 ∧ ∃ j ∈ Finset.range ((padicValNat 2 n).factorization p), v=p^(j+1)).card + 1 ≤ S.card := by
  classical
  let layers := ((padicValNat 2 n).divisors.filter fun v => ∃ p ∈ (padicValNat 2 n).primeFactors, p%3=2 ∧ ∃ j ∈ Finset.range ((padicValNat 2 n).factorization p), v=p^(j+1))
  change layers.card + 1 ≤ S.card
  let roots := (S.erase 5).image fun r => orderOf (-2 : ZMod r)
  have hsub : layers ⊆ roots := by
    intro v hv
    obtain ⟨hv, p, hp, hp3, k, _, rfl⟩ := Finset.mem_filter.mp hv
    have hd := (Nat.mem_divisors.mp hv).1
    obtain ⟨r, hr, _, hroot, hor⟩ := primitiveWitness hn hS simple (Nat.odd_iff.mpr ha)
      (Nat.prime_of_mem_primeFactors hp) hp3 hd
    have hne : r ≠ 5 := fun h => five_not_seed ha (h ▸ hroot)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hne,hr⟩, hor⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le :
      roots.card ≤ (S.erase 5).card)
  have he := Finset.card_erase_add_one hf
  omega

theorem prime_classes_of_two {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : padicValNat 2 n % 6 = 1) (hf : 5 ∈ S) (hc : S.card = 2) :
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1 := by
  classical
  let a := padicValNat 2 n
  have h6 : a%6 = 1 := ha
  have hodd : a%2 = 1 := by omega
  have hpos : a ≠ 0 := by omega
  let layers := ((a).divisors.filter fun v => ∃ p ∈ (a).primeFactors, p%3=2 ∧ ∃ j ∈ Finset.range ((a).factorization p), v=p^(j+1))
  have hcount := count_layers hn hS simple hodd hf
  have hone : layers.card ≤ 1 := by change layers.card + 1 ≤ S.card at hcount; omega
  have layer {p k : ℕ} (hp : p.Prime) (hp3 : p%3=2) (hd : p^(k+1) ∣ a) :
      p^(k+1) ∈ layers := by
    have hpdiv := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hpos⟩, p,
      Nat.mem_primeFactors.mpr ⟨hp,hpdiv,hpos⟩, hp3, k,
      Finset.mem_range.mpr ((hp.pow_dvd_iff_le_factorization hpos).mp hd), rfl⟩
  intro p hp hpa
  change p ∣ a at hpa
  obtain ⟨t, ht⟩ := hpa
  have hmod : 1 = (p%3 * (t%3))%3 := calc
    1 = a%3 := by omega
    _ = _ := by rw [ht,Nat.mul_mod]
  by_contra hn1
  have hp3 : p%3=2 := by
    by_contra h
    have he : p%3=0 := by omega
    simp [he] at hmod
  have ht3 : t%3=2 := by rw [hp3] at hmod; omega
  obtain ⟨q,hq,hqt,hq3⟩ := exists_prime_mod3 t ht3
  have pd : p ∣ a := ⟨t,ht⟩
  have hpl : p ∈ layers := by simpa using layer (k:=0) hp hp3 (by simpa using pd)
  by_cases he : p=q
  · subst q
    have hsq : p^2 ∣ a := by rw [ht,pow_two]; exact Nat.mul_dvd_mul_left p hqt
    have eq := Finset.card_le_one.mp hone p hpl (p^2) (layer (k:=1) hp hp3 hsq)
    nlinarith [hp.two_le]
  · have hdq : q ∣ a := ht ▸ hqt.trans (dvd_mul_left t p)
    have hql : q ∈ layers := by simpa using layer (k:=0) hq hq3 (by simpa using hdq)
    exact he (Finset.card_le_one.mp hone p hpl q hql)

end SimpleThreeLayers

namespace SimpleThreeLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

theorem seed_dvd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) : 2^d+1 ∣ 2^a+1 := by
  obtain ⟨m, rfl⟩ := hd
  simpa only [one_pow, ←pow_mul] using
    Odd.nat_add_dvd_pow_add_pow (2^d) 1 (Nat.odd_mul.mp ha).2

variable {n : ℕ} {S : Finset ℕ}
variable (h : Erdos1052.IsUnitaryPerfect n ∧
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q%3 ≠ 2) ∧
    padicValNat 2 n % 6 = 1 ∧ 5 ∈ S ∧ S.card = 2)
include h

theorem seed_prime {d q : ℕ} (hd : d ∣ padicValNat 2 n)
    (hq : q.Prime) (hr : q ∣ 2^d+1) : q ∣ n := by
  have ho := h.2.2.2.1
  have full := hr.trans (seed_dvd (Nat.odd_iff.mpr (by omega)) hd)
  have hn2 : 0 < padicValNat 2 n := by omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 hn2.ne'
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right ht).mp full)
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h.1,h.1.2.ne'⟩
  exact dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h.1 htwo (by rwa [fact2_eq,add_comm]))

theorem bad_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q%3=2) (hd : q ∣ n) : q ∈ S := by
  have hf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,h.1.2.ne'⟩
  have hp := fact_pos hf
  have hmult : 2 ≤ n.factorization q := by
    by_contra hlt
    exact h.2.2.1 q hf hq2 (by omega) hq3
  exact (h.2.1 q).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization h.1.2.ne').mpr hmult⟩

theorem unique_other {r q : ℕ} (hr : r ∈ S) (hr5 : r ≠ 5)
    (hq : q ∈ S) (hq5 : q ≠ 5) : r = q := by
  have he := Finset.card_erase_add_one h.2.2.2.2.1
  have hc := h.2.2.2.2.2
  exact Finset.card_le_one.mp (show (S.erase 5).card ≤ 1 by omega) r
    (Finset.mem_erase.mpr ⟨hr5,hr⟩) q (Finset.mem_erase.mpr ⟨hq5,hq⟩)

/-- A seed divisor 2 modulo 3 cannot occur exactly once, even on a subexponent. -/
theorem square_seed {d q : ℕ} (hd : d ∣ padicValNat 2 n)
    (hd6 : d%6=1) (hq : q.Prime) (hq3 : q%3=2) (hqseed : q ∣ 2^d+1) :
    q^2 ∣ 2^d+1 := by
  let u := (2^d+1)/3
  have h9 := Erdos1052H2R3.two_pow_mod9_one hd6
  have hform : 2^d+1 = 3*u := by dsimp [u]; omega
  have hu : u%3=1 := by dsimp [u]; omega
  have hqneq : q ≠ 3 := by omega
  have hqu : q ∣ u := by
    rw [hform] at hqseed
    exact ((hq.dvd_mul).mp hqseed).resolve_left (fun dv => hqneq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp dv))
  obtain ⟨t, ht⟩ := hqu
  have hmod : (q%3 * (t%3))%3 = 1 := by rw [←Nat.mul_mod,←ht,hu]
  rw [hq3] at hmod
  obtain ⟨r,hr,hrt,hr3⟩ := exists_prime_mod3 t (by omega)
  have hrs : r ∣ 2^d+1 := by rw [hform,ht]; exact hrt.trans ((dvd_mul_left t q).trans (dvd_mul_left _ 3))
  have mem {v : ℕ} (hv : v.Prime) (hv3 : v%3=2) (hvs : v ∣ 2^d+1) : v ∈ S ∧ v ≠ 5 := by
    have hodd : Odd (2^d+1) := by
      have he : Even (2^d) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
      simpa [Nat.odd_add_one] using he
    have hne2 : v ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hvs)
    exact ⟨bad_mem h hv hne2 hv3 (seed_prime h hd hv hvs),
      fun eq => five_not_seed (by omega : d%2=1) (eq ▸ hvs)⟩
  obtain ⟨Q,Q5⟩ := mem hq hq3 hqseed
  obtain ⟨R,R5⟩ := mem hr hr3 hrs
  have eq := unique_other h R R5 Q Q5
  subst r
  rw [hform,ht,pow_two]
  exact (Nat.mul_dvd_mul_left q hrt).trans (dvd_mul_left _ 3)

/-- The order modulo q² divides both 2a and q(q−1). Its q part is trivial. -/
theorem wieferich {q : ℕ} (hq : q.Prime) (hq3 : q%3=2)
    (hseed : q ∣ 2^(padicValNat 2 n)+1) : 2^(q-1) ≡ 1 [MOD q^2] := by
  let a := padicValNat 2 n
  have ha6 : a%6=1 := h.2.2.2.1
  have hsq := square_seed h (dvd_refl a) ha6 hq hq3 hseed
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp hseed)
  have hqa : ¬q ∣ a := by
    intro hd
    have := prime_classes_of_two h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 q hq hd
    omega
  let b := (2 : ZMod (q^2))
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  push_cast at he
  have hb : b^a = -1 := by dsimp [b]; exact eq_neg_of_add_eq_zero_left he
  have ho : orderOf b ∣ 2*a := orderOf_dvd_of_pow_eq_one (by rw [mul_comm,pow_mul,hb]; norm_num)
  have hcp : Nat.Coprime q (2*a) := hq.coprime_iff_not_dvd.mpr fun dv =>
    ((hq.dvd_mul.mp dv).elim (fun H => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp H)) hqa)
  have hc : Nat.Coprime (orderOf b) q := (hcp.coprime_dvd_right ho).symm
  have hp := Nat.ModEq.pow_totient ((cop2 hq hq2).symm.pow_right 2)
  have htot : b^(Nat.totient (q^2)) = 1 := by
    simpa [b] using (ZMod.natCast_eq_natCast_iff ..).mpr hp
  rw [Nat.totient_prime_pow_succ hq 1,pow_one] at htot
  have hd := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one htot)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [b] using (orderOf_dvd_iff_pow_eq_one.mp hd)

end SimpleThreeLayers

namespace SimpleThreeLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

variable {n : ℕ} {S : Finset ℕ}
variable (h : Erdos1052.IsUnitaryPerfect n ∧
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q%3 ≠ 2) ∧
    padicValNat 2 n % 6 = 1 ∧ 5 ∈ S ∧ S.card = 2)
include h

theorem hit_stop {p : ℕ} (hp : p.Prime) (hbig : 5 < p) (hres : p%3=2)
    (hd : p ∣ n) : ∃ z ∈ [p], z ∈ S ∧ z ≠ 5 :=
  ⟨p,by simp,bad_mem h hp (by omega) hres hd,by omega⟩

theorem hit_next {p q : ℕ} {l : List ℕ}
    (hp : p.Prime) (pbig : 5<p) (hq : q.Prime) (qbig : 5<q) (link : q ∣ p+1)
    (tail : q ∣ n → ∃ z ∈ l, z ∈ S ∧ z≠5) (hd : p ∣ n) :
    ∃ z ∈ p::l, z ∈ S ∧ z≠5 := by
  by_cases hm : p ∈ S
  · exact ⟨p,by simp,hm,by omega⟩
  · have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,h.1.2.ne'⟩
    have hpos := fact_pos hpf
    have hs : n.factorization p=1 := by
      by_contra he
      exact hm ((h.2.1 p).mpr ⟨hp,by omega,(hp.pow_dvd_iff_le_factorization h.1.2.ne').mpr (by omega)⟩)
    have hqn := Erdos1052H2R3.factor_dvd_n (d:=1) h.1 hp hd hq (by omega)
      (by simp [hs]) (by simpa [add_comm] using link)
    obtain ⟨z,hz,hmz⟩ := tail hqn
    exact ⟨z,List.mem_cons_of_mem _ hz,hmz⟩

theorem disjoint_obstruction {d p q : ℕ} {l m : List ℕ}
    (pp : p.Prime) (qp : q.Prime)
    (left : p ∣ n → ∃ z ∈ l, z ∈ S ∧ z≠5) (right : q ∣ n → ∃ z ∈ m, z ∈ S ∧ z≠5)
    (hp : p ∣ 2^d+1) (hq : q ∣ 2^d+1) (diff : ∀ z ∈ l, z ∉ m) :
    ¬d ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨r,hr,hrS,hr5⟩ := left (seed_prime h hd pp hp)
  obtain ⟨s,hs,hsS,hs5⟩ := right (seed_prime h hd qp hq)
  exact diff r hr ((unique_other h hrS hr5 hsS hs5).symm ▸ hs)

theorem single_obstruction {d q : ℕ} (hd6 : d%6=1)
    (hq : q.Prime) (hq3 : q%3=2) (hr : q ∣ 2^d+1) (hs : ¬q^2 ∣ 2^d+1) :
    ¬d ∣ padicValNat 2 n :=
  fun hd => hs (square_seed h hd hd6 hq hq3 hr)

theorem block_obstruction {d u v : ℕ} (ud : u ∣ 2^d+1) (vd : v ∣ 2^d+1)
    (u3 : u%3=2) (v3 : v%3=2) (hc : u.Coprime v) : ¬ d ∣ padicValNat 2 n := by
  intro hd
  have ha := h.2.2.2.1
  have ho : Odd d := by
    obtain ⟨t,ht⟩ := hd
    have full : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    rw [ht] at full
    exact (Nat.odd_mul.mp full).1
  have odd_seed : Odd (2^d+1) := by
    have hmod := Nat.odd_iff.mp ho
    have he := Even.pow_of_ne_zero (by decide : Even 2) (by omega : d≠0)
    simpa [Nat.odd_add_one] using he
  have root {w : ℕ} (wd : w ∣ 2^d+1) (w3 : w%3=2) :
      ∃ r, r.Prime ∧ r ∣ w ∧ r ∈ S ∧ r ≠ 5 := by
    obtain ⟨r,hr,hrw,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 w w3
    have rs := hrw.trans wd
    have hr2 : r ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd_seed) (even_iff_two_dvd.mpr rs)
    exact ⟨r,hr,hrw,bad_mem h hr hr2 hr3 (seed_prime h hd hr rs),
      fun eq => five_not_seed (Nat.odd_iff.mp ho) (eq ▸ rs)⟩
  obtain ⟨r,hr,ru,rS,r5⟩ := root ud u3
  obtain ⟨s,_,sv,sS,s5⟩ := root vd v3
  have eq := unique_other h rS r5 sS s5
  have divv : r ∣ v := eq.symm ▸ sv
  have both : r ∣ Nat.gcd u v := Nat.dvd_gcd ru divv
  change Nat.gcd u v = 1 at hc
  rw [hc] at both
  exact hr.not_dvd_one both

end SimpleThreeLayers

namespace SimpleThreeLayers

private theorem prime_by_sqrt {p : ℕ} (hp : 2≤p)
    (check : (List.range (p.sqrt+1)).all (fun d => decide (d < 2 ∨ ¬d ∣ p)) = true) :
    p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, fun d hlo hhi => ?_⟩
  have val := List.all_eq_true.mp check d (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true val).resolve_left (by omega)

set_option maxRecDepth 8192 in
theorem prime_11 : Nat.Prime 11 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_17 : Nat.Prime 17 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_23 : Nat.Prime 23 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_29 : Nat.Prime 29 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_43 : Nat.Prime 43 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_59 : Nat.Prime 59 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_83 : Nat.Prime 83 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_101 : Nat.Prime 101 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_113 : Nat.Prime 113 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_137 : Nat.Prime 137 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_227 : Nat.Prime 227 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_263 : Nat.Prime 263 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_367 : Nat.Prime 367 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_439 : Nat.Prime 439 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_547 : Nat.Prime 547 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_683 : Nat.Prime 683 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_829 : Nat.Prime 829 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_877 : Nat.Prime 877 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_971 : Nat.Prime 971 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1093 : Nat.Prime 1093 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1627 : Nat.Prime 1627 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1699 : Nat.Prime 1699 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1753 : Nat.Prime 1753 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1811 : Nat.Prime 1811 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_2203 : Nat.Prime 2203 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_2221 : Nat.Prime 2221 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_2411 : Nat.Prime 2411 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_2731 : Nat.Prime 2731 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_3769 : Nat.Prime 3769 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_4211 : Nat.Prime 4211 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_4523 : Nat.Prime 4523 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_4643 : Nat.Prime 4643 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_4793 : Nat.Prime 4793 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_5297 : Nat.Prime 5297 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_6449 : Nat.Prime 6449 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_6563 : Nat.Prime 6563 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_7537 : Nat.Prime 7537 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_8537 : Nat.Prime 8537 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_9137 : Nat.Prime 9137 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_10211 : Nat.Prime 10211 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_11633 : Nat.Prime 11633 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_13499 : Nat.Prime 13499 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_15073 : Nat.Prime 15073 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_15107 : Nat.Prime 15107 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_15569 : Nat.Prime 15569 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_16091 : Nat.Prime 16091 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_16433 : Nat.Prime 16433 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_16691 : Nat.Prime 16691 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_18257 : Nat.Prime 18257 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_19793 : Nat.Prime 19793 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_20411 : Nat.Prime 20411 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_21569 : Nat.Prime 21569 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_22571 : Nat.Prime 22571 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_22811 : Nat.Prime 22811 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_25763 : Nat.Prime 25763 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_26891 : Nat.Prime 26891 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_28403 : Nat.Prime 28403 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_29347 : Nat.Prime 29347 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_29819 : Nat.Prime 29819 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_34147 : Nat.Prime 34147 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_34739 : Nat.Prime 34739 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_36017 : Nat.Prime 36017 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_37691 : Nat.Prime 37691 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_37811 : Nat.Prime 37811 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_42467 : Nat.Prime 42467 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_43313 : Nat.Prime 43313 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_43691 : Nat.Prime 43691 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_44273 : Nat.Prime 44273 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_48091 : Nat.Prime 48091 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_48131 : Nat.Prime 48131 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_48593 : Nat.Prime 48593 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_50753 : Nat.Prime 50753 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_53777 : Nat.Prime 53777 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_55313 : Nat.Prime 55313 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_60427 : Nat.Prime 60427 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_61211 : Nat.Prime 61211 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_62827 : Nat.Prime 62827 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_64817 : Nat.Prime 64817 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_67217 : Nat.Prime 67217 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_71249 : Nat.Prime 71249 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_74609 : Nat.Prime 74609 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_75011 : Nat.Prime 75011 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_81667 : Nat.Prime 81667 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_86561 : Nat.Prime 86561 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_95419 : Nat.Prime 95419 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_97961 : Nat.Prime 97961 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_105227 : Nat.Prime 105227 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_111049 : Nat.Prime 111049 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_113497 : Nat.Prime 113497 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_115331 : Nat.Prime 115331 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_118931 : Nat.Prime 118931 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_130121 : Nat.Prime 130121 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_132929 : Nat.Prime 132929 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_134777 : Nat.Prime 134777 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_137867 : Nat.Prime 137867 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_152123 : Nat.Prime 152123 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_152441 : Nat.Prime 152441 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_153371 : Nat.Prime 153371 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_153443 : Nat.Prime 153443 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_163673 : Nat.Prime 163673 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_167873 : Nat.Prime 167873 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_173081 : Nat.Prime 173081 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_174017 : Nat.Prime 174017 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_174281 : Nat.Prime 174281 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_174763 : Nat.Prime 174763 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_181019 : Nat.Prime 181019 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_198281 : Nat.Prime 198281 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_224771 : Nat.Prime 224771 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_230507 : Nat.Prime 230507 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_244843 : Nat.Prime 244843 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_253907 : Nat.Prime 253907 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_256313 : Nat.Prime 256313 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_260363 : Nat.Prime 260363 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_262819 : Nat.Prime 262819 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_277691 : Nat.Prime 277691 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_294923 : Nat.Prime 294923 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_298049 : Nat.Prime 298049 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_306041 : Nat.Prime 306041 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_318443 : Nat.Prime 318443 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_325753 : Nat.Prime 325753 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_340321 : Nat.Prime 340321 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_404507 : Nat.Prime 404507 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_479299 : Nat.Prime 479299 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_502643 : Nat.Prime 502643 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_524123 : Nat.Prime 524123 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_539107 : Nat.Prime 539107 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_605531 : Nat.Prime 605531 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_614153 : Nat.Prime 614153 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_675251 : Nat.Prime 675251 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_797579 : Nat.Prime 797579 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_920753 : Nat.Prime 920753 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_942827 : Nat.Prime 942827 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1015627 : Nat.Prime 1015627 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1274411 : Nat.Prime 1274411 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1319323 : Nat.Prime 1319323 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1326467 : Nat.Prime 1326467 := prime_by_sqrt (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem prime_1431737 : Nat.Prime 1431737 := prime_by_sqrt (by decide) (by decide +kernel)

private theorem square_step {m e : ℕ} {g r s : ZMod m} (h : g^e=r) (hs : r*r=s) :
    g^(2*e)=s := by rw [mul_comm,pow_mul,h,pow_two,hs]

private theorem multiply_step {m e : ℕ} {g r s : ZMod m} (h : g^e=r) (hs : r*r*g=s) :
    g^(2*e+1)=s := by rw [pow_succ,mul_comm 2 e,pow_mul,h,pow_two,hs]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem prime_25781083 : Nat.Prime 25781083 := by
  have v1 : (5 : ZMod 25781083)^1=5 := pow_one _
  have v2 := @square_step 25781083 1 5 5 25 v1 (by decide +kernel)
  have v3 := @multiply_step 25781083 1 5 5 125 v1 (by decide +kernel)
  have v4 := @square_step 25781083 2 5 25 625 v2 (by decide +kernel)
  have v5 := @multiply_step 25781083 2 5 25 3125 v2 (by decide +kernel)
  have v6 := @square_step 25781083 3 5 125 15625 v3 (by decide +kernel)
  have v8 := @square_step 25781083 4 5 625 390625 v4 (by decide +kernel)
  have v10 := @square_step 25781083 5 5 3125 9765625 v5 (by decide +kernel)
  have v12 := @square_step 25781083 6 5 15625 12110878 v6 (by decide +kernel)
  have v13 := @multiply_step 25781083 6 5 15625 8992224 v6 (by decide +kernel)
  have v16 := @square_step 25781083 8 5 390625 15441431 v8 (by decide +kernel)
  have v21 := @multiply_step 25781083 10 5 9765625 18065582 v10 (by decide +kernel)
  have v24 := @square_step 25781083 12 5 12110878 15243529 v12 (by decide +kernel)
  have v27 := @multiply_step 25781083 13 5 8992224 23422066 v13 (by decide +kernel)
  have v32 := @square_step 25781083 16 5 15441431 1461613 v16 (by decide +kernel)
  have v42 := @square_step 25781083 21 5 18065582 22536673 v21 (by decide +kernel)
  have v49 := @multiply_step 25781083 24 5 15243529 10076806 v24 (by decide +kernel)
  have v55 := @multiply_step 25781083 27 5 23422066 5019869 v27 (by decide +kernel)
  have v65 := @multiply_step 25781083 32 5 1461613 21843534 v32 (by decide +kernel)
  have v85 := @multiply_step 25781083 42 5 22536673 8882569 v42 (by decide +kernel)
  have v98 := @square_step 25781083 49 5 10076806 1130761 v49 (by decide +kernel)
  have v111 := @multiply_step 25781083 55 5 5019869 22848347 v55 (by decide +kernel)
  have v131 := @multiply_step 25781083 65 5 21843534 12791309 v65 (by decide +kernel)
  have v170 := @square_step 25781083 85 5 8882569 18123889 v85 (by decide +kernel)
  have v196 := @square_step 25781083 98 5 1130761 7627736 v98 (by decide +kernel)
  have v222 := @square_step 25781083 111 5 22848347 10221734 v111 (by decide +kernel)
  have v262 := @square_step 25781083 131 5 12791309 5160621 v131 (by decide +kernel)
  have v340 := @square_step 25781083 170 5 18123889 17721969 v170 (by decide +kernel)
  have v393 := @multiply_step 25781083 196 5 7627736 1218788 v196 (by decide +kernel)
  have v524 := @square_step 25781083 262 5 5160621 21461226 v262 (by decide +kernel)
  have v680 := @square_step 25781083 340 5 17721969 15744250 v340 (by decide +kernel)
  have v786 := @square_step 25781083 393 5 1218788 15529733 v393 (by decide +kernel)
  have v1049 := @multiply_step 25781083 524 5 21461226 9714131 v524 (by decide +kernel)
  have v1360 := @square_step 25781083 680 5 15744250 7493452 v680 (by decide +kernel)
  have v1573 := @multiply_step 25781083 786 5 15529733 5751169 v786 (by decide +kernel)
  have v2098 := @square_step 25781083 1049 5 9714131 8591233 v1049 (by decide +kernel)
  have v2721 := @multiply_step 25781083 1360 5 7493452 1000477 v1360 (by decide +kernel)
  have v3147 := @multiply_step 25781083 1573 5 5751169 6536895 v1573 (by decide +kernel)
  have v4196 := @square_step 25781083 2098 5 8591233 3193597 v2098 (by decide +kernel)
  have v5443 := @multiply_step 25781083 2721 5 1000477 18400270 v2721 (by decide +kernel)
  have v6294 := @square_step 25781083 3147 5 6536895 11317260 v3147 (by decide +kernel)
  have v8392 := @square_step 25781083 4196 5 3193597 13801443 v4196 (by decide +kernel)
  have v10887 := @multiply_step 25781083 5443 5 18400270 13966241 v5443 (by decide +kernel)
  have v12588 := @square_step 25781083 6294 5 11317260 5125766 v6294 (by decide +kernel)
  have v16784 := @square_step 25781083 8392 5 13801443 9612701 v8392 (by decide +kernel)
  have v21774 := @square_step 25781083 10887 5 13966241 3511282 v10887 (by decide +kernel)
  have v25176 := @square_step 25781083 12588 5 5125766 1182539 v12588 (by decide +kernel)
  have v33569 := @multiply_step 25781083 16784 5 9612701 21147720 v16784 (by decide +kernel)
  have v43549 := @multiply_step 25781083 21774 5 3511282 23702241 v21774 (by decide +kernel)
  have v50353 := @multiply_step 25781083 25176 5 1182539 8036507 v25176 (by decide +kernel)
  have v67138 := @square_step 25781083 33569 5 21147720 15970254 v33569 (by decide +kernel)
  have v87098 := @square_step 25781083 43549 5 23702241 4242006 v43549 (by decide +kernel)
  have v100707 := @multiply_step 25781083 50353 5 8036507 3885576 v50353 (by decide +kernel)
  have v134276 := @square_step 25781083 67138 5 15970254 7121974 v67138 (by decide +kernel)
  have v174196 := @square_step 25781083 87098 5 4242006 11934945 v87098 (by decide +kernel)
  have v201414 := @square_step 25781083 100707 5 3885576 15055063 v100707 (by decide +kernel)
  have v268552 := @square_step 25781083 134276 5 7121974 11748903 v134276 (by decide +kernel)
  have v348393 := @multiply_step 25781083 174196 5 11934945 32 v174196 (by decide +kernel)
  have v402829 := @multiply_step 25781083 201414 5 15055063 24026879 v201414 (by decide +kernel)
  have v537105 := @multiply_step 25781083 268552 5 11748903 14418772 v268552 (by decide +kernel)
  have v696786 := @square_step 25781083 348393 5 32 1024 v348393 (by decide +kernel)
  have v805658 := @square_step 25781083 402829 5 24026879 1606736 v402829 (by decide +kernel)
  have v1074211 := @multiply_step 25781083 537105 5 14418772 10330404 v537105 (by decide +kernel)
  have v1611317 := @multiply_step 25781083 805658 5 1606736 7575289 v805658 (by decide +kernel)
  have v2148423 := @multiply_step 25781083 1074211 5 10330404 6008684 v1074211 (by decide +kernel)
  have v3222635 := @multiply_step 25781083 1611317 5 7575289 22633033 v1611317 (by decide +kernel)
  have v4296847 := @multiply_step 25781083 2148423 5 6008684 5157976 v2148423 (by decide +kernel)
  have v6445270 := @square_step 25781083 3222635 5 22633033 22059466 v3222635 (by decide +kernel)
  have v8593694 := @square_step 25781083 4296847 5 5157976 5157975 v4296847 (by decide +kernel)
  have v12890541 := @multiply_step 25781083 6445270 5 22059466 25781082 v6445270 (by decide +kernel)
  have v25781082 := @square_step 25781083 12890541 5 25781082 1 v12890541 (by decide +kernel)
  apply lucas_primality 25781083 5 v25781082
  intro q hq hd
  have hm : q ∈ (25781083-1 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩
  rw [show (25781083-1 : ℕ).primeFactors = {2, 3, 37, 116131} by decide +kernel] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · change (5 : ZMod 25781083)^12890541≠1
    rw [v12890541]; decide
  · change (5 : ZMod 25781083)^8593694≠1
    rw [v8593694]; decide
  · change (5 : ZMod 25781083)^696786≠1
    rw [v696786]; decide
  · change (5 : ZMod 25781083)^222≠1
    rw [v222]; decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem prime_715827883 : Nat.Prime 715827883 := by
  have v1 : (5 : ZMod 715827883)^1=5 := pow_one _
  have v2 := @square_step 715827883 1 5 5 25 v1 (by decide +kernel)
  have v3 := @multiply_step 715827883 1 5 5 125 v1 (by decide +kernel)
  have v4 := @square_step 715827883 2 5 25 625 v2 (by decide +kernel)
  have v5 := @multiply_step 715827883 2 5 25 3125 v2 (by decide +kernel)
  have v6 := @square_step 715827883 3 5 125 15625 v3 (by decide +kernel)
  have v7 := @multiply_step 715827883 3 5 125 78125 v3 (by decide +kernel)
  have v8 := @square_step 715827883 4 5 625 390625 v4 (by decide +kernel)
  have v9 := @multiply_step 715827883 4 5 625 1953125 v4 (by decide +kernel)
  have v10 := @square_step 715827883 5 5 3125 9765625 v5 (by decide +kernel)
  have v11 := @multiply_step 715827883 5 5 3125 48828125 v5 (by decide +kernel)
  have v12 := @square_step 715827883 6 5 15625 244140625 v6 (by decide +kernel)
  have v14 := @square_step 715827883 7 5 78125 376892561 v7 (by decide +kernel)
  have v15 := @multiply_step 715827883 7 5 78125 452807039 v7 (by decide +kernel)
  have v16 := @square_step 715827883 8 5 390625 116551546 v8 (by decide +kernel)
  have v18 := @square_step 715827883 9 5 1953125 50477118 v9 (by decide +kernel)
  have v21 := @multiply_step 715827883 10 5 9765625 583016686 v10 (by decide +kernel)
  have v22 := @square_step 715827883 11 5 48828125 51771898 v11 (by decide +kernel)
  have v24 := @square_step 715827883 12 5 244140625 578469567 v12 (by decide +kernel)
  have v28 := @square_step 715827883 14 5 376892561 50398460 v14 (by decide +kernel)
  have v31 := @multiply_step 715827883 15 5 452807039 573184436 v15 (by decide +kernel)
  have v32 := @square_step 715827883 16 5 116551546 2610648 v16 (by decide +kernel)
  have v36 := @square_step 715827883 18 5 50477118 199999234 v18 (by decide +kernel)
  have v42 := @square_step 715827883 21 5 583016686 399321955 v21 (by decide +kernel)
  have v44 := @square_step 715827883 22 5 51771898 677286396 v22 (by decide +kernel)
  have v48 := @square_step 715827883 24 5 578469567 249718647 v24 (by decide +kernel)
  have v56 := @square_step 715827883 28 5 50398460 480867965 v28 (by decide +kernel)
  have v62 := @square_step 715827883 31 5 573184436 232493157 v31 (by decide +kernel)
  have v65 := @multiply_step 715827883 32 5 2610648 428529305 v32 (by decide +kernel)
  have v72 := @square_step 715827883 36 5 199999234 297693098 v36 (by decide +kernel)
  have v85 := @multiply_step 715827883 42 5 399321955 437493201 v42 (by decide +kernel)
  have v88 := @square_step 715827883 44 5 677286396 283731017 v44 (by decide +kernel)
  have v97 := @multiply_step 715827883 48 5 249718647 407814260 v48 (by decide +kernel)
  have v113 := @multiply_step 715827883 56 5 480867965 167441118 v56 (by decide +kernel)
  have v124 := @square_step 715827883 62 5 232493157 515880420 v62 (by decide +kernel)
  have v131 := @multiply_step 715827883 65 5 428529305 616343834 v65 (by decide +kernel)
  have v144 := @square_step 715827883 72 5 297693098 43461607 v72 (by decide +kernel)
  have v170 := @square_step 715827883 85 5 437493201 307584728 v85 (by decide +kernel)
  have v176 := @square_step 715827883 88 5 283731017 658796421 v88 (by decide +kernel)
  have v195 := @multiply_step 715827883 97 5 407814260 141366879 v97 (by decide +kernel)
  have v227 := @multiply_step 715827883 113 5 167441118 494117165 v113 (by decide +kernel)
  have v248 := @square_step 715827883 124 5 515880420 694586369 v124 (by decide +kernel)
  have v263 := @multiply_step 715827883 131 5 616343834 191058414 v131 (by decide +kernel)
  have v289 := @multiply_step 715827883 144 5 43461607 636221609 v144 (by decide +kernel)
  have v341 := @multiply_step 715827883 170 5 307584728 376057818 v170 (by decide +kernel)
  have v352 := @square_step 715827883 176 5 658796421 333147448 v176 (by decide +kernel)
  have v390 := @square_step 715827883 195 5 141366879 687284776 v195 (by decide +kernel)
  have v455 := @multiply_step 715827883 227 5 494117165 105828552 v227 (by decide +kernel)
  have v496 := @square_step 715827883 248 5 694586369 569971753 v248 (by decide +kernel)
  have v527 := @multiply_step 715827883 263 5 191058414 409830039 v263 (by decide +kernel)
  have v578 := @square_step 715827883 289 5 636221609 468129312 v289 (by decide +kernel)
  have v682 := @square_step 715827883 341 5 376057818 495775002 v341 (by decide +kernel)
  have v704 := @square_step 715827883 352 5 333147448 67029590 v352 (by decide +kernel)
  have v780 := @square_step 715827883 390 5 687284776 189595244 v390 (by decide +kernel)
  have v910 := @square_step 715827883 455 5 105828552 422272379 v455 (by decide +kernel)
  have v992 := @square_step 715827883 496 5 569971753 396980433 v496 (by decide +kernel)
  have v1055 := @multiply_step 715827883 527 5 409830039 570996059 v527 (by decide +kernel)
  have v1157 := @multiply_step 715827883 578 5 468129312 624644273 v578 (by decide +kernel)
  have v1365 := @multiply_step 715827883 682 5 495775002 392611217 v682 (by decide +kernel)
  have v1409 := @multiply_step 715827883 704 5 67029590 362339968 v704 (by decide +kernel)
  have v1560 := @square_step 715827883 780 5 189595244 693135579 v780 (by decide +kernel)
  have v1820 := @square_step 715827883 910 5 422272379 176265700 v910 (by decide +kernel)
  have v1985 := @multiply_step 715827883 992 5 396980433 387680155 v992 (by decide +kernel)
  have v2111 := @multiply_step 715827883 1055 5 570996059 138186168 v1055 (by decide +kernel)
  have v2314 := @square_step 715827883 1157 5 624644273 349921001 v1157 (by decide +kernel)
  have v2730 := @square_step 715827883 1365 5 392611217 297613981 v1365 (by decide +kernel)
  have v2818 := @square_step 715827883 1409 5 362339968 543689495 v1409 (by decide +kernel)
  have v3120 := @square_step 715827883 1560 5 693135579 567429887 v1560 (by decide +kernel)
  have v3640 := @square_step 715827883 1820 5 176265700 415425825 v1820 (by decide +kernel)
  have v3971 := @multiply_step 715827883 1985 5 387680155 432447992 v1985 (by decide +kernel)
  have v4223 := @multiply_step 715827883 2111 5 138186168 36958919 v2111 (by decide +kernel)
  have v4629 := @multiply_step 715827883 2314 5 349921001 338662454 v2314 (by decide +kernel)
  have v5461 := @multiply_step 715827883 2730 5 297613981 155066926 v2730 (by decide +kernel)
  have v5637 := @multiply_step 715827883 2818 5 543689495 651241922 v2818 (by decide +kernel)
  have v6241 := @multiply_step 715827883 3120 5 567429887 5013130 v3120 (by decide +kernel)
  have v7281 := @multiply_step 715827883 3640 5 415425825 215638844 v3640 (by decide +kernel)
  have v7943 := @multiply_step 715827883 3971 5 432447992 635616520 v3971 (by decide +kernel)
  have v8447 := @multiply_step 715827883 4223 5 36958919 147259249 v4223 (by decide +kernel)
  have v9258 := @square_step 715827883 4629 5 338662454 63496377 v4629 (by decide +kernel)
  have v10922 := @square_step 715827883 5461 5 155066926 595770018 v5461 (by decide +kernel)
  have v11275 := @multiply_step 715827883 5637 5 651241922 509364094 v5637 (by decide +kernel)
  have v12483 := @multiply_step 715827883 6241 5 5013130 219574797 v6241 (by decide +kernel)
  have v14563 := @multiply_step 715827883 7281 5 215638844 259781871 v7281 (by decide +kernel)
  have v15887 := @multiply_step 715827883 7943 5 635616520 119634249 v7943 (by decide +kernel)
  have v16895 := @multiply_step 715827883 8447 5 147259249 537907080 v8447 (by decide +kernel)
  have v18517 := @multiply_step 715827883 9258 5 63496377 40596704 v9258 (by decide +kernel)
  have v21845 := @multiply_step 715827883 10922 5 595770018 118115330 v10922 (by decide +kernel)
  have v22550 := @square_step 715827883 11275 5 509364094 570312869 v11275 (by decide +kernel)
  have v24966 := @square_step 715827883 12483 5 219574797 498401679 v12483 (by decide +kernel)
  have v29127 := @multiply_step 715827883 14563 5 259781871 324625171 v14563 (by decide +kernel)
  have v31775 := @multiply_step 715827883 15887 5 119634249 370582183 v15887 (by decide +kernel)
  have v33790 := @square_step 715827883 16895 5 537907080 483391795 v16895 (by decide +kernel)
  have v37035 := @multiply_step 715827883 18517 5 40596704 181421744 v18517 (by decide +kernel)
  have v43690 := @square_step 715827883 21845 5 118115330 576065248 v21845 (by decide +kernel)
  have v45100 := @square_step 715827883 22550 5 570312869 307722513 v22550 (by decide +kernel)
  have v49932 := @square_step 715827883 24966 5 498401679 324233526 v24966 (by decide +kernel)
  have v58254 := @square_step 715827883 29127 5 324625171 55285310 v29127 (by decide +kernel)
  have v63550 := @square_step 715827883 31775 5 370582183 205257991 v31775 (by decide +kernel)
  have v67581 := @multiply_step 715827883 33790 5 483391795 293888199 v33790 (by decide +kernel)
  have v74071 := @multiply_step 715827883 37035 5 181421744 498135540 v37035 (by decide +kernel)
  have v87381 := @multiply_step 715827883 43690 5 576065248 605679751 v43690 (by decide +kernel)
  have v90200 := @square_step 715827883 45100 5 307722513 249096184 v45100 (by decide +kernel)
  have v99864 := @square_step 715827883 49932 5 324233526 268503160 v49932 (by decide +kernel)
  have v116508 := @square_step 715827883 58254 5 55285310 700470444 v58254 (by decide +kernel)
  have v127100 := @square_step 715827883 63550 5 205257991 393924600 v63550 (by decide +kernel)
  have v135163 := @multiply_step 715827883 67581 5 293888199 677256635 v67581 (by decide +kernel)
  have v148143 := @multiply_step 715827883 74071 5 498135540 712173468 v74071 (by decide +kernel)
  have v174762 := @square_step 715827883 87381 5 605679751 528621561 v87381 (by decide +kernel)
  have v180400 := @square_step 715827883 90200 5 249096184 228804764 v90200 (by decide +kernel)
  have v199728 := @square_step 715827883 99864 5 268503160 255292960 v99864 (by decide +kernel)
  have v233016 := @square_step 715827883 116508 5 700470444 677575764 v116508 (by decide +kernel)
  have v254200 := @square_step 715827883 127100 5 393924600 397349464 v127100 (by decide +kernel)
  have v270327 := @multiply_step 715827883 135163 5 677256635 26566504 v135163 (by decide +kernel)
  have v296286 := @square_step 715827883 148143 5 712173468 264006977 v148143 (by decide +kernel)
  have v349525 := @multiply_step 715827883 174762 5 528621561 620288879 v174762 (by decide +kernel)
  have v360800 := @square_step 715827883 180400 5 228804764 209112752 v180400 (by decide +kernel)
  have v399457 := @multiply_step 715827883 199728 5 255292960 272375147 v199728 (by decide +kernel)
  have v466033 := @multiply_step 715827883 233016 5 677575764 582609890 v233016 (by decide +kernel)
  have v508400 := @square_step 715827883 254200 5 397349464 199839455 v254200 (by decide +kernel)
  have v540655 := @multiply_step 715827883 270327 5 26566504 218017850 v270327 (by decide +kernel)
  have v592572 := @square_step 715827883 296286 5 264006977 394166490 v296286 (by decide +kernel)
  have v699050 := @square_step 715827883 349525 5 620288879 276380383 v349525 (by decide +kernel)
  have v721600 := @square_step 715827883 360800 5 209112752 87972174 v360800 (by decide +kernel)
  have v798915 := @multiply_step 715827883 399457 5 272375147 68030040 v399457 (by decide +kernel)
  have v932067 := @multiply_step 715827883 466033 5 582609890 25103211 v466033 (by decide +kernel)
  have v1016800 := @square_step 715827883 508400 5 199839455 678705351 v508400 (by decide +kernel)
  have v1081311 := @multiply_step 715827883 540655 5 218017850 124671656 v540655 (by decide +kernel)
  have v1185145 := @multiply_step 715827883 592572 5 394166490 285422819 v592572 (by decide +kernel)
  have v1398101 := @multiply_step 715827883 699050 5 276380383 96987714 v699050 (by decide +kernel)
  have v1443201 := @multiply_step 715827883 721600 5 87972174 530165784 v721600 (by decide +kernel)
  have v1597830 := @square_step 715827883 798915 5 68030040 664940837 v798915 (by decide +kernel)
  have v1864135 := @multiply_step 715827883 932067 5 25103211 714918803 v932067 (by decide +kernel)
  have v2033601 := @multiply_step 715827883 1016800 5 678705351 169241018 v1016800 (by decide +kernel)
  have v2162622 := @square_step 715827883 1081311 5 124671656 446444286 v1081311 (by decide +kernel)
  have v2370291 := @multiply_step 715827883 1185145 5 285422819 468501449 v1185145 (by decide +kernel)
  have v2796202 := @square_step 715827883 1398101 5 96987714 481682043 v1398101 (by decide +kernel)
  have v2886402 := @square_step 715827883 1443201 5 530165784 324611522 v1443201 (by decide +kernel)
  have v3195660 := @square_step 715827883 1597830 5 664940837 547894925 v1597830 (by decide +kernel)
  have v3728270 := @square_step 715827883 1864135 5 714918803 361069418 v1864135 (by decide +kernel)
  have v4067203 := @multiply_step 715827883 2033601 5 169241018 81501222 v2033601 (by decide +kernel)
  have v4740582 := @square_step 715827883 2370291 5 468501449 451339760 v2370291 (by decide +kernel)
  have v5592405 := @multiply_step 715827883 2796202 5 481682043 457578444 v2796202 (by decide +kernel)
  have v5772805 := @multiply_step 715827883 2886402 5 324611522 958933 v2886402 (by decide +kernel)
  have v6391320 := @square_step 715827883 3195660 5 547894925 117799934 v3195660 (by decide +kernel)
  have v7456540 := @square_step 715827883 3728270 5 361069418 45046493 v3728270 (by decide +kernel)
  have v8134407 := @multiply_step 715827883 4067203 5 81501222 408924027 v4067203 (by decide +kernel)
  have v11184810 := @square_step 715827883 5592405 5 457578444 133599780 v5592405 (by decide +kernel)
  have v11545611 := @multiply_step 715827883 5772805 5 958933 715827819 v5772805 (by decide +kernel)
  have v12782640 := @square_step 715827883 6391320 5 117799934 574759139 v6391320 (by decide +kernel)
  have v14913080 := @square_step 715827883 7456540 5 45046493 598543629 v7456540 (by decide +kernel)
  have v16268815 := @multiply_step 715827883 8134407 5 408924027 436305959 v8134407 (by decide +kernel)
  have v22369621 := @multiply_step 715827883 11184810 5 133599780 502046678 v11184810 (by decide +kernel)
  have v23091222 := @square_step 715827883 11545611 5 715827819 4096 v11545611 (by decide +kernel)
  have v25565281 := @multiply_step 715827883 12782640 5 574759139 30978454 v12782640 (by decide +kernel)
  have v29826161 := @multiply_step 715827883 14913080 5 598543629 516632873 v14913080 (by decide +kernel)
  have v32537631 := @multiply_step 715827883 16268815 5 436305959 422799013 v16268815 (by decide +kernel)
  have v44739242 := @square_step 715827883 22369621 5 502046678 190617865 v22369621 (by decide +kernel)
  have v51130563 := @multiply_step 715827883 25565281 5 30978454 628210523 v25565281 (by decide +kernel)
  have v59652323 := @multiply_step 715827883 29826161 5 516632873 334609794 v29826161 (by decide +kernel)
  have v65075262 := @square_step 715827883 32537631 5 422799013 423957234 v32537631 (by decide +kernel)
  have v89478485 := @multiply_step 715827883 44739242 5 190617865 448260386 v44739242 (by decide +kernel)
  have v102261126 := @square_step 715827883 51130563 5 628210523 131416656 v51130563 (by decide +kernel)
  have v119304647 := @multiply_step 715827883 59652323 5 334609794 151888733 v59652323 (by decide +kernel)
  have v178956970 := @square_step 715827883 89478485 5 448260386 89598352 v89478485 (by decide +kernel)
  have v238609294 := @square_step 715827883 119304647 5 151888733 151888732 v119304647 (by decide +kernel)
  have v357913941 := @multiply_step 715827883 178956970 5 89598352 715827882 v178956970 (by decide +kernel)
  have v715827882 := @square_step 715827883 357913941 5 715827882 1 v357913941 (by decide +kernel)
  apply lucas_primality 715827883 5 v715827882
  intro q hq hd
  have hm : q ∈ (715827883-1 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩
  rw [show (715827883-1 : ℕ).primeFactors = {2, 3, 7, 11, 31, 151, 331} by decide +kernel] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (5 : ZMod 715827883)^357913941≠1
    rw [v357913941]; decide
  · change (5 : ZMod 715827883)^238609294≠1
    rw [v238609294]; decide
  · change (5 : ZMod 715827883)^102261126≠1
    rw [v102261126]; decide
  · change (5 : ZMod 715827883)^65075262≠1
    rw [v65075262]; decide
  · change (5 : ZMod 715827883)^23091222≠1
    rw [v23091222]; decide
  · change (5 : ZMod 715827883)^4740582≠1
    rw [v4740582]; decide
  · change (5 : ZMod 715827883)^2162622≠1
    rw [v2162622]; decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  have v1 : (3 : ZMod 2932031007403)^1=3 := pow_one _
  have v2 := @square_step 2932031007403 1 3 3 9 v1 (by decide +kernel)
  have v3 := @multiply_step 2932031007403 1 3 3 27 v1 (by decide +kernel)
  have v4 := @square_step 2932031007403 2 3 9 81 v2 (by decide +kernel)
  have v5 := @multiply_step 2932031007403 2 3 9 243 v2 (by decide +kernel)
  have v6 := @square_step 2932031007403 3 3 27 729 v3 (by decide +kernel)
  have v7 := @multiply_step 2932031007403 3 3 27 2187 v3 (by decide +kernel)
  have v8 := @square_step 2932031007403 4 3 81 6561 v4 (by decide +kernel)
  have v10 := @square_step 2932031007403 5 3 243 59049 v5 (by decide +kernel)
  have v12 := @square_step 2932031007403 6 3 729 531441 v6 (by decide +kernel)
  have v14 := @square_step 2932031007403 7 3 2187 4782969 v7 (by decide +kernel)
  have v15 := @multiply_step 2932031007403 7 3 2187 14348907 v7 (by decide +kernel)
  have v16 := @square_step 2932031007403 8 3 6561 43046721 v8 (by decide +kernel)
  have v21 := @multiply_step 2932031007403 10 3 59049 10460353203 v10 (by decide +kernel)
  have v24 := @square_step 2932031007403 12 3 531441 282429536481 v12 (by decide +kernel)
  have v28 := @square_step 2932031007403 14 3 4782969 2352575403140 v14 (by decide +kernel)
  have v31 := @multiply_step 2932031007403 15 3 14348907 1946884729317 v15 (by decide +kernel)
  have v32 := @square_step 2932031007403 16 3 43046721 2908623180548 v16 (by decide +kernel)
  have v42 := @square_step 2932031007403 21 3 10460353203 1709867533321 v21 (by decide +kernel)
  have v43 := @multiply_step 2932031007403 21 3 10460353203 2197571592560 v21 (by decide +kernel)
  have v48 := @square_step 2932031007403 24 3 282429536481 380253644734 v24 (by decide +kernel)
  have v56 := @square_step 2932031007403 28 3 2352575403140 2617806807224 v28 (by decide +kernel)
  have v63 := @multiply_step 2932031007403 31 3 1946884729317 1818960948232 v31 (by decide +kernel)
  have v64 := @square_step 2932031007403 32 3 2908623180548 2524851837293 v32 (by decide +kernel)
  have v85 := @multiply_step 2932031007403 42 3 1709867533321 2257192901101 v42 (by decide +kernel)
  have v86 := @square_step 2932031007403 43 3 2197571592560 907516688497 v43 (by decide +kernel)
  have v97 := @multiply_step 2932031007403 48 3 380253644734 598681271569 v48 (by decide +kernel)
  have v113 := @multiply_step 2932031007403 56 3 2617806807224 271695855166 v56 (by decide +kernel)
  have v127 := @multiply_step 2932031007403 63 3 1818960948232 1525834369418 v63 (by decide +kernel)
  have v128 := @square_step 2932031007403 64 3 2524851837293 1645472100851 v64 (by decide +kernel)
  have v129 := @multiply_step 2932031007403 64 3 2524851837293 2004385295150 v64 (by decide +kernel)
  have v170 := @square_step 2932031007403 85 3 2257192901101 1014813098424 v85 (by decide +kernel)
  have v172 := @square_step 2932031007403 86 3 907516688497 337224863607 v86 (by decide +kernel)
  have v195 := @multiply_step 2932031007403 97 3 598681271569 2799550226667 v97 (by decide +kernel)
  have v227 := @multiply_step 2932031007403 113 3 271695855166 2887789455931 v113 (by decide +kernel)
  have v254 := @square_step 2932031007403 127 3 1525834369418 1496012331302 v127 (by decide +kernel)
  have v257 := @multiply_step 2932031007403 128 3 1645472100851 2275929848915 v128 (by decide +kernel)
  have v259 := @multiply_step 2932031007403 129 3 2004385295150 2891182595817 v129 (by decide +kernel)
  have v341 := @multiply_step 2932031007403 170 3 1014813098424 2430936769063 v170 (by decide +kernel)
  have v344 := @square_step 2932031007403 172 3 337224863607 1130610601835 v172 (by decide +kernel)
  have v390 := @square_step 2932031007403 195 3 2799550226667 701908079387 v195 (by decide +kernel)
  have v455 := @multiply_step 2932031007403 227 3 2887789455931 2245085519808 v227 (by decide +kernel)
  have v508 := @square_step 2932031007403 254 3 1496012331302 2107297030413 v254 (by decide +kernel)
  have v515 := @multiply_step 2932031007403 257 3 2275929848915 2437892883118 v257 (by decide +kernel)
  have v518 := @square_step 2932031007403 259 3 2891182595817 1318425681320 v259 (by decide +kernel)
  have v682 := @square_step 2932031007403 341 3 2430936769063 1014435416344 v341 (by decide +kernel)
  have v688 := @square_step 2932031007403 344 3 1130610601835 651604649220 v344 (by decide +kernel)
  have v780 := @square_step 2932031007403 390 3 701908079387 1304855164606 v390 (by decide +kernel)
  have v910 := @square_step 2932031007403 455 3 2245085519808 2272580267116 v455 (by decide +kernel)
  have v1016 := @square_step 2932031007403 508 3 2107297030413 2783122465600 v508 (by decide +kernel)
  have v1031 := @multiply_step 2932031007403 515 3 2437892883118 1730373973287 v515 (by decide +kernel)
  have v1037 := @multiply_step 2932031007403 518 3 1318425681320 669293342933 v518 (by decide +kernel)
  have v1365 := @multiply_step 2932031007403 682 3 1014435416344 2075577055689 v682 (by decide +kernel)
  have v1376 := @square_step 2932031007403 688 3 651604649220 2628324795680 v688 (by decide +kernel)
  have v1560 := @square_step 2932031007403 780 3 1304855164606 2350733917150 v780 (by decide +kernel)
  have v1820 := @square_step 2932031007403 910 3 2272580267116 1205421772253 v910 (by decide +kernel)
  have v2032 := @square_step 2932031007403 1016 3 2783122465600 838363973438 v1016 (by decide +kernel)
  have v2063 := @multiply_step 2932031007403 1031 3 1730373973287 2223378597347 v1031 (by decide +kernel)
  have v2074 := @square_step 2932031007403 1037 3 669293342933 2191128776616 v1037 (by decide +kernel)
  have v2730 := @square_step 2932031007403 1365 3 2075577055689 467204396201 v1365 (by decide +kernel)
  have v2752 := @square_step 2932031007403 1376 3 2628324795680 433222029498 v1376 (by decide +kernel)
  have v3120 := @square_step 2932031007403 1560 3 2350733917150 1864696112270 v1560 (by decide +kernel)
  have v3640 := @square_step 2932031007403 1820 3 1205421772253 396294863614 v1820 (by decide +kernel)
  have v4064 := @square_step 2932031007403 2032 3 838363973438 201361818803 v2032 (by decide +kernel)
  have v4127 := @multiply_step 2932031007403 2063 3 2223378597347 1348516363337 v2063 (by decide +kernel)
  have v4148 := @square_step 2932031007403 2074 3 2191128776616 496587097141 v2074 (by decide +kernel)
  have v5461 := @multiply_step 2932031007403 2730 3 467204396201 2911973014023 v2730 (by decide +kernel)
  have v5504 := @square_step 2932031007403 2752 3 433222029498 907882697472 v2752 (by decide +kernel)
  have v6241 := @multiply_step 2932031007403 3120 3 1864696112270 72424893220 v3120 (by decide +kernel)
  have v7281 := @multiply_step 2932031007403 3640 3 396294863614 1689538172378 v3640 (by decide +kernel)
  have v8128 := @square_step 2932031007403 4064 3 201361818803 1280587987345 v4064 (by decide +kernel)
  have v8255 := @multiply_step 2932031007403 4127 3 1348516363337 2360550149634 v4127 (by decide +kernel)
  have v8297 := @multiply_step 2932031007403 4148 3 496587097141 1485452675261 v4148 (by decide +kernel)
  have v10922 := @square_step 2932031007403 5461 3 2911973014023 1200127912034 v5461 (by decide +kernel)
  have v11008 := @square_step 2932031007403 5504 3 907882697472 2892242187285 v5504 (by decide +kernel)
  have v12483 := @multiply_step 2932031007403 6241 3 72424893220 1464888125009 v6241 (by decide +kernel)
  have v14563 := @multiply_step 2932031007403 7281 3 1689538172378 942803285578 v7281 (by decide +kernel)
  have v16256 := @square_step 2932031007403 8128 3 1280587987345 2232546317216 v8128 (by decide +kernel)
  have v16511 := @multiply_step 2932031007403 8255 3 2360550149634 1490750281958 v8255 (by decide +kernel)
  have v16594 := @square_step 2932031007403 8297 3 1485452675261 2877575977385 v8297 (by decide +kernel)
  have v21845 := @multiply_step 2932031007403 10922 3 1200127912034 681212063961 v10922 (by decide +kernel)
  have v22017 := @multiply_step 2932031007403 11008 3 2892242187285 1223919570577 v11008 (by decide +kernel)
  have v24966 := @square_step 2932031007403 12483 3 1464888125009 784159694161 v12483 (by decide +kernel)
  have v29127 := @multiply_step 2932031007403 14563 3 942803285578 1850515922721 v14563 (by decide +kernel)
  have v32513 := @multiply_step 2932031007403 16256 3 2232546317216 884914149200 v16256 (by decide +kernel)
  have v33023 := @multiply_step 2932031007403 16511 3 1490750281958 1657464492721 v16511 (by decide +kernel)
  have v33189 := @multiply_step 2932031007403 16594 3 2877575977385 652413541335 v16594 (by decide +kernel)
  have v43690 := @square_step 2932031007403 21845 3 681212063961 2812489097508 v21845 (by decide +kernel)
  have v44034 := @square_step 2932031007403 22017 3 1223919570577 1157714956067 v22017 (by decide +kernel)
  have v49932 := @square_step 2932031007403 24966 3 784159694161 2085056850978 v24966 (by decide +kernel)
  have v58254 := @square_step 2932031007403 29127 3 1850515922721 841384766941 v29127 (by decide +kernel)
  have v65027 := @multiply_step 2932031007403 32513 3 884914149200 1968302858831 v32513 (by decide +kernel)
  have v66047 := @multiply_step 2932031007403 33023 3 1657464492721 2588039755995 v33023 (by decide +kernel)
  have v66378 := @square_step 2932031007403 33189 3 652413541335 2213991529952 v33189 (by decide +kernel)
  have v87381 := @multiply_step 2932031007403 43690 3 2812489097508 1475868195961 v43690 (by decide +kernel)
  have v88069 := @multiply_step 2932031007403 44034 3 1157714956067 1963717329232 v44034 (by decide +kernel)
  have v99864 := @square_step 2932031007403 49932 3 2085056850978 480426318556 v49932 (by decide +kernel)
  have v116508 := @square_step 2932031007403 58254 3 841384766941 674147896792 v58254 (by decide +kernel)
  have v130055 := @multiply_step 2932031007403 65027 3 1968302858831 825102837375 v65027 (by decide +kernel)
  have v132095 := @multiply_step 2932031007403 66047 3 2588039755995 636386703270 v66047 (by decide +kernel)
  have v132757 := @multiply_step 2932031007403 66378 3 2213991529952 629915972004 v66378 (by decide +kernel)
  have v174762 := @square_step 2932031007403 87381 3 1475868195961 1060630742286 v87381 (by decide +kernel)
  have v176138 := @square_step 2932031007403 88069 3 1963717329232 2223489271459 v88069 (by decide +kernel)
  have v199728 := @square_step 2932031007403 99864 3 480426318556 1563646112052 v99864 (by decide +kernel)
  have v233016 := @square_step 2932031007403 116508 3 674147896792 1217994240389 v116508 (by decide +kernel)
  have v260111 := @multiply_step 2932031007403 130055 3 825102837375 390817442005 v130055 (by decide +kernel)
  have v264191 := @multiply_step 2932031007403 132095 3 636386703270 1335656567144 v132095 (by decide +kernel)
  have v265514 := @square_step 2932031007403 132757 3 629915972004 1849706813595 v132757 (by decide +kernel)
  have v349525 := @multiply_step 2932031007403 174762 3 1060630742286 676419391116 v174762 (by decide +kernel)
  have v352277 := @multiply_step 2932031007403 176138 3 2223489271459 2242336380093 v176138 (by decide +kernel)
  have v399457 := @multiply_step 2932031007403 199728 3 1563646112052 2682161804521 v199728 (by decide +kernel)
  have v466033 := @multiply_step 2932031007403 233016 3 1217994240389 2693847744850 v233016 (by decide +kernel)
  have v520223 := @multiply_step 2932031007403 260111 3 390817442005 1817574829429 v260111 (by decide +kernel)
  have v528383 := @multiply_step 2932031007403 264191 3 1335656567144 2134592167990 v264191 (by decide +kernel)
  have v531029 := @multiply_step 2932031007403 265514 3 1849706813595 2503308999447 v265514 (by decide +kernel)
  have v699050 := @square_step 2932031007403 349525 3 676419391116 2155891918589 v349525 (by decide +kernel)
  have v704555 := @multiply_step 2932031007403 352277 3 2242336380093 2319836216434 v352277 (by decide +kernel)
  have v798915 := @multiply_step 2932031007403 399457 3 2682161804521 1749317952800 v399457 (by decide +kernel)
  have v932067 := @multiply_step 2932031007403 466033 3 2693847744850 2140274625059 v466033 (by decide +kernel)
  have v1040447 := @multiply_step 2932031007403 520223 3 1817574829429 835388871041 v520223 (by decide +kernel)
  have v1056767 := @multiply_step 2932031007403 528383 3 2134592167990 1834373138583 v528383 (by decide +kernel)
  have v1062059 := @multiply_step 2932031007403 531029 3 2503308999447 277560285772 v531029 (by decide +kernel)
  have v1398101 := @multiply_step 2932031007403 699050 3 2155891918589 1658851191602 v699050 (by decide +kernel)
  have v1409110 := @square_step 2932031007403 704555 3 2319836216434 1296047009426 v704555 (by decide +kernel)
  have v1597830 := @square_step 2932031007403 798915 3 1749317952800 1454248376292 v798915 (by decide +kernel)
  have v1864135 := @multiply_step 2932031007403 932067 3 2140274625059 2697022189366 v932067 (by decide +kernel)
  have v2080895 := @multiply_step 2932031007403 1040447 3 835388871041 2279131402436 v1040447 (by decide +kernel)
  have v2113534 := @square_step 2932031007403 1056767 3 1834373138583 2624461180322 v1056767 (by decide +kernel)
  have v2124118 := @square_step 2932031007403 1062059 3 277560285772 2653512986017 v1062059 (by decide +kernel)
  have v2796202 := @square_step 2932031007403 1398101 3 1658851191602 2382121195711 v1398101 (by decide +kernel)
  have v2818220 := @square_step 2932031007403 1409110 3 1296047009426 999799506710 v1409110 (by decide +kernel)
  have v3195660 := @square_step 2932031007403 1597830 3 1454248376292 734504946615 v1597830 (by decide +kernel)
  have v3728270 := @square_step 2932031007403 1864135 3 2697022189366 1853439258020 v1864135 (by decide +kernel)
  have v4161790 := @square_step 2932031007403 2080895 3 2279131402436 270582120084 v2080895 (by decide +kernel)
  have v4227069 := @multiply_step 2932031007403 2113534 3 2624461180322 1511212937122 v2113534 (by decide +kernel)
  have v4248236 := @square_step 2932031007403 2124118 3 2653512986017 1178911023497 v2124118 (by decide +kernel)
  have v5592405 := @multiply_step 2932031007403 2796202 3 2382121195711 1601394372874 v2796202 (by decide +kernel)
  have v5636440 := @square_step 2932031007403 2818220 3 999799506710 2528958956545 v2818220 (by decide +kernel)
  have v6391320 := @square_step 2932031007403 3195660 3 734504946615 1130624072436 v3195660 (by decide +kernel)
  have v7456540 := @square_step 2932031007403 3728270 3 1853439258020 1906449185916 v3728270 (by decide +kernel)
  have v8323580 := @square_step 2932031007403 4161790 3 270582120084 125059036465 v4161790 (by decide +kernel)
  have v8454139 := @multiply_step 2932031007403 4227069 3 1511212937122 1757052431947 v4227069 (by decide +kernel)
  have v8496473 := @multiply_step 2932031007403 4248236 3 1178911023497 2332474718009 v4248236 (by decide +kernel)
  have v11184810 := @square_step 2932031007403 5592405 3 1601394372874 65457708555 v5592405 (by decide +kernel)
  have v11272880 := @square_step 2932031007403 5636440 3 2528958956545 1284960799193 v5636440 (by decide +kernel)
  have v12782640 := @square_step 2932031007403 6391320 3 1130624072436 811358206587 v6391320 (by decide +kernel)
  have v14913080 := @square_step 2932031007403 7456540 3 1906449185916 2640704334817 v7456540 (by decide +kernel)
  have v16647160 := @square_step 2932031007403 8323580 3 125059036465 1940618990651 v8323580 (by decide +kernel)
  have v16908279 := @multiply_step 2932031007403 8454139 3 1757052431947 149442547351 v8454139 (by decide +kernel)
  have v16992946 := @square_step 2932031007403 8496473 3 2332474718009 1888335810978 v8496473 (by decide +kernel)
  have v22369621 := @multiply_step 2932031007403 11184810 3 65457708555 1946508582615 v11184810 (by decide +kernel)
  have v22545760 := @square_step 2932031007403 11272880 3 1284960799193 2863708185251 v11272880 (by decide +kernel)
  have v25565281 := @multiply_step 2932031007403 12782640 3 811358206587 2197400127790 v12782640 (by decide +kernel)
  have v29826161 := @multiply_step 2932031007403 14913080 3 2640704334817 2714690850189 v14913080 (by decide +kernel)
  have v33294320 := @square_step 2932031007403 16647160 3 1940618990651 657952052077 v16647160 (by decide +kernel)
  have v33816559 := @multiply_step 2932031007403 16908279 3 149442547351 2768705855752 v16908279 (by decide +kernel)
  have v33985893 := @multiply_step 2932031007403 16992946 3 1888335810978 1942478543275 v16992946 (by decide +kernel)
  have v44739242 := @square_step 2932031007403 22369621 3 1946508582615 2218455466600 v22369621 (by decide +kernel)
  have v45091520 := @square_step 2932031007403 22545760 3 2863708185251 242100915265 v22545760 (by decide +kernel)
  have v51130563 := @multiply_step 2932031007403 25565281 3 2197400127790 2784471998066 v25565281 (by decide +kernel)
  have v59652323 := @multiply_step 2932031007403 29826161 3 2714690850189 2898815005442 v29826161 (by decide +kernel)
  have v66588640 := @square_step 2932031007403 33294320 3 657952052077 1482254691122 v33294320 (by decide +kernel)
  have v67633119 := @multiply_step 2932031007403 33816559 3 2768705855752 1902732430908 v33816559 (by decide +kernel)
  have v67971787 := @multiply_step 2932031007403 33985893 3 1942478543275 2064044657613 v33985893 (by decide +kernel)
  have v89478485 := @multiply_step 2932031007403 44739242 3 2218455466600 2706193178401 v44739242 (by decide +kernel)
  have v90183040 := @square_step 2932031007403 45091520 3 242100915265 2777638058885 v45091520 (by decide +kernel)
  have v102261126 := @square_step 2932031007403 51130563 3 2784471998066 2354873823747 v51130563 (by decide +kernel)
  have v119304647 := @multiply_step 2932031007403 59652323 3 2898815005442 1136042981234 v59652323 (by decide +kernel)
  have v133177280 := @square_step 2932031007403 66588640 3 1482254691122 599416419231 v66588640 (by decide +kernel)
  have v135266239 := @multiply_step 2932031007403 67633119 3 1902732430908 1477710858262 v67633119 (by decide +kernel)
  have v135943574 := @square_step 2932031007403 67971787 3 2064044657613 1616478399591 v67971787 (by decide +kernel)
  have v178956970 := @square_step 2932031007403 89478485 3 2706193178401 430808095712 v89478485 (by decide +kernel)
  have v180366080 := @square_step 2932031007403 90183040 3 2777638058885 1806884954985 v90183040 (by decide +kernel)
  have v204522252 := @square_step 2932031007403 102261126 3 2354873823747 1799165802859 v102261126 (by decide +kernel)
  have v238609294 := @square_step 2932031007403 119304647 3 1136042981234 1531687495557 v119304647 (by decide +kernel)
  have v266354560 := @square_step 2932031007403 133177280 3 599416419231 772478698566 v133177280 (by decide +kernel)
  have v270532479 := @multiply_step 2932031007403 135266239 3 1477710858262 1694662155673 v135266239 (by decide +kernel)
  have v271887148 := @square_step 2932031007403 135943574 3 1616478399591 783110991624 v135943574 (by decide +kernel)
  have v357913941 := @multiply_step 2932031007403 178956970 3 430808095712 2310382452781 v178956970 (by decide +kernel)
  have v360732161 := @multiply_step 2932031007403 180366080 3 1806884954985 2061299430298 v180366080 (by decide +kernel)
  have v409044504 := @square_step 2932031007403 204522252 3 1799165802859 2547314280719 v204522252 (by decide +kernel)
  have v477218588 := @square_step 2932031007403 238609294 3 1531687495557 1258198980830 v238609294 (by decide +kernel)
  have v532709121 := @multiply_step 2932031007403 266354560 3 772478698566 1787387455853 v266354560 (by decide +kernel)
  have v541064958 := @square_step 2932031007403 270532479 3 1694662155673 2145654789947 v270532479 (by decide +kernel)
  have v543774296 := @square_step 2932031007403 271887148 3 783110991624 1189180332572 v271887148 (by decide +kernel)
  have v715827882 := @square_step 2932031007403 357913941 3 2310382452781 1717111556157 v357913941 (by decide +kernel)
  have v721464322 := @square_step 2932031007403 360732161 3 2061299430298 344174109802 v360732161 (by decide +kernel)
  have v818089008 := @square_step 2932031007403 409044504 3 2547314280719 277682177682 v409044504 (by decide +kernel)
  have v954437176 := @square_step 2932031007403 477218588 3 1258198980830 2717569859847 v477218588 (by decide +kernel)
  have v1065418243 := @multiply_step 2932031007403 532709121 3 1787387455853 1380769448477 v532709121 (by decide +kernel)
  have v1087548593 := @multiply_step 2932031007403 543774296 3 1189180332572 2768918601100 v543774296 (by decide +kernel)
  have v1431655765 := @multiply_step 2932031007403 715827882 3 1717111556157 677893263639 v715827882 (by decide +kernel)
  have v1442928645 := @multiply_step 2932031007403 721464322 3 344174109802 56069042178 v721464322 (by decide +kernel)
  have v1636178017 := @multiply_step 2932031007403 818089008 3 277682177682 1739459209822 v818089008 (by decide +kernel)
  have v1908874353 := @multiply_step 2932031007403 954437176 3 2717569859847 1883029375738 v954437176 (by decide +kernel)
  have v2130836487 := @multiply_step 2932031007403 1065418243 3 1380769448477 98188001669 v1065418243 (by decide +kernel)
  have v2175097186 := @square_step 2932031007403 1087548593 3 2768918601100 548242666629 v1087548593 (by decide +kernel)
  have v2863311530 := @square_step 2932031007403 1431655765 3 677893263639 1499961621939 v1431655765 (by decide +kernel)
  have v2885857290 := @square_step 2932031007403 1442928645 3 56069042178 2502460434121 v1442928645 (by decide +kernel)
  have v3272356035 := @multiply_step 2932031007403 1636178017 3 1739459209822 1099879351173 v1636178017 (by decide +kernel)
  have v3817748707 := @multiply_step 2932031007403 1908874353 3 1883029375738 2688619984379 v1908874353 (by decide +kernel)
  have v4261672975 := @multiply_step 2932031007403 2130836487 3 98188001669 1024571176292 v2130836487 (by decide +kernel)
  have v4350194373 := @multiply_step 2932031007403 2175097186 3 548242666629 27470285112 v2175097186 (by decide +kernel)
  have v5726623061 := @multiply_step 2932031007403 2863311530 3 1499961621939 2555538107369 v2863311530 (by decide +kernel)
  have v5771714581 := @multiply_step 2932031007403 2885857290 3 2502460434121 2659613328016 v2885857290 (by decide +kernel)
  have v6544712070 := @square_step 2932031007403 3272356035 3 1099879351173 220163171883 v3272356035 (by decide +kernel)
  have v7635497415 := @multiply_step 2932031007403 3817748707 3 2688619984379 1952141961378 v3817748707 (by decide +kernel)
  have v8523345951 := @multiply_step 2932031007403 4261672975 3 1024571176292 1235769803227 v4261672975 (by decide +kernel)
  have v8700388746 := @square_step 2932031007403 4350194373 3 27470285112 1777987394008 v4350194373 (by decide +kernel)
  have v11453246122 := @square_step 2932031007403 5726623061 3 2555538107369 1082902502533 v5726623061 (by decide +kernel)
  have v11543429163 := @multiply_step 2932031007403 5771714581 3 2659613328016 499305859033 v5771714581 (by decide +kernel)
  have v13089424140 := @square_step 2932031007403 6544712070 3 220163171883 2464603466576 v6544712070 (by decide +kernel)
  have v15270994830 := @square_step 2932031007403 7635497415 3 1952141961378 2020359194376 v7635497415 (by decide +kernel)
  have v17046691903 := @multiply_step 2932031007403 8523345951 3 1235769803227 1333845641638 v8523345951 (by decide +kernel)
  have v22906492245 := @multiply_step 2932031007403 11453246122 3 1082902502533 1287470403201 v11453246122 (by decide +kernel)
  have v23086858326 := @square_step 2932031007403 11543429163 3 499305859033 1610672779439 v11543429163 (by decide +kernel)
  have v26178848280 := @square_step 2932031007403 13089424140 3 2464603466576 2661014008079 v13089424140 (by decide +kernel)
  have v30541989660 := @square_step 2932031007403 15270994830 3 2020359194376 193402123551 v15270994830 (by decide +kernel)
  have v34093383807 := @multiply_step 2932031007403 17046691903 3 1333845641638 2863311530667 v17046691903 (by decide +kernel)
  have v45812984490 := @square_step 2932031007403 22906492245 3 1287470403201 1512431977942 v22906492245 (by decide +kernel)
  have v52357696560 := @square_step 2932031007403 26178848280 3 2661014008079 1471490929220 v26178848280 (by decide +kernel)
  have v61083979320 := @square_step 2932031007403 30541989660 3 193402123551 2528159788265 v30541989660 (by decide +kernel)
  have v68186767614 := @square_step 2932031007403 34093383807 3 2863311530667 2931494136491 v34093383807 (by decide +kernel)
  have v91625968981 := @multiply_step 2932031007403 45812984490 3 1512431977942 1139497543708 v45812984490 (by decide +kernel)
  have v104715393121 := @multiply_step 2932031007403 52357696560 3 1471490929220 1496363183657 v52357696560 (by decide +kernel)
  have v122167958641 := @multiply_step 2932031007403 61083979320 3 2528159788265 2848409537848 v61083979320 (by decide +kernel)
  have v183251937962 := @square_step 2932031007403 91625968981 3 1139497543708 321769766548 v91625968981 (by decide +kernel)
  have v209430786243 := @multiply_step 2932031007403 104715393121 3 1496363183657 1728300962337 v104715393121 (by decide +kernel)
  have v244335917283 := @multiply_step 2932031007403 122167958641 3 2848409537848 1415826714131 v122167958641 (by decide +kernel)
  have v366503875925 := @multiply_step 2932031007403 183251937962 3 321769766548 805311711815 v183251937962 (by decide +kernel)
  have v418861572486 := @square_step 2932031007403 209430786243 3 1728300962337 622869028911 v209430786243 (by decide +kernel)
  have v488671834567 := @multiply_step 2932031007403 244335917283 3 1415826714131 1616581872412 v244335917283 (by decide +kernel)
  have v733007751850 := @square_step 2932031007403 366503875925 3 805311711815 2831653428263 v366503875925 (by decide +kernel)
  have v977343669134 := @square_step 2932031007403 488671834567 3 1616581872412 1616581872411 v488671834567 (by decide +kernel)
  have v1466015503701 := @multiply_step 2932031007403 733007751850 3 2831653428263 2932031007402 v733007751850 (by decide +kernel)
  have v2932031007402 := @square_step 2932031007403 1466015503701 3 2932031007402 1 v1466015503701 (by decide +kernel)
  apply lucas_primality 2932031007403 3 v2932031007402
  intro q hq hd
  have hm : q ∈ (2932031007403-1 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩
  rw [show (2932031007403-1 : ℕ).primeFactors = {2, 3, 7, 43, 127, 337, 5419} by decide +kernel] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (3 : ZMod 2932031007403)^1466015503701≠1
    rw [v1466015503701]; decide
  · change (3 : ZMod 2932031007403)^977343669134≠1
    rw [v977343669134]; decide
  · change (3 : ZMod 2932031007403)^418861572486≠1
    rw [v418861572486]; decide
  · change (3 : ZMod 2932031007403)^68186767614≠1
    rw [v68186767614]; decide
  · change (3 : ZMod 2932031007403)^23086858326≠1
    rw [v23086858326]; decide
  · change (3 : ZMod 2932031007403)^8700388746≠1
    rw [v8700388746]; decide
  · change (3 : ZMod 2932031007403)^541064958≠1
    rw [v541064958]; decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  have v1 : (5 : ZMod 4363953127297)^1=5 := pow_one _
  have v2 := @square_step 4363953127297 1 5 5 25 v1 (by decide +kernel)
  have v3 := @multiply_step 4363953127297 1 5 5 125 v1 (by decide +kernel)
  have v4 := @square_step 4363953127297 2 5 25 625 v2 (by decide +kernel)
  have v5 := @multiply_step 4363953127297 2 5 25 3125 v2 (by decide +kernel)
  have v6 := @square_step 4363953127297 3 5 125 15625 v3 (by decide +kernel)
  have v7 := @multiply_step 4363953127297 3 5 125 78125 v3 (by decide +kernel)
  have v8 := @square_step 4363953127297 4 5 625 390625 v4 (by decide +kernel)
  have v9 := @multiply_step 4363953127297 4 5 625 1953125 v4 (by decide +kernel)
  have v10 := @square_step 4363953127297 5 5 3125 9765625 v5 (by decide +kernel)
  have v11 := @multiply_step 4363953127297 5 5 3125 48828125 v5 (by decide +kernel)
  have v12 := @square_step 4363953127297 6 5 15625 244140625 v6 (by decide +kernel)
  have v15 := @multiply_step 4363953127297 7 5 78125 30517578125 v7 (by decide +kernel)
  have v16 := @square_step 4363953127297 8 5 390625 152587890625 v8 (by decide +kernel)
  have v18 := @square_step 4363953127297 9 5 1953125 3814697265625 v9 (by decide +kernel)
  have v21 := @multiply_step 4363953127297 10 5 9765625 1166267327752 v10 (by decide +kernel)
  have v23 := @multiply_step 4363953127297 11 5 48828125 2972964430018 v11 (by decide +kernel)
  have v24 := @square_step 4363953127297 12 5 244140625 1772962768199 v12 (by decide +kernel)
  have v31 := @multiply_step 4363953127297 15 5 30517578125 844005140095 v15 (by decide +kernel)
  have v32 := @square_step 4363953127297 16 5 152587890625 4220025700475 v16 (by decide +kernel)
  have v36 := @square_step 4363953127297 18 5 3814697265625 1688373909487 v18 (by decide +kernel)
  have v42 := @square_step 4363953127297 21 5 1166267327752 745681224010 v21 (by decide +kernel)
  have v47 := @multiply_step 4363953127297 23 5 2972964430018 4266808181949 v23 (by decide +kernel)
  have v48 := @square_step 4363953127297 24 5 1772962768199 3878228400557 v24 (by decide +kernel)
  have v63 := @multiply_step 4363953127297 31 5 844005140095 1958297399692 v31 (by decide +kernel)
  have v64 := @square_step 4363953127297 32 5 4220025700475 1063580743866 v32 (by decide +kernel)
  have v72 := @square_step 4363953127297 36 5 1688373909487 4162447727256 v36 (by decide +kernel)
  have v84 := @square_step 4363953127297 42 5 745681224010 992415992617 v42 (by decide +kernel)
  have v95 := @multiply_step 4363953127297 47 5 4266808181949 943105189752 v47 (by decide +kernel)
  have v96 := @square_step 4363953127297 48 5 3878228400557 351572821463 v48 (by decide +kernel)
  have v127 := @multiply_step 4363953127297 63 5 1958297399692 2195525111305 v63 (by decide +kernel)
  have v128 := @square_step 4363953127297 64 5 1063580743866 2249719301931 v64 (by decide +kernel)
  have v145 := @multiply_step 4363953127297 72 5 4162447727256 351451739680 v72 (by decide +kernel)
  have v169 := @multiply_step 4363953127297 84 5 992415992617 877702980198 v84 (by decide +kernel)
  have v191 := @multiply_step 4363953127297 95 5 943105189752 3322218040220 v95 (by decide +kernel)
  have v192 := @square_step 4363953127297 96 5 351572821463 3519230819209 v96 (by decide +kernel)
  have v254 := @square_step 4363953127297 127 5 2195525111305 139406000668 v127 (by decide +kernel)
  have v256 := @square_step 4363953127297 128 5 2249719301931 3485150016700 v128 (by decide +kernel)
  have v290 := @square_step 4363953127297 145 5 351451739680 2242189871605 v145 (by decide +kernel)
  have v338 := @square_step 4363953127297 169 5 877702980198 1056984218481 v169 (by decide +kernel)
  have v383 := @multiply_step 4363953127297 191 5 3322218040220 1827068265336 v191 (by decide +kernel)
  have v385 := @multiply_step 4363953127297 192 5 3519230819209 2037175360430 v192 (by decide +kernel)
  have v508 := @square_step 4363953127297 254 5 139406000668 1874321247906 v254 (by decide +kernel)
  have v512 := @square_step 4363953127297 256 5 3485150016700 1911341825654 v256 (by decide +kernel)
  have v580 := @square_step 4363953127297 290 5 2242189871605 1628917751823 v290 (by decide +kernel)
  have v677 := @multiply_step 4363953127297 338 5 1056984218481 3835333756123 v338 (by decide +kernel)
  have v767 := @multiply_step 4363953127297 383 5 1827068265336 759600639051 v383 (by decide +kernel)
  have v771 := @multiply_step 4363953127297 385 5 2037175360430 3443461658799 v385 (by decide +kernel)
  have v1016 := @square_step 4363953127297 508 5 1874321247906 489077624655 v508 (by decide +kernel)
  have v1024 := @square_step 4363953127297 512 5 1911341825654 807124051309 v512 (by decide +kernel)
  have v1161 := @multiply_step 4363953127297 580 5 1628917751823 2923040434627 v580 (by decide +kernel)
  have v1354 := @square_step 4363953127297 677 5 3835333756123 3734847735626 v677 (by decide +kernel)
  have v1535 := @multiply_step 4363953127297 767 5 759600639051 3825310254108 v767 (by decide +kernel)
  have v1543 := @multiply_step 4363953127297 771 5 3443461658799 627693171730 v771 (by decide +kernel)
  have v2032 := @square_step 4363953127297 1016 5 489077624655 826924181964 v1016 (by decide +kernel)
  have v2048 := @square_step 4363953127297 1024 5 807124051309 3311571569522 v1024 (by decide +kernel)
  have v2322 := @square_step 4363953127297 1161 5 2923040434627 3768110170086 v1161 (by decide +kernel)
  have v2709 := @multiply_step 4363953127297 1354 5 3734847735626 1053572483344 v1354 (by decide +kernel)
  have v3071 := @multiply_step 4363953127297 1535 5 3825310254108 565581386242 v1535 (by decide +kernel)
  have v3087 := @multiply_step 4363953127297 1543 5 627693171730 3099570142071 v1543 (by decide +kernel)
  have v4064 := @square_step 4363953127297 2032 5 826924181964 2364077560107 v2032 (by decide +kernel)
  have v4096 := @square_step 4363953127297 2048 5 3311571569522 3931845875747 v2048 (by decide +kernel)
  have v4644 := @square_step 4363953127297 2322 5 3768110170086 1676492489752 v2322 (by decide +kernel)
  have v5418 := @square_step 4363953127297 2709 5 1053572483344 3980623509028 v2709 (by decide +kernel)
  have v6143 := @multiply_step 4363953127297 3071 5 565581386242 783922983136 v3071 (by decide +kernel)
  have v6174 := @square_step 4363953127297 3087 5 3099570142071 1899002087549 v3087 (by decide +kernel)
  have v8128 := @square_step 4363953127297 4064 5 2364077560107 3768746868344 v4064 (by decide +kernel)
  have v8192 := @square_step 4363953127297 4096 5 3931845875747 313387240278 v4096 (by decide +kernel)
  have v9289 := @multiply_step 4363953127297 4644 5 1676492489752 1989695129888 v4644 (by decide +kernel)
  have v10837 := @multiply_step 4363953127297 5418 5 3980623509028 3812207847041 v5418 (by decide +kernel)
  have v12287 := @multiply_step 4363953127297 6143 5 783922983136 1832132742443 v6143 (by decide +kernel)
  have v12349 := @multiply_step 4363953127297 6174 5 1899002087549 720735070013 v6174 (by decide +kernel)
  have v16256 := @square_step 4363953127297 8128 5 3768746868344 4195734492646 v8128 (by decide +kernel)
  have v16385 := @multiply_step 4363953127297 8192 5 313387240278 4320816923928 v8192 (by decide +kernel)
  have v18579 := @multiply_step 4363953127297 9289 5 1989695129888 1596627390172 v9289 (by decide +kernel)
  have v21675 := @multiply_step 4363953127297 10837 5 3812207847041 2759059282782 v10837 (by decide +kernel)
  have v24575 := @multiply_step 4363953127297 12287 5 1832132742443 2110443245339 v12287 (by decide +kernel)
  have v24699 := @multiply_step 4363953127297 12349 5 720735070013 1276222262268 v12349 (by decide +kernel)
  have v32513 := @multiply_step 4363953127297 16256 5 4195734492646 2520635061467 v16256 (by decide +kernel)
  have v32770 := @square_step 4363953127297 16385 5 4320816923928 1245894579482 v16385 (by decide +kernel)
  have v37158 := @square_step 4363953127297 18579 5 1596627390172 3591397524062 v18579 (by decide +kernel)
  have v43351 := @multiply_step 4363953127297 21675 5 2759059282782 443010241917 v21675 (by decide +kernel)
  have v49151 := @multiply_step 4363953127297 24575 5 2110443245339 3956272340270 v24575 (by decide +kernel)
  have v49398 := @square_step 4363953127297 24699 5 1276222262268 3320701765811 v24699 (by decide +kernel)
  have v65027 := @multiply_step 4363953127297 32513 5 2520635061467 1866391802600 v32513 (by decide +kernel)
  have v65540 := @square_step 4363953127297 32770 5 1245894579482 530582766429 v32770 (by decide +kernel)
  have v74317 := @multiply_step 4363953127297 37158 5 3591397524062 266714804608 v37158 (by decide +kernel)
  have v86703 := @multiply_step 4363953127297 43351 5 443010241917 498775250261 v43351 (by decide +kernel)
  have v98303 := @multiply_step 4363953127297 49151 5 3956272340270 2521433931501 v49151 (by decide +kernel)
  have v98796 := @square_step 4363953127297 49398 5 3320701765811 2409880407260 v49398 (by decide +kernel)
  have v130055 := @multiply_step 4363953127297 65027 5 1866391802600 2005115906510 v65027 (by decide +kernel)
  have v131080 := @square_step 4363953127297 65540 5 530582766429 659992111723 v65540 (by decide +kernel)
  have v148635 := @multiply_step 4363953127297 74317 5 266714804608 1405639200672 v74317 (by decide +kernel)
  have v173407 := @multiply_step 4363953127297 86703 5 498775250261 187691124648 v86703 (by decide +kernel)
  have v196607 := @multiply_step 4363953127297 98303 5 2521433931501 3682510470853 v98303 (by decide +kernel)
  have v197592 := @square_step 4363953127297 98796 5 2409880407260 1911538974557 v98796 (by decide +kernel)
  have v260111 := @multiply_step 4363953127297 130055 5 2005115906510 2184447944608 v130055 (by decide +kernel)
  have v262160 := @square_step 4363953127297 131080 5 659992111723 4306123004364 v131080 (by decide +kernel)
  have v297270 := @square_step 4363953127297 148635 5 1405639200672 3328170008153 v148635 (by decide +kernel)
  have v346815 := @multiply_step 4363953127297 173407 5 187691124648 4265109148645 v173407 (by decide +kernel)
  have v393215 := @multiply_step 4363953127297 196607 5 3682510470853 2435620396017 v196607 (by decide +kernel)
  have v395184 := @square_step 4363953127297 197592 5 1911538974557 729140738101 v197592 (by decide +kernel)
  have v520223 := @multiply_step 4363953127297 260111 5 2184447944608 1455567562652 v260111 (by decide +kernel)
  have v524320 := @square_step 4363953127297 262160 5 4306123004364 2423863802739 v262160 (by decide +kernel)
  have v594541 := @multiply_step 4363953127297 297270 5 3328170008153 3075734584419 v297270 (by decide +kernel)
  have v693631 := @multiply_step 4363953127297 346815 5 4265109148645 2864991046464 v346815 (by decide +kernel)
  have v786431 := @multiply_step 4363953127297 393215 5 2435620396017 1940242295629 v393215 (by decide +kernel)
  have v790369 := @multiply_step 4363953127297 395184 5 729140738101 496154196552 v395184 (by decide +kernel)
  have v1040447 := @multiply_step 4363953127297 520223 5 1455567562652 2547686088299 v520223 (by decide +kernel)
  have v1048640 := @square_step 4363953127297 524320 5 2423863802739 2743538160007 v524320 (by decide +kernel)
  have v1189082 := @square_step 4363953127297 594541 5 3075734584419 2428980256524 v594541 (by decide +kernel)
  have v1387263 := @multiply_step 4363953127297 693631 5 2864991046464 2677632361672 v693631 (by decide +kernel)
  have v1572863 := @multiply_step 4363953127297 786431 5 1940242295629 3230152293558 v786431 (by decide +kernel)
  have v1580739 := @multiply_step 4363953127297 790369 5 496154196552 3425659649450 v790369 (by decide +kernel)
  have v2080895 := @multiply_step 4363953127297 1040447 5 2547686088299 119266992970 v1040447 (by decide +kernel)
  have v2097280 := @square_step 4363953127297 1048640 5 2743538160007 2957030177487 v1048640 (by decide +kernel)
  have v2378165 := @multiply_step 4363953127297 1189082 5 2428980256524 3073627647423 v1189082 (by decide +kernel)
  have v2774526 := @square_step 4363953127297 1387263 5 2677632361672 2049668175389 v1387263 (by decide +kernel)
  have v3145726 := @square_step 4363953127297 1572863 5 3230152293558 2320749809780 v1572863 (by decide +kernel)
  have v3161478 := @square_step 4363953127297 1580739 5 3425659649450 2714571290506 v1580739 (by decide +kernel)
  have v4161790 := @square_step 4363953127297 2080895 5 119266992970 3151325794478 v2080895 (by decide +kernel)
  have v4194560 := @square_step 4363953127297 2097280 5 2957030177487 263618571352 v2097280 (by decide +kernel)
  have v4756331 := @multiply_step 4363953127297 2378165 5 3073627647423 122054518440 v2378165 (by decide +kernel)
  have v5549053 := @multiply_step 4363953127297 2774526 5 2049668175389 4162941069336 v2774526 (by decide +kernel)
  have v6291453 := @multiply_step 4363953127297 3145726 5 2320749809780 2504288862938 v3145726 (by decide +kernel)
  have v6322956 := @square_step 4363953127297 3161478 5 2714571290506 3969631142358 v3161478 (by decide +kernel)
  have v8323580 := @square_step 4363953127297 4161790 5 3151325794478 1584680264225 v4161790 (by decide +kernel)
  have v8389120 := @square_step 4363953127297 4194560 5 263618571352 742047995720 v4194560 (by decide +kernel)
  have v9512662 := @square_step 4363953127297 4756331 5 122054518440 3255599095987 v4756331 (by decide +kernel)
  have v11098106 := @square_step 4363953127297 5549053 5 4162941069336 2587903865459 v5549053 (by decide +kernel)
  have v12582906 := @square_step 4363953127297 6291453 5 2504288862938 3322457250346 v6291453 (by decide +kernel)
  have v12645913 := @multiply_step 4363953127297 6322956 5 3969631142358 417948073426 v6322956 (by decide +kernel)
  have v16647160 := @square_step 4363953127297 8323580 5 1584680264225 1033490628182 v8323580 (by decide +kernel)
  have v16778240 := @square_step 4363953127297 8389120 5 742047995720 746322333883 v8389120 (by decide +kernel)
  have v19025325 := @multiply_step 4363953127297 9512662 5 3255599095987 2235386463451 v9512662 (by decide +kernel)
  have v22196213 := @multiply_step 4363953127297 11098106 5 2587903865459 1476398425419 v11098106 (by decide +kernel)
  have v25165812 := @square_step 4363953127297 12582906 5 3322457250346 1423961570092 v12582906 (by decide +kernel)
  have v25291827 := @multiply_step 4363953127297 12645913 5 417948073426 4298395348793 v12645913 (by decide +kernel)
  have v33294320 := @square_step 4363953127297 16647160 5 1033490628182 2700347877018 v16647160 (by decide +kernel)
  have v33556480 := @square_step 4363953127297 16778240 5 746322333883 1204232939892 v16778240 (by decide +kernel)
  have v38050651 := @multiply_step 4363953127297 19025325 5 2235386463451 3112193587133 v19025325 (by decide +kernel)
  have v44392426 := @square_step 4363953127297 22196213 5 1476398425419 2096054762472 v22196213 (by decide +kernel)
  have v50331624 := @square_step 4363953127297 25165812 5 1423961570092 86813799467 v25165812 (by decide +kernel)
  have v50583655 := @multiply_step 4363953127297 25291827 5 4298395348793 2580930283237 v25291827 (by decide +kernel)
  have v66588640 := @square_step 4363953127297 33294320 5 2700347877018 1085773980323 v33294320 (by decide +kernel)
  have v67112960 := @square_step 4363953127297 33556480 5 1204232939892 3711000464455 v33556480 (by decide +kernel)
  have v76101303 := @multiply_step 4363953127297 38050651 5 3112193587133 3301779317668 v38050651 (by decide +kernel)
  have v88784853 := @multiply_step 4363953127297 44392426 5 2096054762472 3354844551936 v44392426 (by decide +kernel)
  have v100663248 := @square_step 4363953127297 50331624 5 86813799467 3523539408782 v50331624 (by decide +kernel)
  have v101167311 := @multiply_step 4363953127297 50583655 5 2580930283237 1582016979500 v50583655 (by decide +kernel)
  have v133177280 := @square_step 4363953127297 66588640 5 1085773980323 4144325142182 v66588640 (by decide +kernel)
  have v134225920 := @square_step 4363953127297 67112960 5 3711000464455 2395563835084 v67112960 (by decide +kernel)
  have v152202606 := @square_step 4363953127297 76101303 5 3301779317668 1392575148125 v76101303 (by decide +kernel)
  have v177569707 := @multiply_step 4363953127297 88784853 5 3354844551936 2300071082306 v88784853 (by decide +kernel)
  have v201326496 := @square_step 4363953127297 100663248 5 3523539408782 998421392326 v100663248 (by decide +kernel)
  have v202334622 := @square_step 4363953127297 101167311 5 1582016979500 1699362089657 v101167311 (by decide +kernel)
  have v266354560 := @square_step 4363953127297 133177280 5 4144325142182 2775334248616 v133177280 (by decide +kernel)
  have v268451841 := @multiply_step 4363953127297 134225920 5 2395563835084 3428537307644 v134225920 (by decide +kernel)
  have v304405212 := @square_step 4363953127297 152202606 5 1392575148125 1006940233194 v152202606 (by decide +kernel)
  have v355139414 := @square_step 4363953127297 177569707 5 2300071082306 1898674790609 v177569707 (by decide +kernel)
  have v402652992 := @square_step 4363953127297 201326496 5 998421392326 420706472454 v201326496 (by decide +kernel)
  have v404669244 := @square_step 4363953127297 202334622 5 1699362089657 1684963516990 v202334622 (by decide +kernel)
  have v532709121 := @multiply_step 4363953127297 266354560 5 2775334248616 3023011670797 v266354560 (by decide +kernel)
  have v536903682 := @square_step 4363953127297 268451841 5 3428537307644 937918195727 v268451841 (by decide +kernel)
  have v608810425 := @multiply_step 4363953127297 304405212 5 1006940233194 3159633734314 v304405212 (by decide +kernel)
  have v710278829 := @multiply_step 4363953127297 355139414 5 1898674790609 414866735280 v355139414 (by decide +kernel)
  have v805305984 := @square_step 4363953127297 402652992 5 420706472454 603965658536 v402652992 (by decide +kernel)
  have v809338488 := @square_step 4363953127297 404669244 5 1684963516990 954053880899 v404669244 (by decide +kernel)
  have v1065418243 := @multiply_step 4363953127297 532709121 5 3023011670797 3428042836124 v532709121 (by decide +kernel)
  have v1073807364 := @square_step 4363953127297 536903682 5 937918195727 2458991823036 v536903682 (by decide +kernel)
  have v1217620850 := @square_step 4363953127297 608810425 5 3159633734314 1834625244511 v608810425 (by decide +kernel)
  have v1420557658 := @square_step 4363953127297 710278829 5 414866735280 454568904177 v710278829 (by decide +kernel)
  have v1618676976 := @square_step 4363953127297 809338488 5 954053880899 833496114978 v809338488 (by decide +kernel)
  have v2130836487 := @multiply_step 4363953127297 1065418243 5 3428042836124 2626564214046 v1065418243 (by decide +kernel)
  have v2147614728 := @square_step 4363953127297 1073807364 5 2458991823036 3944934034967 v1073807364 (by decide +kernel)
  have v2435241700 := @square_step 4363953127297 1217620850 5 1834625244511 798400568117 v1217620850 (by decide +kernel)
  have v2841115317 := @multiply_step 4363953127297 1420557658 5 454568904177 3962167919096 v1420557658 (by decide +kernel)
  have v3237353952 := @square_step 4363953127297 1618676976 5 833496114978 3531108094582 v1618676976 (by decide +kernel)
  have v4261672975 := @multiply_step 4363953127297 2130836487 5 2626564214046 4280692846693 v2130836487 (by decide +kernel)
  have v4295229456 := @square_step 4363953127297 2147614728 5 3944934034967 3640756768271 v2147614728 (by decide +kernel)
  have v4870483401 := @multiply_step 4363953127297 2435241700 5 798400568117 1196061947348 v2435241700 (by decide +kernel)
  have v5682230634 := @square_step 4363953127297 2841115317 5 3962167919096 2736293950417 v2841115317 (by decide +kernel)
  have v6474707904 := @square_step 4363953127297 3237353952 5 3531108094582 612628556215 v3237353952 (by decide +kernel)
  have v8523345951 := @multiply_step 4363953127297 4261672975 5 4280692846693 1174128302964 v4261672975 (by decide +kernel)
  have v8590458912 := @square_step 4363953127297 4295229456 5 3640756768271 2311272302403 v4295229456 (by decide +kernel)
  have v9740966802 := @square_step 4363953127297 4870483401 5 1196061947348 1578763378593 v4870483401 (by decide +kernel)
  have v11364461269 := @multiply_step 4363953127297 5682230634 5 2736293950417 1459967165414 v5682230634 (by decide +kernel)
  have v12949415808 := @square_step 4363953127297 6474707904 5 612628556215 551396850060 v6474707904 (by decide +kernel)
  have v17046691903 := @multiply_step 4363953127297 8523345951 5 1174128302964 2462427765907 v8523345951 (by decide +kernel)
  have v17180917824 := @square_step 4363953127297 8590458912 5 2311272302403 1731459644585 v8590458912 (by decide +kernel)
  have v19481933604 := @square_step 4363953127297 9740966802 5 1578763378593 1658289185491 v9740966802 (by decide +kernel)
  have v22728922538 := @square_step 4363953127297 11364461269 5 1459967165414 422450539431 v11364461269 (by decide +kernel)
  have v34093383807 := @multiply_step 4363953127297 17046691903 5 2462427765907 995557270119 v17046691903 (by decide +kernel)
  have v34361835648 := @square_step 4363953127297 17180917824 5 1731459644585 741582913463 v17180917824 (by decide +kernel)
  have v38963867208 := @square_step 4363953127297 19481933604 5 1658289185491 945787320371 v19481933604 (by decide +kernel)
  have v45457845076 := @square_step 4363953127297 22728922538 5 422450539431 3716195057277 v22728922538 (by decide +kernel)
  have v68186767614 := @square_step 4363953127297 34093383807 5 995557270119 53508943621 v34093383807 (by decide +kernel)
  have v77927734416 := @square_step 4363953127297 38963867208 5 945787320371 1460665412859 v38963867208 (by decide +kernel)
  have v90915690152 := @square_step 4363953127297 45457845076 5 3716195057277 1264195635437 v45457845076 (by decide +kernel)
  have v136373535228 := @square_step 4363953127297 68186767614 5 53508943621 1534676358502 v68186767614 (by decide +kernel)
  have v155855468832 := @square_step 4363953127297 77927734416 5 1460665412859 2229077693358 v77927734416 (by decide +kernel)
  have v181831380304 := @square_step 4363953127297 90915690152 5 1264195635437 744416194622 v90915690152 (by decide +kernel)
  have v272747070456 := @square_step 4363953127297 136373535228 5 1534676358502 3795704549699 v136373535228 (by decide +kernel)
  have v311710937664 := @square_step 4363953127297 155855468832 5 2229077693358 4329859743490 v155855468832 (by decide +kernel)
  have v363662760608 := @square_step 4363953127297 181831380304 5 744416194622 4227643445162 v181831380304 (by decide +kernel)
  have v545494140912 := @square_step 4363953127297 272747070456 5 3795704549699 3987160866837 v272747070456 (by decide +kernel)
  have v623421875328 := @square_step 4363953127297 311710937664 5 4329859743490 4329593388929 v311710937664 (by decide +kernel)
  have v727325521216 := @square_step 4363953127297 363662760608 5 4227643445162 3735730723198 v363662760608 (by decide +kernel)
  have v1090988281824 := @square_step 4363953127297 545494140912 5 3987160866837 2704735908613 v545494140912 (by decide +kernel)
  have v1454651042432 := @square_step 4363953127297 727325521216 5 3735730723198 3735730723197 v727325521216 (by decide +kernel)
  have v2181976563648 := @square_step 4363953127297 1090988281824 5 2704735908613 4363953127296 v1090988281824 (by decide +kernel)
  have v4363953127296 := @square_step 4363953127297 2181976563648 5 4363953127296 1 v2181976563648 (by decide +kernel)
  apply lucas_primality 4363953127297 5 v4363953127296
  intro q hq hd
  have hm : q ∈ (4363953127297-1 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩
  rw [show (4363953127297-1 : ℕ).primeFactors = {2, 3, 7, 127, 337, 5419} by decide +kernel] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (5 : ZMod 4363953127297)^2181976563648≠1
    rw [v2181976563648]; decide
  · change (5 : ZMod 4363953127297)^1454651042432≠1
    rw [v1454651042432]; decide
  · change (5 : ZMod 4363953127297)^623421875328≠1
    rw [v623421875328]; decide
  · change (5 : ZMod 4363953127297)^34361835648≠1
    rw [v34361835648]; decide
  · change (5 : ZMod 4363953127297)^12949415808≠1
    rw [v12949415808]; decide
  · change (5 : ZMod 4363953127297)^805305984≠1
    rw [v805305984]; decide

end SimpleThreeLayers

namespace SimpleThreeLayers

variable {n : ℕ} {S : Finset ℕ}
variable (h : Erdos1052.IsUnitaryPerfect n ∧
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q%3 ≠ 2) ∧
    padicValNat 2 n % 6 = 1 ∧ 5 ∈ S ∧ S.card = 2)
include h

private theorem exclude_49 : ¬ 49 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_4363953127297 prime_43
    (hit_next h prime_4363953127297 (by decide) prime_829 (by decide) (by decide) (hit_next h prime_829 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide))))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_91 : ¬ 91 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_224771 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_97 : ¬ 97 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_971 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_133 : ¬ 133 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_4523 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_169 : ¬ 169 ∣ padicValNat 2 n := by
  exact block_obstruction h (u:=4929910764223610387) (v:=(2^169+1)/(3*4929910764223610387))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_181 : ¬ 181 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_1811 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_193 : ¬ 193 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_6563 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_211 : ¬ 211 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_4643 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_217 : ¬ 217 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_715827883 prime_43
    (hit_next h prime_715827883 (by decide) prime_59 (by decide) (by decide) (hit_stop h prime_59 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_241 : ¬ 241 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_2411 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_247 : ¬ 247 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_174763 prime_2731
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_259 : ¬ 259 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_25781083 prime_43
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_283 : ¬ 283 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_62827 prime_1699
    (hit_next h prime_62827 (by decide) prime_113 (by decide) (by decide) (hit_stop h prime_113 (by decide) (by decide)))
    (hit_next h prime_1699 (by decide) prime_17 (by decide) (by decide) (hit_stop h prime_17 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_301 : ¬ 301 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2932031007403 prime_43
    (hit_next h prime_2932031007403 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_331 : ¬ 331 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_5297 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_337 : ¬ 337 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_21569 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_397 : ¬ 397 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_13499 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_403 : ¬ 403 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_6449 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_421 : ¬ 421 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_4211 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_481 : ¬ 481 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_25781083 prime_2731
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_499 : ¬ 499 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_163673 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_541 : ¬ 541 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_86561 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_559 : ¬ 559 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2932031007403 prime_2731
    (hit_next h prime_2932031007403 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide)))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_571 : ¬ 571 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_9137 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_577 : ¬ 577 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_75011 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_589 : ¬ 589 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_95419 prime_174763
    (hit_next h prime_95419 (by decide) prime_367 (by decide) (by decide) (hit_next h prime_367 (by decide) prime_23 (by decide) (by decide) (hit_stop h prime_23 (by decide) (by decide))))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_607 : ¬ 607 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_115331 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_703 : ¬ 703 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_25781083 prime_174763
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_727 : ¬ 727 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_11633 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_787 : ¬ 787 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_942827 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_793 : ¬ 793 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_50753 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_817 : ¬ 817 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2932031007403 prime_174763
    (hit_next h prime_2932031007403 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide)))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_877 : ¬ 877 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_29819 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_883 : ¬ 883 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_294923 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_937 : ¬ 937 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_1431737 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_949 : ¬ 949 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1753 prime_2731
    (hit_next h prime_1753 (by decide) prime_877 (by decide) (by decide) (hit_next h prime_877 (by decide) prime_439 (by decide) (by decide) (hit_next h prime_439 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_961 : ¬ 961 ∣ padicValNat 2 n := by
  exact block_obstruction h (u:=845740940776943899258211) (v:=(2^961+1)/(3*845740940776943899258211))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_973 : ¬ 973 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_15569 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_997 : ¬ 997 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_614153 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1021 : ¬ 1021 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_10211 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1027 : ¬ 1027 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_16433 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1093 : ¬ 1093 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_306041 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1099 : ¬ 1099 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_15073 prime_43
    (hit_next h prime_15073 (by decide) prime_7537 (by decide) (by decide) (hit_next h prime_7537 (by decide) prime_3769 (by decide) (by decide) (hit_next h prime_3769 (by decide) prime_29 (by decide) (by decide) (hit_stop h prime_29 (by decide) (by decide)))))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1141 : ¬ 1141 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_18257 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1147 : ¬ 1147 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_715827883 prime_25781083
    (hit_next h prime_715827883 (by decide) prime_59 (by decide) (by decide) (hit_stop h prime_59 (by decide) (by decide)))
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1171 : ¬ 1171 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_25763 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1237 : ¬ 1237 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_19793 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1249 : ¬ 1249 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_42467 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1273 : ¬ 1273 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_1326467 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1291 : ¬ 1291 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_28403 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1333 : ¬ 1333 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2932031007403 prime_715827883
    (hit_next h prime_2932031007403 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide)))
    (hit_next h prime_715827883 (by decide) prime_59 (by decide) (by decide) (hit_stop h prime_59 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1369 : ¬ 1369 ∣ padicValNat 2 n := by
  exact block_obstruction h (u:=547313788615883) (v:=(2^1369+1)/(3*547313788615883))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1387 : ¬ 1387 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1753 prime_174763
    (hit_next h prime_1753 (by decide) prime_877 (by decide) (by decide) (hit_next h prime_877 (by decide) prime_439 (by decide) (by decide) (hit_next h prime_439 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1393 : ¬ 1393 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_256313 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1561 : ¬ 1561 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_502643 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1579 : ¬ 1579 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_34739 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1591 : ¬ 1591 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2932031007403 prime_25781083
    (hit_next h prime_2932031007403 (by decide) prime_83 (by decide) (by decide) (hit_stop h prime_83 (by decide) (by decide)))
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1603 : ¬ 1603 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_48091 prime_43
    (hit_next h prime_48091 (by decide) prime_1093 (by decide) (by decide) (hit_next h prime_1093 (by decide) prime_547 (by decide) (by decide) (hit_next h prime_547 (by decide) prime_137 (by decide) (by decide) (hit_stop h prime_137 (by decide) (by decide)))))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1609 : ¬ 1609 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_16091 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1669 : ¬ 1669 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_16691 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1699 : ¬ 1699 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_118931 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1789 : ¬ 1789 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_318443 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1849 : ¬ 1849 ∣ padicValNat 2 n := by
  exact block_obstruction h (u:=38048723) (v:=(2^1849+1)/(3*38048723))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_1897 : ¬ 1897 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_34147 prime_43
    (hit_next h prime_34147 (by decide) prime_8537 (by decide) (by decide) (hit_stop h prime_8537 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_1939 : ¬ 1939 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_325753 prime_43
    (hit_next h prime_325753 (by decide) prime_17 (by decide) (by decide) (hit_stop h prime_17 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_2041 : ¬ 2041 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_20411 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2077 : ¬ 2077 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_132929 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2191 : ¬ 2191 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_153371 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2251 : ¬ 2251 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_36017 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2257 : ¬ 2257 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_22571 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2263 : ¬ 2263 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1753 prime_715827883
    (hit_next h prime_1753 (by decide) prime_877 (by decide) (by decide) (hit_next h prime_877 (by decide) prime_439 (by decide) (by decide) (hit_next h prime_439 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))))
    (hit_next h prime_715827883 (by decide) prime_59 (by decide) (by decide) (hit_stop h prime_59 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_2281 : ¬ 2281 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_22811 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2377 : ¬ 2377 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_137867 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2449 : ¬ 2449 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_97961 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2569 : ¬ 2569 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2203 prime_43
    (hit_next h prime_2203 (by decide) prime_29 (by decide) (by decide) (hit_stop h prime_29 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_2611 : ¬ 2611 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_60427 prime_43
    (hit_next h prime_60427 (by decide) prime_15107 (by decide) (by decide) (hit_stop h prime_15107 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_2623 : ¬ 2623 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_167873 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2689 : ¬ 2689 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_26891 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2701 : ¬ 2701 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_675251 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2707 : ¬ 2707 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_43313 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2719 : ¬ 2719 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_174017 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2767 : ¬ 2767 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_44273 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_2869 : ¬ 2869 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1015627 prime_174763
    (hit_next h prime_1015627 (by decide) prime_253907 (by decide) (by decide) (hit_stop h prime_253907 (by decide) (by decide)))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_2983 : ¬ 2983 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_15073 prime_174763
    (hit_next h prime_15073 (by decide) prime_7537 (by decide) (by decide) (hit_next h prime_7537 (by decide) prime_3769 (by decide) (by decide) (hit_next h prime_3769 (by decide) prime_29 (by decide) (by decide) (hit_stop h prime_29 (by decide) (by decide)))))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_3037 : ¬ 3037 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_48593 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3097 : ¬ 3097 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1319323 prime_174763
    (hit_next h prime_1319323 (by decide) prime_227 (by decide) (by decide) (hit_stop h prime_227 (by decide) (by decide)))
    (hit_next h prime_174763 (by decide) prime_43691 (by decide) (by decide) (hit_stop h prime_43691 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_3121 : ¬ 3121 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_181019 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3139 : ¬ 3139 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1753 prime_244843
    (hit_next h prime_1753 (by decide) prime_877 (by decide) (by decide) (hit_next h prime_877 (by decide) prime_439 (by decide) (by decide) (hit_next h prime_439 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))))
    (hit_next h prime_244843 (by decide) prime_61211 (by decide) (by decide) (hit_stop h prime_61211 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_3187 : ¬ 3187 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_605531 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3253 : ¬ 3253 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_130121 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3307 : ¬ 3307 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_152123 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3361 : ¬ 3361 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_53777 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3457 : ¬ 3457 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_55313 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3523 : ¬ 3523 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2731 prime_1627
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (hit_next h prime_1627 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_3691 : ¬ 3691 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_524123 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3727 : ¬ 3727 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_797579 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3769 : ¬ 3769 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_37691 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3781 : ¬ 3781 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_37811 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3811 : ¬ 3811 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_152441 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_3967 : ¬ 3967 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_277691 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4051 : ¬ 4051 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_64817 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4111 : ¬ 4111 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_1274411 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4201 : ¬ 4201 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_67217 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4327 : ¬ 4327 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_173081 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4357 : ¬ 4357 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_174281 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4453 : ¬ 4453 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_71249 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4489 : ¬ 4489 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_260363 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4513 : ¬ 4513 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_153443 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4537 : ¬ 4537 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_81667 prime_2731
    (hit_next h prime_81667 (by decide) prime_17 (by decide) (by decide) (hit_stop h prime_17 (by decide) (by decide)))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4627 : ¬ 4627 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_111049 prime_43
    (hit_next h prime_111049 (by decide) prime_2221 (by decide) (by decide) (hit_next h prime_2221 (by decide) prime_101 (by decide) (by decide) (hit_stop h prime_101 (by decide) (by decide))))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4657 : ¬ 4657 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_298049 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4663 : ¬ 4663 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_74609 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4699 : ¬ 4699 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_25781083 prime_479299
    (hit_next h prime_25781083 (by decide) prime_920753 (by decide) (by decide) (hit_stop h prime_920753 (by decide) (by decide)))
    (hit_next h prime_479299 (by decide) prime_4793 (by decide) (by decide) (hit_stop h prime_4793 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4729 : ¬ 4729 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_539107 prime_113497
    (hit_next h prime_539107 (by decide) prime_134777 (by decide) (by decide) (hit_stop h prime_134777 (by decide) (by decide)))
    (hit_next h prime_113497 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4771 : ¬ 4771 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_2731 prime_2203
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (hit_next h prime_2203 (by decide) prime_29 (by decide) (by decide) (hit_stop h prime_29 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4783 : ¬ 4783 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_105227 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4813 : ¬ 4813 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_48131 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4849 : ¬ 4849 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_60427 prime_2731
    (hit_next h prime_60427 (by decide) prime_15107 (by decide) (by decide) (hit_stop h prime_15107 (by decide) (by decide)))
    (hit_next h prime_2731 (by decide) prime_683 (by decide) (by decide) (hit_stop h prime_683 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4867 : ¬ 4867 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_15073 prime_262819
    (hit_next h prime_15073 (by decide) prime_7537 (by decide) (by decide) (hit_next h prime_7537 (by decide) prime_3769 (by decide) (by decide) (hit_next h prime_3769 (by decide) prime_29 (by decide) (by decide) (hit_stop h prime_29 (by decide) (by decide)))))
    (hit_next h prime_262819 (by decide) prime_17 (by decide) (by decide) (hit_stop h prime_17 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4891 : ¬ 4891 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_1753 prime_29347
    (hit_next h prime_1753 (by decide) prime_877 (by decide) (by decide) (hit_next h prime_877 (by decide) prime_439 (by decide) (by decide) (hit_next h prime_439 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))))
    (hit_next h prime_29347 (by decide) prime_23 (by decide) (by decide) (hit_stop h prime_23 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_4933 : ¬ 4933 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_404507 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4957 : ¬ 4957 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_198281 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_4963 : ¬ 4963 ∣ padicValNat 2 n := by
  exact disjoint_obstruction h prime_340321 prime_43
    (hit_next h prime_340321 (by decide) prime_263 (by decide) (by decide) (hit_stop h prime_263 (by decide) (by decide)))
    (hit_next h prime_43 (by decide) prime_11 (by decide) (by decide) (hit_stop h prime_11 (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem exclude_5011 : ¬ 5011 ∣ padicValNat 2 n := by
  exact single_obstruction h (by decide) prime_230507 (by decide) (by decide +kernel) (by decide +kernel)

private theorem exclude_6859 : ¬ 6859 ∣ padicValNat 2 n := by
  exact block_obstruction h (u:=609565115141243) (v:=(2^6859+1)/(3*609565115141243))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

private theorem excludes_block_1 : ∀ d ∈ [49, 91, 97, 133, 169, 181, 193, 211, 217, 241, 247, 259], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_49 h
  · exact exclude_91 h
  · exact exclude_97 h
  · exact exclude_133 h
  · exact exclude_169 h
  · exact exclude_181 h
  · exact exclude_193 h
  · exact exclude_211 h
  · exact exclude_217 h
  · exact exclude_241 h
  · exact exclude_247 h
  · exact exclude_259 h

private theorem excludes_block_2 : ∀ d ∈ [283, 301, 331, 337, 397, 403, 421, 481, 499, 541, 559, 571], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_283 h
  · exact exclude_301 h
  · exact exclude_331 h
  · exact exclude_337 h
  · exact exclude_397 h
  · exact exclude_403 h
  · exact exclude_421 h
  · exact exclude_481 h
  · exact exclude_499 h
  · exact exclude_541 h
  · exact exclude_559 h
  · exact exclude_571 h

private theorem excludes_block_3 : ∀ d ∈ [577, 589, 607, 703, 727, 787, 793, 817, 877, 883, 937, 949], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_577 h
  · exact exclude_589 h
  · exact exclude_607 h
  · exact exclude_703 h
  · exact exclude_727 h
  · exact exclude_787 h
  · exact exclude_793 h
  · exact exclude_817 h
  · exact exclude_877 h
  · exact exclude_883 h
  · exact exclude_937 h
  · exact exclude_949 h

private theorem excludes_block_4 : ∀ d ∈ [961, 973, 997, 1021, 1027, 1093, 1099, 1141, 1147, 1171, 1237, 1249], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_961 h
  · exact exclude_973 h
  · exact exclude_997 h
  · exact exclude_1021 h
  · exact exclude_1027 h
  · exact exclude_1093 h
  · exact exclude_1099 h
  · exact exclude_1141 h
  · exact exclude_1147 h
  · exact exclude_1171 h
  · exact exclude_1237 h
  · exact exclude_1249 h

private theorem excludes_block_5 : ∀ d ∈ [1273, 1291, 1333, 1369, 1387, 1393, 1561, 1579, 1591, 1603, 1609, 1669], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_1273 h
  · exact exclude_1291 h
  · exact exclude_1333 h
  · exact exclude_1369 h
  · exact exclude_1387 h
  · exact exclude_1393 h
  · exact exclude_1561 h
  · exact exclude_1579 h
  · exact exclude_1591 h
  · exact exclude_1603 h
  · exact exclude_1609 h
  · exact exclude_1669 h

private theorem excludes_block_6 : ∀ d ∈ [1699, 1789, 1849, 1897, 1939, 2041, 2077, 2191, 2251, 2257, 2263, 2281], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_1699 h
  · exact exclude_1789 h
  · exact exclude_1849 h
  · exact exclude_1897 h
  · exact exclude_1939 h
  · exact exclude_2041 h
  · exact exclude_2077 h
  · exact exclude_2191 h
  · exact exclude_2251 h
  · exact exclude_2257 h
  · exact exclude_2263 h
  · exact exclude_2281 h

private theorem excludes_block_7 : ∀ d ∈ [2377, 2449, 2569, 2611, 2623, 2689, 2701, 2707, 2719, 2767, 2869, 2983], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_2377 h
  · exact exclude_2449 h
  · exact exclude_2569 h
  · exact exclude_2611 h
  · exact exclude_2623 h
  · exact exclude_2689 h
  · exact exclude_2701 h
  · exact exclude_2707 h
  · exact exclude_2719 h
  · exact exclude_2767 h
  · exact exclude_2869 h
  · exact exclude_2983 h

private theorem excludes_block_8 : ∀ d ∈ [3037, 3097, 3121, 3139, 3187, 3253, 3307, 3361, 3457, 3523, 3691, 3727], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_3037 h
  · exact exclude_3097 h
  · exact exclude_3121 h
  · exact exclude_3139 h
  · exact exclude_3187 h
  · exact exclude_3253 h
  · exact exclude_3307 h
  · exact exclude_3361 h
  · exact exclude_3457 h
  · exact exclude_3523 h
  · exact exclude_3691 h
  · exact exclude_3727 h

private theorem excludes_block_9 : ∀ d ∈ [3769, 3781, 3811, 3967, 4051, 4111, 4201, 4327, 4357, 4453, 4489, 4513], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_3769 h
  · exact exclude_3781 h
  · exact exclude_3811 h
  · exact exclude_3967 h
  · exact exclude_4051 h
  · exact exclude_4111 h
  · exact exclude_4201 h
  · exact exclude_4327 h
  · exact exclude_4357 h
  · exact exclude_4453 h
  · exact exclude_4489 h
  · exact exclude_4513 h

private theorem excludes_block_10 : ∀ d ∈ [4537, 4627, 4657, 4663, 4699, 4729, 4771, 4783, 4813, 4849, 4867, 4891], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_4537 h
  · exact exclude_4627 h
  · exact exclude_4657 h
  · exact exclude_4663 h
  · exact exclude_4699 h
  · exact exclude_4729 h
  · exact exclude_4771 h
  · exact exclude_4783 h
  · exact exclude_4813 h
  · exact exclude_4849 h
  · exact exclude_4867 h
  · exact exclude_4891 h

private theorem excludes_block_11 : ∀ d ∈ [4933, 4957, 4963, 5011, 6859], ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact exclude_4933 h
  · exact exclude_4957 h
  · exact exclude_4963 h
  · exact exclude_5011 h
  · exact exclude_6859 h

theorem excluded_divisors : ∀ d ∈ [49, 91, 97, 133, 169, 181, 193, 211, 217, 241, 247, 259, 283, 301, 331, 337, 397, 403, 421, 481, 499, 541, 559, 571, 577, 589, 607, 703, 727, 787, 793, 817, 877, 883, 937, 949, 961, 973, 997, 1021, 1027, 1093, 1099, 1141, 1147, 1171, 1237, 1249, 1273, 1291, 1333, 1369, 1387, 1393, 1561, 1579, 1591, 1603, 1609, 1669, 1699, 1789, 1849, 1897, 1939, 2041, 2077, 2191, 2251, 2257, 2263, 2281, 2377, 2449, 2569, 2611, 2623, 2689, 2701, 2707, 2719, 2767, 2869, 2983, 3037, 3097, 3121, 3139, 3187, 3253, 3307, 3361, 3457, 3523, 3691, 3727, 3769, 3781, 3811, 3967, 4051, 4111, 4201, 4327, 4357, 4453, 4489, 4513, 4537, 4627, 4657, 4663, 4699, 4729, 4771, 4783, 4813, 4849, 4867, 4891, 4933, 4957, 4963, 5011, 6859], ¬ d ∣ padicValNat 2 n := by
  change ∀ d ∈ ([49, 91, 97, 133, 169, 181, 193, 211, 217, 241, 247, 259] ++ ([283, 301, 331, 337, 397, 403, 421, 481, 499, 541, 559, 571] ++ ([577, 589, 607, 703, 727, 787, 793, 817, 877, 883, 937, 949] ++ ([961, 973, 997, 1021, 1027, 1093, 1099, 1141, 1147, 1171, 1237, 1249] ++ ([1273, 1291, 1333, 1369, 1387, 1393, 1561, 1579, 1591, 1603, 1609, 1669] ++ ([1699, 1789, 1849, 1897, 1939, 2041, 2077, 2191, 2251, 2257, 2263, 2281] ++ ([2377, 2449, 2569, 2611, 2623, 2689, 2701, 2707, 2719, 2767, 2869, 2983] ++ ([3037, 3097, 3121, 3139, 3187, 3253, 3307, 3361, 3457, 3523, 3691, 3727] ++ ([3769, 3781, 3811, 3967, 4051, 4111, 4201, 4327, 4357, 4453, 4489, 4513] ++ ([4537, 4627, 4657, 4663, 4699, 4729, 4771, 4783, 4813, 4849, 4867, 4891] ++ [4933, 4957, 4963, 5011, 6859])))))))))), ¬ d ∣ padicValNat 2 n
  exact List.forall_mem_append.mpr ⟨excludes_block_1 h, List.forall_mem_append.mpr ⟨excludes_block_2 h, List.forall_mem_append.mpr ⟨excludes_block_3 h, List.forall_mem_append.mpr ⟨excludes_block_4 h, List.forall_mem_append.mpr ⟨excludes_block_5 h, List.forall_mem_append.mpr ⟨excludes_block_6 h, List.forall_mem_append.mpr ⟨excludes_block_7 h, List.forall_mem_append.mpr ⟨excludes_block_8 h, List.forall_mem_append.mpr ⟨excludes_block_9 h, List.forall_mem_append.mpr ⟨excludes_block_10 h, excludes_block_11 h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem small_incompatible {p q : ℕ} (hp : p ∈ [7,13,19,31,37,43])
    (hq : q ∈ [7,13,19,31,37,43]) (hdp : p ∣ padicValNat 2 n) (hdq : q ∣ padicValNat 2 n) :
    p=q := by
  by_contra he
  have table : ∀ u ∈ [7,13,19,31,37,43], ∀ v ∈ [7,13,19,31,37,43], u≠v →
      u.Coprime v ∧ u*v ∈ [49, 91, 97, 133, 169, 181, 193, 211, 217, 241, 247, 259, 283, 301, 331, 337, 397, 403, 421, 481, 499, 541, 559, 571, 577, 589, 607, 703, 727, 787, 793, 817, 877, 883, 937, 949, 961, 973, 997, 1021, 1027, 1093, 1099, 1141, 1147, 1171, 1237, 1249, 1273, 1291, 1333, 1369, 1387, 1393, 1561, 1579, 1591, 1603, 1609, 1669, 1699, 1789, 1849, 1897, 1939, 2041, 2077, 2191, 2251, 2257, 2263, 2281, 2377, 2449, 2569, 2611, 2623, 2689, 2701, 2707, 2719, 2767, 2869, 2983, 3037, 3097, 3121, 3139, 3187, 3253, 3307, 3361, 3457, 3523, 3691, 3727, 3769, 3781, 3811, 3967, 4051, 4111, 4201, 4327, 4357, 4453, 4489, 4513, 4537, 4627, 4657, 4663, 4699, 4729, 4771, 4783, 4813, 4849, 4867, 4891, 4933, 4957, 4963, 5011, 6859] := by decide +kernel
  obtain ⟨hcop,hm⟩ := table p hp q hq he
  exact excluded_divisors h _ hm (hcop.mul_dvd_of_dvd_of_dvd hdp hdq)

theorem not_power_seven (ha : 19 ≤ padicValNat 2 n) (k : ℕ) :
    padicValNat 2 n ≠ 7^k := by
  intro he
  have ht : 2 ≤ k := by
    by_contra hk
    interval_cases k <;> norm_num [he] at ha
  exact excluded_divisors h 49 (by decide) (he ▸ (pow_dvd_pow 7 ht))

/-- All candidates supported on primes below 61 have one of five binary exponents. -/
theorem smooth_cases (hl : 19 ≤ padicValNat 2 n)
    (small : ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p < 61) :
    padicValNat 2 n ∈ [19,31,37,43,361] := by
  let a := padicValNat 2 n
  change a ∈ [19,31,37,43,361]
  have ha : 19 ≤ a := hl
  have h0 : a≠0 := by omega
  have table : ∀ p : Fin 61, p.val.Prime → p.val%3=1 → p.val ∈ [7,13,19,31,37,43] := by decide +kernel
  have in_list {q : ℕ} (hq : q.Prime) (hd : q ∣ a) : q ∈ [7,13,19,31,37,43] :=
    table ⟨q,small q hq hd⟩ hq (prime_classes_of_two h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 q hq hd)
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ a := Nat.minFac_dvd a
  have hm := in_list hp hd
  have fs : a.primeFactors = {p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨hq',hdq,_⟩ := Nat.mem_primeFactors.mp hq
      exact small_incompatible h (in_list hq' hdq) hm hdq hd
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,h0⟩
  let k := a.factorization p
  have form : p^k = a := by
    have val := Nat.prod_primeFactors_pow_factorization h0
    simpa only [fs,Finset.prod_singleton] using val.symm
  let cuts : List ℕ := [49,169,6859,961,1369,1849]
  have deny : ∀ d ∈ cuts, ¬d ∣ a := by
    intro d hd'
    simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exclude_49 h
    · exact exclude_169 h
    · exact exclude_6859 h
    · exact exclude_961 h
    · exact exclude_1369 h
    · exact exclude_1849 h
  have cubes : ∀ v ∈ [7,13,19,31,37,43], ∃ d ∈ cuts, d ∣ v^3 := by decide +kernel
  have hk : k<3 := by
    by_contra big
    obtain ⟨d,hdc,hdp⟩ := cubes p hm
    exact deny d hdc (form ▸ hdp.trans (pow_dvd_pow p (by omega : 3≤k)))
  have classify : ∀ v ∈ [7,13,19,31,37,43], ∀ i : Fin 3, 19≤v^i.val →
      (∀ d ∈ cuts, ¬d ∣ v^i.val) → v^i.val ∈ [19,31,37,43,361] := by decide +kernel
  exact form ▸ classify p hm ⟨k,hk⟩ (form.symm ▸ ha) (form.symm ▸ deny)

end SimpleThreeLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 19 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card = 2 → (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 61 ≤ p) →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p%3=1) →
    (∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^(padicValNat 2 n)+1 → 2^(q-1) ≡ 1 [MOD q^2]) →
    (∀ d ∈ [49, 91, 97, 133, 169, 181, 193, 211, 217, 241, 247, 259, 283, 301, 331, 337, 397, 403, 421, 481, 499, 541, 559, 571, 577, 589, 607, 703, 727, 787, 793, 817, 877, 883, 937, 949, 961, 973, 997, 1021, 1027, 1093, 1099, 1141, 1147, 1171, 1237, 1249, 1273, 1291, 1333, 1369, 1387, 1393, 1561, 1579, 1591, 1603, 1609, 1669, 1699, 1789, 1849, 1897, 1939, 2041, 2077, 2191, 2251, 2257, 2263, 2281, 2377, 2449, 2569, 2611, 2623, 2689, 2701, 2707, 2719, 2767, 2869, 2983, 3037, 3097, 3121, 3139, 3187, 3253, 3307, 3361, 3457, 3523, 3691, 3727, 3769, 3781, 3811, 3967, 4051, 4111, 4201, 4327, 4357, 4453, 4489, 4513, 4537, 4627, 4657, 4663, 4699, 4729, 4771, 4783, 4813, 4849, 4867, 4891, 4933, 4957, 4963, 5011, 6859], ¬ d ∣ padicValNat 2 n) →
    (∀ k : ℕ, padicValNat 2 n ≠ 7^k) →
    (∀ p ∈ [7,13,19,31,37,43], ∀ q ∈ [7,13,19,31,37,43],
      p ∣ padicValNat 2 n → q ∣ padicValNat 2 n → p=q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 19 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    3 ≤ S.card → ((padicValNat 2 n).divisors.filter fun v => ∃ p ∈ (padicValNat 2 n).primeFactors, p%3=2 ∧ ∃ j ∈ Finset.range ((padicValNat 2 n).factorization p), v=p^(j+1)).card + 1 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H1 := by
  rintro ⟨A,one⟩ ⟨B,two⟩
  refine ⟨max 361 (max A B), ?_⟩
  intro n hn S hs hc hbad h3 h6 hl hp hsum hf hf2 hf4 hf8 h5 h7 h11 hsimple heven hprime hsupply
  by_cases htwo : S.card = 2
  · have h : Erdos1052.IsUnitaryPerfect n ∧
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q%3 ≠ 2) ∧
    padicValNat 2 n % 6 = 1 ∧ 5 ∈ S ∧ S.card = 2 := ⟨hn,hs,hsimple,h6,hf,htwo⟩
    by_cases big : ∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 61 ≤ p
    · apply le_trans _ ((le_max_left A B).trans (le_max_right 361 (max A B)))
      apply one n hn S hs h3 h6 hl hp hsum hf hf2 hf4 hf8 h5 h7 h11 hsimple heven hsupply htwo big
      · exact SimpleThreeLayers.prime_classes_of_two hn hs hsimple h6 hf htwo
      · exact fun _ hq hq3 hd => SimpleThreeLayers.wieferich h hq hq3 hd
      · exact SimpleThreeLayers.excluded_divisors h
      · exact SimpleThreeLayers.not_power_seven h hl
      · exact fun _ hp _ hq hdp hdq => SimpleThreeLayers.small_incompatible h hp hq hdp hdq
    · have sm := SimpleThreeLayers.smooth_cases h hl (fun p hp hd => by
        by_contra hi
        exact big ⟨p,hp,hd,by omega⟩)
      have bound : padicValNat 2 n ≤ 361 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
        omega
      exact bound.trans (le_max_left ..)
  · apply le_trans _ ((le_max_right A B).trans (le_max_right 361 (max A B)))
    exact two n hn S hs hc hbad h3 h6 hl hp hsum hf hf2 hf4 hf8 h5 h7 h11 hsimple heven hprime hsupply (by omega)
      (SimpleThreeLayers.count_layers hn hs hsimple (by omega) hf)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1
