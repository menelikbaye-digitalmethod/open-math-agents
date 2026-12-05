import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2
import Mathlib

/-! The three-repeat obstruction and the remaining external 17-supplier cases of Erdős 1052.
Each coprime binary index with two additional residue-two prime factors requires two distinct
repeated primes. When 17 is the only odd residue-two prime, an odd-valuation supplier
has residue 67 modulo 204 and a further factor outside its first shift. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1

namespace Supplier
open Finset OMA.R_Erdos1052_erdos_1052_R1

private theorem component_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) : 1+q^n.factorization q ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hq

private theorem residue_one {n r : ℕ} (no3 : ¬ 3 ∣ n)
    (only : ∀ p ∈ n.primeFactors, p ≠ 2 → p%3 = 2 → p = 17)
    (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (h17 : r ≠ 17) : r%3 = 1 := by
  have h0 : r%3 ≠ 0 := fun h => no3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hr))
  have htwo : r%3 ≠ 2 := fun h => h17 (only r hr h2 h)
  omega

private theorem two_pow_odd {k : ℕ} (hk : Odd k) : 2^k ≡ 2 [MOD 3] := by
  obtain ⟨j,rfl⟩ := hk
  rw [pow_succ, pow_mul]
  simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow j).mul (Nat.ModEq.refl 2)

/-- In a component congruent to two modulo three, an odd 17-adic valuation
requires an even dyadic valuation if all remaining prime divisors are one modulo three. -/
theorem component_parity {m : ℕ} (hm : m ≠ 0) (h2 : 2 ∣ m) (hr : m%3=2)
    (support : ∀ p ∈ m.primeFactors, p ≠ 2 → p ≠ 17 → p%3=1)
    (h17 : Odd (m.factorization 17)) : Even (m.factorization 2) := by
  have d17 : 17 ∣ m := by
    by_contra hd
    have h := Nat.factorization_eq_zero_of_not_dvd hd
    obtain ⟨j,hj⟩ := h17
    omega
  have in2 : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h2,hm⟩
  have in17 : 17 ∈ m.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d17,hm⟩⟩
  let U := (m.primeFactors.erase 2).erase 17
  have rest : (∏ p ∈ U, p^m.factorization p) ≡ 1 [MOD 3] := by
    apply Finset.prod_induction _ (fun t => t ≡ 1 [MOD 3])
    · intro a b h j
      simpa using h.mul j
    · rfl
    · intro p hp
      obtain ⟨h17,hp⟩ := mem_erase.mp hp
      obtain ⟨ht,hp⟩ := mem_erase.mp hp
      have h : p ≡ 1 [MOD 3] := support p hp ht h17
      simpa using h.pow (m.factorization p)
  have fac : 2^m.factorization 2 * (17^m.factorization 17 * ∏ p ∈ U, p^m.factorization p) = m := by
    dsimp only [U]
    rw [Finset.mul_prod_erase _ (fun p : ℕ => p^m.factorization p) in17,
      Finset.mul_prod_erase _ (fun p : ℕ => p^m.factorization p) in2]
    exact prod_primeFactors_pow_self hm
  rcases Nat.even_or_odd (m.factorization 2) with h | h
  · exact h
  have hse : 17^m.factorization 17 ≡ 2 [MOD 3] :=
    ((show 17 ≡ 2 [MOD 3] by decide).pow _).trans (two_pow_odd h17)
  have eq := (two_pow_odd h).mul (hse.mul rest)
  rw [fac] at eq
  change m%3 = 1 at eq
  omega

private theorem residue_seventeen {q e : ℕ} (he : Odd e) (hd : 17 ∣ 1+q^e) : q%17=16 := by
  have r := Nat.mod_eq_zero_of_dvd hd
  have hp : q^e%17=16 := by omega
  have enz : e ≠ 0 := he.pos.ne'
  have hq : q%17 ≠ 0 := by
    intro z
    rw [Nat.pow_mod,z,zero_pow enz] at hp
    contradiction
  have tab : ∀ i : Fin 17, i.val ≠ 0 → i.val^16%17 = 1 := by decide +kernel
  have period : q^16 ≡ 1 [MOD 17] := by
    change q^16%17=1
    rw [Nat.pow_mod]
    exact tab ⟨_,Nat.mod_lt q (by decide)⟩ hq
  have short : q^e ≡ q^(e%16) [MOD 17] := by
    conv_lhs => rw [← Nat.mod_add_div e 16]
    rw [pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (q^(e%16))).mul (period.pow (e/16))
  have cases17 : ∀ i : Fin 17, ∀ j : Fin 16, j.val%2=1 → i.val^j.val%17=16 → i.val=16 := by decide +kernel
  apply cases17 ⟨q%17,Nat.mod_lt _ (by decide)⟩ ⟨e%16,Nat.mod_lt _ (by decide)⟩
  · obtain ⟨i,hi⟩ := he
    change e%16%2=1
    omega
  · change (q%17)^(e%16)%17=16
    rw [← Nat.pow_mod]
    change q^e%17 = q^(e%16)%17 at short
    omega

/-- The quotient by q+1 for odd exponents is odd and exceeds the exponent once e≥3. -/
private theorem odd_quotient {q : ℕ} (hq : Odd q) (h5 : 5≤q) (k : ℕ) :
    ∃ t, Odd t ∧ 4*k+1≤t ∧ 1+q^(2*k+1)=(1+q)*t := by
  obtain ⟨b,rfl⟩ := hq
  induction k with
  | zero => exact ⟨1,by decide,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,hl,he⟩ := ih
    let P := (2*b+1)^(2*k+1)
    have pp : 0 < P := by dsimp [P]; positivity
    refine ⟨t+2*(b*P), ht.add_even (even_two_mul _), ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right b pp
      omega
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
      change 1+P*(2*b+1)^2 = (1+(2*b+1))*(t+2*(b*P))
      calc
        _ = (1+P) + (1+(2*b+1))*(2*(b*P)) := by ring
        _ = _ := by rw [show 1+P = (1+(2*b+1))*t from he]; ring

/-- Congruences and the exponent parity of any ordinary odd-valuation supplier. -/
theorem supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
    (only : ∀ p ∈ n.primeFactors, p ≠ 2 → p%3 = 2 → p = 17)
    (hq : q ∈ n.primeFactors) (htwo : q ≠ 2) (hother : q ≠ 17)
    (odd17 : Odd ((1+q^n.factorization q).factorization 17)) :
    q%204 = 67 ∧ Odd (n.factorization q) ∧ Even ((1+q).factorization 2) := by
  let e := n.factorization q
  let m := 1+q^e
  have pq := Nat.prime_of_mem_primeFactors hq
  have oq := pq.odd_of_ne_two htwo
  have q3 := residue_one no3 only hq htwo hother
  have q5 : 5≤q := by have := pq.two_le; have := Nat.odd_iff.mp oq; omega
  have m2 : 2∣m := by simpa [m, Nat.add_comm, ← even_iff_two_dvd] using (show Even (q^e+1) from (show Odd (q^e) from oq.pow).add_one)
  have m0 : m≠0 := by dsimp [m]; omega
  have q3' : q ≡ 1 [MOD 3] := q3
  have m3 : m%3 = 2 := by
    have h := (Nat.ModEq.refl 1).add (q3'.pow e)
    change (1+q^e)%3 = (1+1^e)%3 at h
    simpa [m] using h
  have component := component_dvd hn hq
  have support (p : ℕ) (hp : p∈m.primeFactors) (ht : p≠2) (hz : p≠17) : p%3=1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have divides := (Nat.dvd_of_mem_primeFactors hp).trans component
    have dn : p∣n := (pr.dvd_mul.mp divides).resolve_left (fun h => ht ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pr.ne_one))
    exact residue_one no3 only (Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩) ht hz
  have evenv := component_parity m0 m2 m3 support odd17
  have posv := Nat.prime_two.factorization_pos_of_dvd m0 m2
  have v2 : 2 ≤ m.factorization 2 := by obtain ⟨u,hu⟩ := evenv; omega
  have d4 : 4∣m := (Nat.prime_two.pow_dvd_iff_le_factorization m0).mpr v2
  have m4 : (1+q^e)%4=0 := Nat.mod_eq_zero_of_dvd d4
  have q4 : q%4=3 := by
    have par := Nat.odd_iff.mp oq
    by_contra ne
    have one : q ≡ 1 [MOD 4] := show q%4=1 by omega
    have h := one.pow e
    change q^e%4 = 1^e%4 at h
    simp at h
    omega
  have sq4 : q^2 ≡ 1 [MOD 4] := by
    change q^2%4=1
    rw [Nat.pow_mod,q4]
  have oe : Odd e := by
    rcases Nat.even_or_odd e with ⟨j,hj⟩ | h
    · have x : e=2*j := by omega
      have h := sq4.pow j
      change (q^2)^j%4=1^j%4 at h
      rw [← pow_mul,← x,one_pow] at h
      omega
    · exact h
  have d17 : 17∣m := by
    by_contra nh
    have hz := Nat.factorization_eq_zero_of_not_dvd nh
    obtain ⟨k,hk⟩ := odd17
    change m.factorization 17=2*k+1 at hk
    omega
  have q17 := residue_seventeen oe d17
  refine ⟨by omega,oe,?_⟩
  obtain ⟨j,hj⟩ := oe
  obtain ⟨t,ot,-,eq⟩ := odd_quotient oq q5 j
  have eq' : m = (1+q)*t := by simpa [m,hj] using eq
  rw [eq',Nat.factorization_mul (by omega) ot.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ot.not_two_dvd_nat,add_zero] at evenv
  exact evenv

/-- For every odd exponent at least three, an odd prime divisor of the
component is absent from q+1. Its valuation in the component exceeds its valuation in e. -/
theorem new_factor {q e : ℕ} (oq : Odd q) (q5 : 5 ≤ q) (oe : Odd e) (e3 : 3 ≤ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ 1+q ∧ r ∣ 1+q^e ∧
      e.factorization r < (1+q^e).factorization r := by
  obtain ⟨k,hk⟩ := oe
  obtain ⟨t,ot,hmin,product⟩ := odd_quotient oq q5 k
  have prod : 1+q^e = (1+q)*t := by simpa [hk] using product
  have larger : e < t := by omega
  have ep : 0<e := by omega
  have nd : ¬ t ∣ e := fun d => (Nat.not_le_of_lt larger) (Nat.le_of_dvd ep d)
  obtain ⟨r,hr⟩ : ∃ r : ℕ, e.factorization r < t.factorization r := by
    by_contra! h
    exact nd ((Nat.factorization_le_iff_dvd ot.pos.ne' ep.ne').mp (Finsupp.le_def.mpr h))
  have nonzero : t.factorization r ≠ 0 := by omega
  have rt : r ∈ t.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr nonzero
  have rp := Nat.prime_of_mem_primeFactors rt
  have dt := Nat.dvd_of_mem_primeFactors rt
  have r2 : r≠2 := fun eq => ot.not_two_dvd_nat (eq ▸ dt)
  have rOdd := rp.odd_of_ne_two r2
  have ex : e.factorization r < (1+q^e).factorization r := by
    rw [prod,Nat.factorization_mul (by omega) ot.pos.ne',Finsupp.add_apply]
    omega
  refine ⟨r,rp,r2,?_,prod ▸ dt.trans (dvd_mul_left t (1+q)),ex⟩
  intro common
  have no : ¬ r ∣ q := fun dq => rp.not_dvd_one (by simpa using Nat.dvd_sub common dq)
  let : Fact r.Prime := ⟨rp⟩
  have lte := padicValNat.pow_add_pow (x := q) (y := 1) rOdd (by simpa [Nat.add_comm] using common) no
    (show Odd e from ⟨k,hk⟩)
  have fl : (1+q^e).factorization r = (1+q).factorization r + e.factorization r := by
    simpa only [one_pow, Nat.add_comm 1, Nat.factorization_def _ rp] using lte
  rw [prod,Nat.factorization_mul (by omega) ot.pos.ne',Finsupp.add_apply] at fl
  omega

/-- The odd supplier in the restrictive branch is external to the three pinned bases.
It forces a further residue-one prime which is absent from its predecessor q+1. -/
theorem branch {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (no3 : ¬3∣n)
    (only : ∀ p ∈ n.primeFactors, p ≠ 2 → p%3=2 → p=17)
    (source : ∃ q ∈ S, q≠17 ∧ Odd ((1+q^n.factorization q).factorization 17)) :
    ∃ q ∈ S, q%204=67 ∧ q≠5 ∧ q≠19 ∧ q≠41761 ∧ 3 ≤ n.factorization q ∧
      Odd (n.factorization q) ∧ Even ((1+q).factorization 2) ∧
      ∃ r ∈ n.primeFactors, r≠q ∧ r≠2 ∧ r≠17 ∧ r%3=1 ∧
        ¬r ∣ 1+q ∧ r ∣ 1+q^n.factorization q ∧
        (n.factorization q).factorization r < (1+q^n.factorization q).factorization r := by
  obtain ⟨q,hq,h17,odd17⟩ := source
  obtain ⟨pp,h2,sq⟩ := (hS q).mp hq
  have e2 := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  have d := (dvd_pow_self q (by decide : (2:ℕ)≠0)).trans sq
  have qn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,d,hn.2.ne'⟩
  obtain ⟨con,oe,evenv⟩ := supplier hn no3 only qn h2 h17 odd17
  have e3 : 3 ≤ n.factorization q := by obtain ⟨i,hi⟩ := oe; omega
  obtain ⟨r,rp,r2,no,rd,val⟩ := new_factor (pp.odd_of_ne_two h2) (by omega) oe e3
  have r17 : r≠17 := by intro h; subst r; exact no (show 17∣1+q by omega)
  have rn : r∈n.primeFactors := by
    have d := rp.dvd_mul.mp (rd.trans (component_dvd hn qn))
    exact Nat.mem_primeFactors.mpr ⟨rp,d.resolve_left (fun h =>
      r2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left rp.ne_one)),hn.2.ne'⟩
  have diff : r≠q := by
    intro eq
    subst r
    exact pp.not_dvd_one (by simpa using Nat.dvd_sub rd (dvd_pow_self q (by omega : n.factorization q≠0)))
  exact ⟨q,hq,con,by omega,by omega,by omega,e3,oe,evenv,r,rn,diff,r2,r17,
    residue_one no3 only rn r2 r17,no,rd,val⟩
end Supplier

namespace Seed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq dvd_two_mul_of_src cop2)

private theorem no_five (d : ℕ) : ¬ 5 ∣ 1 + 16^d := by
  have h : 1 + 16^d ≡ 2 [MOD 5] := by
    simpa using (Nat.ModEq.refl (n := 5) 1).add ((show 16 ≡ 1 [MOD 5] by decide).pow d)
  change (1 + 16^d) % 5 = 2 at h
  omega

private theorem plus_power_divides_square (d : ℕ) : 1 + 16^d ∣ 16^(2*d) - 1 := by
  use 16^d - 1
  have h1 : 1 ≤ 16^d := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 16^(2*d) := Nat.one_le_pow _ _ (by decide)
  zify [h1,h2]
  ring

/-- Coprime indices cannot share a prime in the counted set. -/
theorem inert_disjoint {d e : ℕ} (h : d.Coprime e) : Disjoint ((1 + 16^d).primeFactors.filter (fun p => p%3=2 ∧ p ≠ 2 ∧ p ≠ 17)) ((1 + 16^e).primeFactors.filter (fun p => p%3=2 ∧ p ≠ 2 ∧ p ≠ 17)) := by
  rw [Finset.disjoint_left]
  intro p hdp hep
  obtain ⟨hd, h3, _, h17⟩ := mem_filter.mp hdp
  have he := (mem_filter.mp hep).1
  have hp := Nat.prime_of_mem_primeFactors hd
  have hdvd := Nat.dvd_of_mem_primeFactors hd
  have common := Nat.dvd_gcd (hdvd.trans (plus_power_divides_square d))
    ((Nat.dvd_of_mem_primeFactors he).trans (plus_power_divides_square e))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, h.gcd_eq_one] at common
  change p ∣ 3 * 5 * 17 at common
  rcases hp.dvd_mul.mp common with h35 | hseventeen
  · rcases hp.dvd_mul.mp h35 with hthree | hfive
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hthree
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hfive
      exact no_five d (eq ▸ hdvd)
  · exact h17 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp hseventeen)

private theorem seed_dvd {u d : ℕ} (hu : Odd u) (hd : d ∣ u) :
    1 + 16^d ∣ 1 + 2^(4*u) := by
  obtain ⟨j, rfl⟩ := hd
  have hj := (Nat.odd_mul.mp hu).2
  rw [show 4*(d*j) = (4*d)*j by ring, pow_mul, pow_mul]
  simpa using hj.nat_add_dvd_pow_add_pow 1 (16^d)

/-- Each of k pairwise coprime, obstructed indices costs two further repeated odd primes. -/
theorem count {n u t : ℕ} {S W : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpar : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p % 2 = 0)
    (h17 : 17 ∈ S) (tS : t ∈ S) (ht : t=5 ∨ t=19 ∨ t=41761)
    (ha : padicValNat 2 n = 4*u) (hu : Odd u)
    (hw : ∀ d ∈ W, d ∣ u ∧ 2 ≤ ((1 + 16^d).primeFactors.filter (fun p => p%3=2 ∧ p ≠ 2 ∧ p ≠ 17)).card)
    (hc : (W : Set ℕ).Pairwise Nat.Coprime) : 2*W.card + 2 ≤ S.card := by
  classical
  let inert (d : ℕ) := (1 + 16^d).primeFactors.filter (fun p => p%3=2 ∧ p ≠ 2 ∧ p ≠ 17)
  let U := W.biUnion inert
  have dis : (W : Set ℕ).PairwiseDisjoint inert := by
    intro d hd e he ne
    exact inert_disjoint (hc hd he ne)
  have num : 2 * W.card ≤ U.card := calc
    2 * W.card = ∑ d ∈ W, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ W, (inert d).card := sum_le_sum fun d hd => (hw d hd).2
    _ = U.card := (card_biUnion dis).symm
  have loc {p : ℕ} (hp : p ∈ U) : p ∈ S ∧ p ≠ 17 ∧ p ≠ t := by
    obtain ⟨d, dW, pd⟩ := mem_biUnion.mp hp
    obtain ⟨pf, p3, p2, p17⟩ := mem_filter.mp pd
    have pr := Nat.prime_of_mem_primeFactors pf
    have dvd := Nat.dvd_of_mem_primeFactors pf
    have seed := dvd.trans (seed_dvd hu (hw d dW).1)
    rw [← ha, ← fact2_eq] at seed
    have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have pn := (cop2 pr p2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo seed)
    have pos := pr.factorization_pos_of_dvd hn.2.ne' pn
    have even := hpar p (Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩) p3
    refine ⟨(hS _).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,p17,?_⟩
    rcases ht with rfl | rfl | rfl
    · rintro rfl; exact no_five d dvd
    · omega
    · omega
  have t17 : t ≠ 17 := by rcases ht with rfl | rfl | rfl <;> decide
  have tU : t ∉ U := fun h => (loc h).2.2 rfl
  have sU : 17 ∉ insert t U := by
    intro h; rcases mem_insert.mp h with h | h
    · exact t17 h.symm
    · exact (loc h).2.1 rfl
  have sub : insert 17 (insert t U) ⊆ S := insert_subset h17 (insert_subset tS fun _ hp => (loc hp).1)
  have hcard := card_le_card sub
  rw [card_insert_of_notMem sU, card_insert_of_notMem tU] at hcard
  omega
end Seed

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → ¬3 ∣ n → 10 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0) →
    17 ∈ S → 41761 ∈ n.primeFactors → (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    (∃ w ∈ S, w ≠ 17 ∧ n.factorization w % 16 ≠ 0 ∧ Odd ((1+w^n.factorization w).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧ 17 ∣ 1+q^n.factorization q) →
    4 ≤ S.card

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    4 ≤ S.card → ¬3 ∣ n → 125 ≤ a → a%8=4 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → e p=1 → p%3=1) →
    (∀ p ∈ n.primeFactors, p%3=2 → e p%2=0) → (∃ z ∈ S, z%3=2 ∧ z ∣ 2^a+1) →
    n.primeFactors.card%2=1 →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1+q^(e q)) →
    17 ∈ S → ¬17 ∣ a →
    (¬∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ e q=1 ∧ Odd ((1+q^(e q)).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ e q%16≠0 ∧ Odd ((1+q^(e q)).factorization 17)) →
    e 17%8=4 → 41761 ∈ n.primeFactors → (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    (∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧ 17 ∣ 1+q^(e q)) →
    (∀ W : Finset ℕ, (∀ d ∈ W, d ∣ a/4 ∧ 2 ≤
      ((1+16^d).primeFactors.filter (fun p => p%3=2 ∧ p≠2 ∧ p≠17)).card) →
      (W : Set ℕ).Pairwise Nat.Coprime → 2*W.card+2 ≤ S.card) →
    ((∀ p ∈ n.primeFactors, p ≠ 2 → p%3=2 → p=17) →
      ∃ q ∈ S, q%204=67 ∧ q≠5 ∧ q≠19 ∧ q≠41761 ∧ 3 ≤ e q ∧ Odd (e q) ∧
        Even ((1+q).factorization 2) ∧ ∃ r ∈ n.primeFactors, r≠q ∧ r≠2 ∧ r≠17 ∧ r%3=1 ∧
        ¬r ∣ 1+q ∧ r ∣ 1+q^(e q) ∧ (e q).factorization r < (1+q^(e q)).factorization r) →
    a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2.H2 := by
  rintro hfour ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn S hS _ _ no3 _ large simple parity seeded countOdd balance
    mod8 s17 avoid17 noSimple donor e17 big named external
  have four := hfour n S hn hS no3 (by omega) parity s17 big named donor external
  apply bound n S hn hS four no3 large mod8 simple parity seeded countOdd balance s17
    avoid17 noSimple donor e17 big named external
  · obtain ⟨t,tS,name⟩ : ∃ t ∈ S, t=5 ∨ t=19 ∨ t=41761 := by
      rcases named with h | h | h
      · exact ⟨41761,h,Or.inr (Or.inr rfl)⟩
      · exact ⟨19,h,Or.inr (Or.inl rfl)⟩
      · exact ⟨5,h,Or.inl rfl⟩
    intro W hw hc
    exact Seed.count hn hS parity s17 tS name (by omega) (by rw [Nat.odd_iff]; omega) hw hc
  · intro only
    obtain ⟨q,qS,q17,_,odd17⟩ := donor
    exact Supplier.branch hn hS no3 only ⟨q,qS,q17,odd17⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1
