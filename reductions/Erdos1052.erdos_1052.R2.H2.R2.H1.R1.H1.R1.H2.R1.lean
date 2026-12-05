import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1

/-!
Write the exponent of two as a power of two times an odd index. Remove the
corresponding Fermat factor from the seed. For fixed odd powerful core, the
existing cutoff for the number of large support primes in the cofactor
is equivalent to the following dichotomy on sufficiently large supports.
The odd index and cofactor are either both one or both prime.

The first remaining question bounds supports at composite odd index.
The second asks for a bound at prime index only if the cofactor has a
support prime at most its square root and congruent to one modulo twice
the entire exponent. The converse theorem verifies both conditions are necessary.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (split_core_sum base_seed_dvd)
namespace OuterBlocks

theorem seed_balance {a c : ℕ} (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
    (E : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    2^a+1 ∣ c*(∏ q ∈ S, q) := by
  rw [split_core_sum ha hc, Nat.add_comm 1 (2^a)] at E
  have h : 2^a+1 ∣ 2^(a+1)*(c*(∏ q ∈ S, q)) := by
    rw [show 2^(a+1)*(c*(∏ q ∈ S, q)) = 2*(2^a*c)*(∏ q ∈ S, q) by rw [pow_succ]; ring, ← E]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have oddSeed : Odd (2^a+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one
  exact (Nat.coprime_two_right.mpr oddSeed |>.pow_right (a+1)).dvd_of_dvd_mul_left h


theorem large_divisor {c D X : ℕ} (hc : 0 < c) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (h : X ∣ c*(∏ p ∈ S, p)) (hx : (c * ∏ q ∈ Icc 1 D, q) < X) :
    ∃ p ∈ S, D < p ∧ p ∣ X := by
  by_contra! none
  let T := S.filter (fun p => p ∣ X)
  have free : X.Coprime (∏ p ∈ S.filter (fun p => ¬p ∣ X), p) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨mem, hn⟩ := mem_filter.mp hq
    exact ((hp q mem).coprime_iff_not_dvd.mpr hn).symm
  have small : T ⊆ Icc 1 D := by
    intro q hq
    obtain ⟨mem, hd⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(hp q mem).pos, le_of_not_gt (fun hl => none q mem hl hd)⟩
  have split : (∏ p ∈ T, p) * (∏ p ∈ S.filter (fun p => ¬p ∣ X), p) = ∏ p ∈ S, p :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← split, ← mul_assoc] at h
  have upper : X ∣ (c * ∏ q ∈ Icc 1 D, q) := (free.dvd_of_dvd_mul_right h).trans
    (Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ id small))
  have pos : 0 < (c * ∏ q ∈ Icc 1 D, q) := Nat.mul_pos hc (prod_pos fun q hq => (mem_Icc.mp hq).1)
  exact hx.not_ge (Nat.le_of_dvd pos upper)

theorem once {c p : ℕ} (hc : 0 < c) (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime)
    (mem : p ∈ S) (large : c < p) : ¬ p*p ∣ c*(∏ q ∈ S, q) := by
  have prime := hs p mem
  have hcp : ¬ p ∣ c := fun d => large.not_ge (Nat.le_of_dvd hc d)
  have free : p.Coprime (∏ q ∈ S.erase p, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne, hq⟩ := mem_erase.mp hq
    exact prime.coprime_iff_not_dvd.mpr fun d =>
      ne (((Nat.dvd_prime (hs q hq)).mp d).resolve_left prime.ne_one).symm
  intro h
  rw [← mul_prod_erase S (fun n : ℕ => n) mem] at h
  change p*p ∣ c*(p*(∏ q ∈ S.erase p, q)) at h
  rw [mul_left_comm] at h
  have bad : p ∣ c*(∏ q ∈ S.erase p, q) := (Nat.dvd_of_mul_dvd_mul_left prime.pos h)
  exact prime.coprime_iff_not_dvd.mp ((prime.coprime_iff_not_dvd.mpr hcp).mul_right free) bad

theorem two_blocks {c D F X Y : ℕ} (hc : 0<c) (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime)
    (cd : c ≤ D) (total : F*(X*Y) ∣ c*(∏ q ∈ S, q))
    (xlarge : (c * ∏ q ∈ Icc 1 D, q) < X) (ylarge : (c * ∏ q ∈ Icc 1 D, q) < Y) :
    1 < (S.filter fun p => D<p ∧ p ∣ X*Y ∧ ¬p ∣ F).card := by
  have xl : X ∣ F*(X*Y) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have yl : Y ∣ F*(X*Y) := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  obtain ⟨p, ps, pl, px⟩ := large_divisor hc S hs (xl.trans total) xlarge
  obtain ⟨q, qs, ql, qy⟩ := large_divisor hc S hs (yl.trans total) ylarge
  have pf : ¬p ∣ F := fun f => once hc S hs ps (lt_of_le_of_lt cd pl)
    ((Nat.mul_dvd_mul f (dvd_mul_of_dvd_left px Y)).trans total)
  have qf : ¬q ∣ F := fun f => once hc S hs qs (lt_of_le_of_lt cd ql)
    ((Nat.mul_dvd_mul f (dvd_mul_of_dvd_right qy X)).trans total)
  have ne : p ≠ q := by
    rintro rfl
    exact once hc S hs ps (lt_of_le_of_lt cd pl)
      ((dvd_mul_of_dvd_right (Nat.mul_dvd_mul px qy) F).trans total)
  by_contra! h
  exact ne (card_le_one_iff.mp h
    (mem_filter.mpr ⟨ps,pl,dvd_mul_of_dvd_left px Y,pf⟩)
    (mem_filter.mpr ⟨qs,ql,dvd_mul_of_dvd_right qy X,qf⟩))
end OuterBlocks

open Finset
namespace OuterComposite
theorem ordered_factors {t : ℕ} (ht : Odd t) (hnt : t ≠ 1) (hnp : ¬t.Prime) :
    ∃ r s : ℕ, 2 ≤ r ∧ r ≤ s ∧ Odd r ∧ Odd s ∧ t = r*s := by
  have two : 2 ≤ t := by have := ht.pos; omega
  have ex : ∃ m n, m < t ∧ n < t ∧ m*n=t := by
    by_contra h
    exact hnp (Nat.prime_iff_not_exists_mul_eq.mpr ⟨two,h⟩)
  obtain ⟨m,n,ml,nl,eq⟩ := ex
  have om : Odd m := (Nat.odd_mul.mp (eq ▸ ht : Odd (m*n))).1
  have on' : Odd n := (Nat.odd_mul.mp (eq ▸ ht : Odd (m*n))).2
  have hm : 2 ≤ m := by
    by_contra! bad
    have : m=1 := by have := om.pos; omega
    simp_all
  have hn : 2 ≤ n := by
    by_contra! bad
    have : n=1 := by have := on'.pos; omega
    simp_all
  rcases le_total m n with h|h
  · exact ⟨m,n,hm,h,om,on',eq.symm⟩
  · exact ⟨n,m,hn,h,on',om,by simpa [mul_comm] using eq.symm⟩

theorem quotient_gap {i j X : ℕ} (h : i < j) (eq : (2^i+1)*X=2^j+1) :
    j ≤ i+X := by
  obtain ⟨s,hs⟩ : ∃ s, j=i+1+s := ⟨j-(i+1),by omega⟩
  have term : 2^i+1 ≤ 2^(i+1) := by rw [pow_succ]; have := Nat.two_pow_pos i; omega
  have le : (2^i+1)*(s+1) ≤ (2^i+1)*X := by
    rw [eq,hs,pow_add]
    exact (Nat.mul_le_mul term (Nat.lt_two_pow_self (n := s))).trans (Nat.le_succ _)
  have bound := Nat.le_of_mul_le_mul_left le (by positivity : 0 < 2^i+1)
  omega

theorem composite_bound {h t c D N : ℕ} (hpos : 0<h) (od : Odd t)
    (nontriv : t≠1) (np : ¬t.Prime) (hc : 0<c) (cd : c≤D)
    (S : Finset ℕ) (ps : ∀ q ∈ S, q.Prime)
    (seed : 2^(h*t)+1 ∣ c * ∏ q ∈ S, q)
    (few : (S.filter fun p => D<p ∧ p∣(2^(h*t)+1)/(2^h+1) ∧ ¬p∣2^h+1).card ≤ 1)
    (cap : N = (c * ∏ q ∈ Icc 1 D, q)) : h*t ≤ (2*N)^2 := by
  obtain ⟨r,s,r2,rs,ro,so,ts⟩ := ordered_factors od nontriv np
  have s2 : 2 ≤ s := by omega
  have dub : 2*h ≤ h*s := by simpa [mul_comm] using Nat.mul_le_mul_left h s2
  have ih : h < h*s := by omega
  have re : h*t = (h*s)*r := by rw [ts]; ring
  have dub' : 2*(h*s) ≤ h*t := by rw [re]; simpa [mul_comm] using Nat.mul_le_mul_left (h*s) r2
  have ij : h*s < h*t := by omega
  have split1 : 2^h+1 ∣ 2^(h*s)+1 := by
    simpa only [one_pow, ← pow_mul] using so.nat_add_dvd_pow_add_pow (2^h) 1
  have split2 : 2^(h*s)+1 ∣ 2^(h*t)+1 := by
    rw [re]
    simpa only [one_pow, ← pow_mul] using ro.nat_add_dvd_pow_add_pow (2^(h*s)) 1
  obtain ⟨X,x⟩ := split1
  obtain ⟨Y,y⟩ := split2
  have eq : 2^(h*t)+1 = (2^h+1)*(X*Y) := by rw [y,x,mul_assoc]
  have Q : (2^(h*t)+1)/(2^h+1) = X*Y := by rw [eq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [Q] at few
  have a1 := quotient_gap ih x.symm
  have a2 := quotient_gap ij y.symm
  have small : X≤N ∨ Y≤N := by
    by_contra! bad
    rw [cap] at bad
    exact (OuterBlocks.two_blocks hc S ps cd (eq ▸ seed) bad.1 bad.2).not_ge few
  have b : h*s ≤ 2*N := by rcases small with hx|hy <;> omega
  have rle : r≤h*s := rs.trans (Nat.le_mul_of_pos_left _ hpos)
  rw [re,pow_two]
  exact Nat.mul_le_mul b (rle.trans b)
end OuterComposite

namespace OuterPrime
theorem prime_bound {k t q Q : ℕ} (tp : t.Prime) (od : Odd t)
    (qp : q.Prime) (qQ : q ∣ Q)
    (eq : (2^(2^k)+1)*Q=2^(2^k*t)+1) : 2^k*t ≤ q^2 := by
  let B : ℕ := 2^(2^k)
  have bf : 0 < B := by dsimp [B]; positivity
  have aEq : B^t+1=(B+1)*Q := by simpa only [B,← pow_mul] using eq.symm
  have qseed : q ∣ B^t+1 := aEq ▸ dvd_mul_of_dvd_right qQ (B+1)
  have eB : Even B := even_two.pow_of_ne_zero (by positivity)
  have qo : q ≠ 2 := ((eB.pow_of_ne_zero tp.ne_zero).add_one).ne_two_of_dvd_nat qseed
  have q3 : 2 < q := lt_of_le_of_ne qp.two_le qo.symm
  let : Fact q.Prime := ⟨qp⟩
  have qB : ¬ q ∣ B := by
    intro h
    have d := Nat.dvd_sub qseed (dvd_pow h tp.ne_zero)
    simp only [Nat.add_sub_cancel_left] at d
    exact qp.not_dvd_one d
  have Bnz : (B:ZMod q) ≠ 0 := fun h => qB ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have tbound : t ≤ q := by
    have power : (-(B:ZMod q))^t=1 := by
      rw [od.neg_pow]
      have dz : ((B:ZMod q)^t)+1=0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff (B^t+1) q).mpr qseed
      linear_combination -dz
    rcases (Nat.dvd_prime tp).mp (orderOf_dvd_of_pow_eq_one power) with one|all
    · have bneg : -(B:ZMod q)=1 := orderOf_eq_one_iff.mp one
      have base : q ∣ B+1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination -bneg
      have q0 : Q ≠ 0 := by intro e; simp [e] at eq
      have lte := padicValNat.pow_add_pow (p:=q) (x:=B) (y:=1) (qp.odd_of_ne_two qo) base qB od
      rw [one_pow,aEq,padicValNat.mul (by positivity : B+1≠0) q0] at lte
      have pos : 1 ≤ padicValNat q Q := (padicValNat_dvd_iff_le q0).mp (by simpa using qQ)
      have qt : q ∣ t := by
        by_contra hn
        rw [padicValNat.eq_zero_of_not_dvd hn] at lte
        omega
      exact le_of_eq (((Nat.dvd_prime tp).mp qt).resolve_left qp.ne_one).symm
    · have dv := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr Bnz)
      rw [all] at dv
      exact (Nat.le_of_dvd (by omega) dv).trans (by omega)
  have cross : q ∣ (2^t)^(2^k)+1 := by simpa only [B,← pow_mul, Nat.mul_comm t (2^k)] using qseed
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt qp qo cross
  have vpos : 0<v := by
    by_contra! hz
    have vz : v=0 := by omega
    simp only [vz,zero_mul,zero_add] at hv
    omega
  have hle := Nat.le_mul_of_pos_left (2^(k+1)) vpos
  rw [pow_succ] at hv hle
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) tbound
end OuterPrime

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd split_core_sum)
namespace OuterEquivalence

theorem rigidity {a c D : ℕ} (ha : 0<a) (hc : 0<c) (cd : c≤D)
    (S : Finset ℕ) (ps : ∀ q ∈ S, q.Prime)
    (seed : 2^a+1 ∣ c * ∏ p ∈ S, p)
    (few : (S.filter fun p => D<p ∧ p∣(2^a+1)/(2^(2^padicValNat 2 a)+1) ∧
      ¬p∣2^(2^padicValNat 2 a)+1).card ≤ 1)
    (big : (2*(c * ∏ q ∈ Icc 1 D, q))^2 < a) :
    (a.divMaxPow 2 = 1 ∧ (2^a+1)/(2^(2^padicValNat 2 a)+1) = 1) ∨
    ((a.divMaxPow 2).Prime ∧ ((2^a+1)/(2^(2^padicValNat 2 a)+1)).Prime) := by
  let k := padicValNat 2 a
  let t := a.divMaxPow 2
  let F := 2^(2^k)+1
  let Q := (2^a+1)/F
  let B := (c * ∏ q ∈ Icc 1 D, q)
  have A : 2^k*t=a := Nat.pow_padicValNat_mul_divMaxPow .. 
  have od : Odd t := Nat.not_even_iff_odd.mp (fun e => Nat.not_dvd_divMaxPow
    (by decide : 1<2) ha.ne' (even_iff_two_dvd.mp e))
  have eq : F*Q=2^a+1 := Nat.mul_div_cancel' (base_seed_dvd ha)
  change (S.filter fun p => D<p ∧ p∣Q ∧ ¬p∣F).card ≤ 1 at few
  change (2*B)^2<a at big
  change (t=1 ∧ Q=1) ∨ (t.Prime ∧ Q.Prime)
  by_cases one : t=1
  · left
    refine ⟨one,?_⟩
    rw [one,mul_one] at A
    change (2^a+1)/(2^(2^k)+1)=1
    rw [A,Nat.div_self (by positivity)]
  right
  have prime : t.Prime := by
    by_contra np
    have small := OuterComposite.composite_bound (h:=2^k) (t:=t) (N:=B) (by positivity) od one np hc cd S ps
      (by rwa [A]) (by rwa [A]) rfl
    omega
  refine ⟨prime,?_⟩
  have fpos : 0<F := by dsimp [F]; positivity
  have hpos : 0<2^k := by positivity
  have grow : 2^k<a := by
    rw [← A]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt hpos
  have qOne : Q≠1 := by
    intro h
    rw [h,mul_one] at eq
    have pw := Nat.pow_lt_pow_right (by decide : 1<2) grow
    dsimp [F] at eq
    omega
  have qOdd : Odd Q := by
    have both : Odd (F*Q) := eq ▸ (even_two.pow_of_ne_zero ha.ne').add_one
    exact (Nat.odd_mul.mp both).2
  by_contra np
  obtain ⟨r,s,r2,rs,_,_,parts⟩ := OuterComposite.ordered_factors qOdd qOne np
  have largePiece {x : ℕ} (x2 : 2≤x) (dvd : x∣Q) : B<x := by
    have dp := (Nat.minFac_dvd x).trans dvd
    have xp := Nat.minFac_prime (show x≠1 by omega)
    have sm := OuterPrime.prime_bound (k:=k) prime od xp dp (by simpa only [A] using eq)
    rw [A] at sm
    have mx := Nat.le_of_dvd (by omega : 0<x) (Nat.minFac_dvd x)
    by_contra! xb
    have ub : x.minFac≤2*B := by omega
    have := Nat.pow_le_pow_left ub 2
    omega
  have rbig := largePiece r2 (parts ▸ dvd_mul_right r s)
  have sbig := largePiece (r2.trans rs) (parts ▸ dvd_mul_left s r)
  rw [parts] at eq few
  exact (OuterBlocks.two_blocks hc S ps cd (eq ▸ seed) rbig sbig).not_ge few

theorem few_of_prime {D F Q : ℕ} (S : Finset ℕ) (ps : ∀ q ∈ S, q.Prime)
    (pq : Q=1 ∨ Q.Prime) :
    (S.filter fun p => D<p ∧ p∣Q ∧ ¬p∣F).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨pm,_,pd,_⟩ := mem_filter.mp hp
  obtain ⟨qm,_,qd,_⟩ := mem_filter.mp hq
  rcases pq with rfl|pr
  · exact ((ps p pm).not_dvd_one pd).elim
  · exact (((Nat.dvd_prime pr).mp pd).resolve_left (ps p pm).ne_one).trans
      (((Nat.dvd_prime pr).mp qd).resolve_left (ps q qm).ne_one).symm

end OuterEquivalence

open Finset
namespace OuterOrder
theorem progression {k t q : ℕ} (tp : t.Prime) (od : Odd t) (qp : q.Prime)
    (seed : q ∣ 2^(2^k*t)+1) (outside : ¬q ∣ 2^(2^k)+1) : 2*(2^k*t) ∣ q-1 := by
  let B := 2^(2^k)
  have hseed : q ∣ B^t+1 := by simpa only [B,← pow_mul] using seed
  have ev : Even B := even_two.pow_of_ne_zero (by positivity)
  have qo : q ≠ 2 := ((ev.pow_of_ne_zero tp.ne_zero).add_one).ne_two_of_dvd_nat hseed
  let : Fact q.Prime := ⟨qp⟩
  have Bnz : (B:ZMod q) ≠ 0 := by
    intro zero
    have dv := (ZMod.natCast_eq_zero_iff B q).mp zero
    have dd := Nat.dvd_sub hseed (dvd_pow dv tp.ne_zero)
    simp only [Nat.add_sub_cancel_left] at dd
    exact qp.not_dvd_one dd
  have negpow : (-(B:ZMod q))^t=1 := by
    rw [od.neg_pow]
    have dz : ((B:ZMod q)^t)+1=0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (B^t+1) q).mpr hseed
    linear_combination -dz
  have ord : orderOf (-(B:ZMod q))=t := by
    apply ((Nat.dvd_prime tp).mp (orderOf_dvd_of_pow_eq_one negpow)).resolve_left
    intro one
    have z := orderOf_eq_one_iff.mp one
    apply outside
    apply (ZMod.natCast_eq_zero_iff (B+1) q).mp
    push_cast
    linear_combination -z
  have td : t ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr Bnz)
  have cross : q ∣ (2^t)^(2^k)+1 := by simpa only [← pow_mul,Nat.mul_comm t (2^k)] using seed
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt qp qo cross
  have hd : 2^(k+1) ∣ q-1 := by rw [hv,Nat.add_sub_cancel]; exact dvd_mul_left .. 
  have prod := ((Nat.coprime_two_left.mpr od).pow_left (k+1)).mul_dvd_of_dvd_of_dvd hd td
  simpa only [pow_succ,mul_comm (2^k) 2,mul_assoc] using prod
end OuterOrder

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd split_core_sum)

/-- Bound the size of the simple support when the odd part of the exponent is composite. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      a.divMaxPow 2 ≠ 1 → ¬ (a.divMaxPow 2).Prime → S.card ≤ K

/-- At odd prime index, bound the support when the cofactor has a support prime
in the progression one modulo twice the exponent, at most the square root of the cofactor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      (a.divMaxPow 2).Prime →
      (∃ q ∈ S, 2*a ∣ q-1 ∧ q ∣ (2^a+1)/(2^(2^padicValNat 2 a)+1) ∧
        q^2 ≤ (2^a+1)/(2^(2^padicValNat 2 a)+1)) → S.card ≤ K

theorem card_small_a {a A c : ℕ} (ha : 0<a) (hc : Odd c) (S : Finset ℕ) (sm : a≤A)
    (hS : S ⊆ Icc 3 (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))) :
    S.card ≤ (1+2^A)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q))+1 := by
  rw [split_core_sum ha hc] at hS
  have sz := card_le_card hS
  rw [Nat.card_Icc] at sz
  have inc := Nat.mul_le_mul_right (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) sm) 1)
  omega

/-- Both new conditions follow from the original cutoff. The loss of a bounded
range of exponents costs only a bounded number of support primes. -/
theorem converse (orig : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.H2) :
    H1 ∧ H2 := by
  have both (c : ℕ) (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
      ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5≤a → 4≤S.card → K<S.card → S ⊆ Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) → u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S, q) →
      (a.divMaxPow 2=1 ∧ (2^a+1)/(2^(2^padicValNat 2 a)+1)=1) ∨
      ((a.divMaxPow 2).Prime ∧ ((2^a+1)/(2^(2^padicValNat 2 a)+1)).Prime) := by
    obtain ⟨K,D,small⟩ := orig c hc powerful
    let E := max c D
    let A := (2*(c * ∏ q ∈ Icc 1 E, q))^2
    let U := (1+2^A)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q))+1
    refine ⟨max K U,?_⟩
    intro a S b u ha h4 large sub ps bal
    have huge : A<a := by
      by_contra! sm
      have := card_small_a (by omega) hc S sm sub
      change S.card≤U at this
      omega
    apply OuterEquivalence.rigidity (by omega) hc.pos (le_max_left c D) S (fun q h => (ps q h).1)
      (OuterBlocks.seed_balance (by omega) hc S bal) _ huge
    apply le_trans (card_le_card ?_) (small a S ha h4 (by omega) sub ps bal)
    intro q hq
    obtain ⟨mem,qd,rest⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem,lt_of_le_of_lt (le_max_right c D) qd,rest⟩
  constructor
  · intro c hc pw
    obtain ⟨K,rigid⟩ := both c hc pw
    refine ⟨K,?_⟩
    intro a S b u ha h4 sub ps bal one np
    by_contra! big
    rcases rigid a S ha h4 big sub ps bal with h|h
    · exact one h.1
    · exact np h.1
  · intro c hc pw
    obtain ⟨K,rigid⟩ := both c hc pw
    refine ⟨K,?_⟩
    intro a S b u ha h4 sub ps bal tp witness
    by_contra! big
    obtain ⟨q,mem,_,dv,sqle⟩ := witness
    rcases rigid a S ha h4 big sub ps bal with h|h
    · exact tp.ne_one h.1
    · have eq := ((Nat.dvd_prime h.2).mp dv).resolve_left (ps q mem).1.ne_one
      rw [← eq,pow_two] at sqle
      have two := (ps q mem).1.two_le
      nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro composite prime c hc pw
  obtain ⟨J,comp⟩ := composite c hc pw
  obtain ⟨K,pr⟩ := prime c hc pw
  refine ⟨max J K,c,?_⟩
  intro a S b u ha h4 big sub ps bal
  let k := padicValNat 2 a
  let t := a.divMaxPow 2
  let F := 2^(2^k)+1
  let Q := (2^a+1)/F
  have A : 2^k*t=a := Nat.pow_padicValNat_mul_divMaxPow ..
  have od : Odd t := Nat.not_even_iff_odd.mp (fun e => Nat.not_dvd_divMaxPow
    (by decide : 1<2) (by omega : a≠0) (even_iff_two_dvd.mp e))
  have eq : F*Q=2^a+1 := Nat.mul_div_cancel' (base_seed_dvd (by omega))
  change (S.filter fun p => c<p ∧ p∣Q ∧ ¬p∣F).card ≤ 1
  by_cases trivialIndex : t=1
  · apply OuterEquivalence.few_of_prime S (fun q h => (ps q h).1) (Or.inl ?_)
    rw [trivialIndex,mul_one] at A
    change (2^a+1)/(2^(2^k)+1)=1
    rw [A,Nat.div_self (by positivity)]
  have tp : t.Prime := by
    by_contra np
    have := comp a S ha h4 sub ps bal trivialIndex np
    omega
  apply card_le_one_iff.mpr
  intro x y xh yh
  by_contra ne
  obtain ⟨xm,_,xd,xf⟩ := mem_filter.mp xh
  obtain ⟨ym,_,yd,yf⟩ := mem_filter.mp yh
  have xp := (ps x xm).1
  have yp := (ps y ym).1
  have Qpos : 0<Q := Nat.div_pos (Nat.le_of_dvd (by positivity) (base_seed_dvd (by omega : 0<a))) (by dsimp [F]; positivity)
  have m := Nat.le_of_dvd Qpos (((Nat.coprime_primes xp yp).mpr ne).mul_dvd_of_dvd_of_dvd xd yd)
  have make {q : ℕ} (mem : q∈S) (d : q∣Q) (out : ¬q∣F) (sqm : q^2≤Q) : S.card ≤ K := by
    apply pr a S ha h4 sub ps bal tp
    refine ⟨q,mem,?_,d,sqm⟩
    rw [← A]
    apply OuterOrder.progression tp od (ps q mem).1 _ out
    rw [A,← eq]
    exact dvd_mul_of_dvd_right d F
  rcases le_total x y with le|le
  · have := make xm xd xf (by rw [pow_two]; exact (Nat.mul_le_mul_left x le).trans m)
    omega
  · have := make ym yd yf (by rw [pow_two]; exact (Nat.mul_le_mul_right y le).trans m)
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1
