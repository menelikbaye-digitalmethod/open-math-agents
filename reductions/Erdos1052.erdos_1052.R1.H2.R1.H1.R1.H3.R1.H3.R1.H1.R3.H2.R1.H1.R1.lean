import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1
import Mathlib

/-! In the linear case the prime p that supplies q lies above q+1. Maximize over
primes congruent to 1 modulo 3 with odd exponent, starting with p. Every supplier
of the maximizer has even exponent or is a strictly smaller prime of the same
class occurring at least cubically. Quadratic reciprocity excludes a return
edge when the maximizer is 7 modulo 12. Count the full valuation at the
maximizer to separate even supply from supply exclusively by smaller cubes.

Credit: @btrinos. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R1

open Finset ZMod

lemma symbol_of_supply {p t e : ℕ} [Fact p.Prime] (oe : Odd e) (dv : p∣1+t^e) :
    legendreSym p t=legendreSym p (-1) := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have pow : (t:ZMod p)^e = -1 := by linear_combination z
  have nz : ((t:ℤ):ZMod p) ≠ 0 := by
    push_cast
    intro h
    rw [h,zero_pow oe.pos.ne'] at pow
    simpa using pow
  have eq := congrArg (quadraticChar (ZMod p)) pow
  rw [map_pow] at eq
  have eq' : (legendreSym p (t:ℤ))^e = legendreSym p (-1) := by
    simpa only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one] using eq
  rcases legendreSym.eq_one_or_neg_one p nz with h|h
  · simpa [h] using eq'
  · simpa [h,oe.neg_one_pow] using eq'

lemma no_return {p t e f : ℕ} (pp : p.Prime) (tp : t.Prime) (p4 : p%4=3)
    (t2 : t≠2) (oe : Odd e) (of' : Odd f) (dv : p∣1+t^f) : ¬t∣1+p^e := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact t.Prime := ⟨tp⟩
  intro back
  have a := symbol_of_supply of' dv
  have b := symbol_of_supply oe back
  rw [legendreSym.at_neg_one (p:=p) (by omega),χ₄_nat_three_mod_four p4] at a
  rw [legendreSym.at_neg_one t2] at b
  have to' := Nat.odd_iff.mp (tp.odd_of_ne_two t2)
  by_cases t4 : t%4=1
  · rw [χ₄_nat_one_mod_four t4] at b
    have reciprocity := legendreSym.quadratic_reciprocity_one_mod_four (p:=t) (q:=p) t4 (by omega)
    omega
  · have tm : t%4=3 := by omega
    rw [χ₄_nat_three_mod_four tm] at b
    have reciprocity := legendreSym.quadratic_reciprocity_three_mod_four (p:=p) (q:=t) p4 tm
    omega

lemma odd_of_supply {p t f : ℕ} (pp : p.Prime) (p4 : p%4=3) (dv : p∣1+t^f) : Odd f := by
  letI : Fact p.Prime := ⟨pp⟩
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  rw [hk,pow_add] at z
  exact ZMod.exists_sq_eq_neg_one_iff.mp (show IsSquare (-1 : ZMod p) from ⟨(t:ZMod p)^k,by linear_combination -z⟩) p4

lemma supply_class {n m q t : ℕ} (mn : m∈n.primeFactors) (me : Odd (n.factorization m)) (m3 : m%3=1)
    (highest : ∀ u∈n.primeFactors,u%3=1 → Odd (n.factorization u) → u ≤ m)
    (qe : n.factorization q=1) (uniq : ∀ u∈n.primeFactors,u%3=2 → n.factorization u%2=1 → u=q)
    (three : n.factorization 3=1) (two : Even (n.factorization 2)) (qm : q+1 < m)
    (mt : t∈n.primeFactors) (dv : m∣1+t^n.factorization t) :
    (Even (n.factorization t) ∧ m%12=1 ∧ t^2∣n) ∨
    (t < m ∧ t%3=1 ∧ Odd (n.factorization t) ∧ t^3∣n ∧
      ¬m∣1+t ∧ (m%12=7 → ¬t∣1+m^n.factorization m)) := by
  have mp := Nat.prime_of_mem_primeFactors mn
  have tp := Nat.prime_of_mem_primeFactors mt
  have nz := (Nat.mem_primeFactors.mp mt).2.2
  have pos := tp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mt)
  have mo := Nat.odd_iff.mp (mp.odd_of_ne_two (by omega))
  by_cases te : Even (n.factorization t)
  · have mm : m%4≠3 := fun h => (Nat.not_odd_iff_even.mpr te) (odd_of_supply mp h dv)
    exact Or.inl ⟨te,by omega,(tp.pow_dvd_iff_le_factorization nz).mpr (by have := Nat.even_iff.mp te; omega)⟩
  have ot := Nat.not_even_iff_odd.mp te
  have t2 : t≠2 := by rintro rfl; exact te two
  have t3 : t≠3 := by
    rintro rfl
    rw [three,pow_one] at dv
    have small := Nat.le_of_dvd (by decide : 0<1+3) dv
    have := mp.two_le
    have ns : m≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ mp)
    omega
  have tq : t≠q := by
    rintro rfl
    rw [qe,pow_one] at dv
    have := Nat.le_of_dvd (by omega : 0<1+t) dv
    omega
  have tm : t%3=1 := by
    have no0 : t%3≠0 := fun h => t3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)
    by_contra h
    exact tq (uniq t mt (by omega) (Nat.odd_iff.mp ot))
  have ne : t≠m := by
    rintro rfl
    exact tp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self t pos.ne')).mp dv)
  have lt := lt_of_le_of_ne (highest t mt tm ot) ne
  have to' := Nat.odd_iff.mp (tp.odd_of_ne_two t2)
  have nonlin : ¬m∣1+t := by intro h; have := Nat.le_of_dvd (by omega : 0<1+t) h; omega
  have e3 : 3≤n.factorization t := by
    have ne1 : n.factorization t≠1 := by intro h; rw [h,pow_one] at dv; exact nonlin dv
    have := Nat.odd_iff.mp ot
    omega
  exact Or.inr ⟨lt,tm,ot,(tp.pow_dvd_iff_le_factorization nz).mpr e3,nonlin,
    fun h => no_return mp tp (by omega) t2 me ot dv⟩

lemma restrict_supply {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mn : m∈n.primeFactors)
    (m2 : m≠2) (P : ℕ → Prop) [DecidablePred P]
    (ok : ∀ t∈n.primeFactors,m∣1+t^n.factorization t → P t) :
    n.factorization m = ∑ t∈n.primeFactors.filter P, (1+t^n.factorization t).factorization m := by
  have mp := Nat.prime_of_mem_primeFactors mn
  have count := congrArg (fun x : ℕ => x.factorization m)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  change (∏ t∈n.primeFactors,(1+t^n.factorization t)).factorization m=(2*n).factorization m at count
  rw [Nat.factorization_prod_apply (fun t _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm m2),zero_add] at count
  rw [←count]
  symm
  apply sum_subset (filter_subset _ _)
  intro t mt outside
  apply Nat.factorization_eq_zero_of_not_dvd
  intro dv
  exact outside (mem_filter.mpr ⟨mt,ok t mt dv⟩)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k ∧
          ∃ m ∈ n.primeFactors, p ≤ m ∧ m%3=1 ∧ Odd (n.factorization m) ∧
            (∀ u∈n.primeFactors,u%3=1 → Odd (n.factorization u) → u ≤ m) ∧
            m%12=1 ∧ (∃ t∈n.primeFactors, Even (n.factorization t) ∧ t^2∣n ∧ m∣1+t^n.factorization t ∧
              ∀ j : ℕ, 2^j ∣ n.factorization t → 2^(j+1) ∣ m-1) ∧
            n.factorization m =
              ∑ t∈n.primeFactors.filter (fun t => (Even (n.factorization t) ∧ t^2∣n) ∨ (t < m ∧ t%3=1 ∧ Odd (n.factorization t) ∧ t^3∣n ∧ ¬m∣1+t ∧ (m%12=7 → ¬t∣1+m^n.factorization m))),
                (1+t^n.factorization t).factorization m))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k ∧
          ∃ m ∈ n.primeFactors, p ≤ m ∧ m%3=1 ∧ Odd (n.factorization m) ∧
            (∀ u∈n.primeFactors,u%3=1 → Odd (n.factorization u) → u ≤ m) ∧
            (∀ t∈n.primeFactors, Even (n.factorization t) → ¬m∣1+t^n.factorization t) ∧
            (∃ t∈n.primeFactors, (t < m ∧ t%3=1 ∧ Odd (n.factorization t) ∧ t^3∣n ∧ ¬m∣1+t ∧ (m%12=7 → ¬t∣1+m^n.factorization m)) ∧ m∣1+t^n.factorization t) ∧
            n.factorization m =
              ∑ t∈n.primeFactors.filter (fun t => (t < m ∧ t%3=1 ∧ Odd (n.factorization t) ∧ t^3∣n ∧ ¬m∣1+t ∧ (m%12=7 → ¬t∣1+m^n.factorization m))),
                (1+t^n.factorization t).factorization m))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS card bad three parity ex cover
  obtain ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,k,lin,k4,qk⟩ := ex
  have qp : q+1<p := by
    have lb : 4≤k := by omega
    have sz := Nat.mul_le_mul_left q lb
    omega
  let T := n.primeFactors.filter (fun u => u%3=1 ∧ Odd (n.factorization u))
  have hp : p∈T := mem_filter.mpr ⟨mp,p3,Nat.odd_iff.mpr pe⟩
  let m := T.max' ⟨p,hp⟩
  have mm : m∈T := max'_mem _ _
  obtain ⟨mn,m3,me⟩ := mem_filter.mp mm
  have highest (u : ℕ) (mu : u∈n.primeFactors) (hu : u%3=1) (oe : Odd (n.factorization u)) : u ≤ m :=
    le_max' T u (mem_filter.mpr ⟨mu,hu,oe⟩)
  have pm := highest p mp p3 (Nat.odd_iff.mpr pe)
  have m2 : m≠2 := by omega
  have two : Even (n.factorization 2) := Nat.even_iff.mpr (by rwa [Nat.factorization_def _ Nat.prime_two])
  have cl := fun t (mt : t∈n.primeFactors) (dv : m∣1+t^n.factorization t) =>
    supply_class mn me m3 highest qe uniq three two (by omega : q+1 < m) mt dv
  let small := fun t : ℕ => (t < m ∧ t%3=1 ∧ Odd (n.factorization t) ∧ t^3∣n ∧ ¬m∣1+t ∧ (m%12=7 → ¬t∣1+m^n.factorization m))
  by_cases exEven : ∃ t∈n.primeFactors, Even (n.factorization t) ∧ m∣1+t^n.factorization t
  · obtain ⟨t,mt,te,dv⟩ := exEven
    have right := (cl t mt dv).resolve_right (fun h => (Nat.not_odd_iff_even.mpr te) h.2.2.1)
    have positive := (Nat.prime_of_mem_primeFactors mt).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mt)
    have orders := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.two_order (Nat.prime_of_mem_primeFactors mn) m2 positive.ne' dv
    have count := restrict_supply hn mn m2 (fun t => (Even (n.factorization t) ∧ t^2∣n) ∨ small t) (by
      intro u mu du
      rcases cl u mu du with h|h
      · exact Or.inl ⟨h.1,h.2.2⟩
      · exact Or.inr h)
    have h := hA n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,k,lin,k4,qk,
       m,mn,pm,m3,me,highest,right.2.1,⟨t,mt,te,right.2.2,dv,orders⟩,count⟩ cover
    omega
  · have noEven (t : ℕ) (mt : t∈n.primeFactors) (te : Even (n.factorization t)) (dv : m∣1+t^n.factorization t) :
        False := exEven ⟨t,mt,te,dv⟩
    have onlySmall (t : ℕ) (mt : t∈n.primeFactors) (dv : m∣1+t^n.factorization t) : small t :=
      (cl t mt dv).resolve_left (fun h => noEven t mt h.1 dv)
    have count := restrict_supply hn mn m2 small onlySmall
    have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mn) 2
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hd
    obtain ⟨t,mt,dv⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_of_mem_primeFactors mn).prime _).mp hd
    have h := hB n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,k,lin,k4,qk,
       m,mn,pm,m3,me,highest,noEven,⟨t,mt,onlySmall t mt dv,dv⟩,count⟩ cover
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R1
