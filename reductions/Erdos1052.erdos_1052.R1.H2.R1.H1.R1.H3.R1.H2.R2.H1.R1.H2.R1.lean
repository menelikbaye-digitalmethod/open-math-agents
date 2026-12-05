import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Prime-power orders in the binary index and a single exceptional exponential equation

Every prime power of index above the small-prime cutoff produces a binary prime
of exactly twice that order. All ordinary witnesses may be treated by one uniform
order estimate. A repeated prime can hide only one order. A missing higher power
is controlled by the preceding layer, leaving only a first power whose entire
non-three factor is an odd power of the second repeated prime.

The squarefree cyclotomic factors also have witnesses of residue 19 modulo 24.
Their distinct successors consume a bounded number of copies of the two repeated
primes, including the contributions already spent in the binary component.
-/

/- Primitive binary witnesses for squarefree products of index primes. -/
namespace SquarefreeWitness
open Polynomial
open scoped BigOperators

theorem residue (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p≠2) :
    (cyclotomic (2 * ∏ p ∈ T, p) (ZMod 8)).eval 2 = 3 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [cyclotomic_two]; decide
  | @insert p T hp ih =>
    have ⟨hpp,hp2⟩ := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT' q hq).1.pos)
    have hn : ¬ p ∣ 2 * ∏ q ∈ T, q := by
      intro hd
      rcases hpp.dvd_mul.mp hd with hh | hh
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hh)
      obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hh
      exact hp (((Nat.prime_dvd_prime_iff_eq hpp (hT' q hq).1).mp hpq) ▸ hq)
    have hc := congrArg (Polynomial.eval (2 : ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul hpp hn (ZMod 8))
    rw [expand_eval,eval_mul,ih hT'] at hc
    have hp3 := hpp.two_le
    have hpow : (2 : ZMod 8)^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p by omega)
      rw [hk,pow_add,show (2:ZMod 8)^3=0 by decide, zero_mul]
    rw [hpow, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)] at hc
    rw [Finset.prod_insert hp,show 2*(p*∏ q ∈ T,q)=(2*∏ q ∈ T,q)*p by ring]
    calc
      _ = ((cyclotomic ((2*∏ q ∈ T,q)*p) (ZMod 8)).eval 2*3)*3 := by
        rw [mul_assoc _ (3:ZMod 8) 3,show (3:ZMod 8)*3=1 by decide,mul_one]
      _ = 3 := by rw [←hc,one_mul]

theorem absolute_residue (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p≠2) :
    ((cyclotomic (2 * ∏ p ∈ T,p) ℤ).eval 2).natAbs % 8=3 := by
  let m := 2*∏ p ∈ T,p
  have hpos := cyclotomic_pos' m (show (1:ℤ)<2 by decide)
  have hh := cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom (ZMod 8))
  have hh' : (((cyclotomic m ℤ).eval 2 : ℤ) : ZMod 8) = 3 := by
    simpa [m] using hh.symm.trans (by simpa [m] using residue T hT)
  have hn : (((cyclotomic m ℤ).eval 2).natAbs : ZMod 8)=3 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hpos]
    exact hh'
  have := congrArg ZMod.val hn
  rw [ZMod.val_natCast] at this
  exact this

end SquarefreeWitness
namespace SquarefreeWitness

theorem prime_three_mod_four {u : ℕ} (hu : u%4=3) :
    ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q∣u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    let p:=u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p∣u := Nat.minFac_dvd u
    by_cases h3 : p%4=3
    · exact ⟨p,hp,h3,hpd⟩
    have hp2 : p≠2 := by rintro he; rw [he] at hpd; omega
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hp1 : p%4=1 := by omega
    have hprod := Nat.div_mul_cancel hpd
    have hq : (u/p)%4=3 := by
      have hm := congrArg (fun v : ℕ => v%4) hprod
      simpa only [Nat.mul_mod, hp1,mul_one,Nat.mod_mod,hu] using hm
    obtain ⟨q,hqp,hq3,hqd⟩ := ih (u/p) (Nat.div_lt_self (by omega) hp.one_lt) hq
    exact ⟨q,hqp,hq3,hqd.trans (Nat.div_dvd_of_dvd hpd)⟩

theorem root_of_double_order {q m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (ho : orderOf (2:ZMod q)=2*m) : q∣2^m+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2:ZMod q)^m ≠ 1 := by
    intro hh
    have hd := orderOf_dvd_of_pow_eq_one hh
    rw [ho] at hd
    have := Nat.le_of_dvd hm hd
    omega
  have hOne : ((2:ZMod q)^m)^2=1 := by
    rw [← pow_mul,mul_comm m 2,← ho,pow_orderOf_eq_one]
  have neg : (2:ZMod q)^m= -1 := (sq_eq_one_iff.mp hOne).resolve_left hn
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [neg,neg_add_cancel]

end SquarefreeWitness

namespace TenthOrder

theorem factor_classes {d q : ℕ} (hd : Odd d) (hq : q.Prime) (hq2 : q≠2)
    (hdiv : q ∣ 2^d+1) : q%8=1 ∨ q%8=3 := by
  let : Fact q.Prime := ⟨hq⟩
  have hneg : (2 : ZMod q)^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨k,hk⟩ := hd
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  refine ⟨(2 : ZMod q)^(k+1),?_⟩
  rw [←pow_two,←pow_mul,show (k+1)*2=d+1 by omega,pow_succ,hneg]
  ring

end TenthOrder

namespace TenthCycloOrder
open Polynomial

theorem root_mod {q m : ℕ} (hd : q ∣ ((cyclotomic m ℤ).eval 2).natAbs) :
    IsRoot (cyclotomic m (ZMod q)) 2 := by
  have he := cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom (ZMod q))
  rw [IsRoot.def]
  change (cyclotomic m (ZMod q)).eval 2 = 0
  rw [show (2:ZMod q)=(Int.castRingHom (ZMod q)) (2:ℤ) by simp,he]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact Int.dvd_natAbs.mp (by exact_mod_cast hd)

private theorem bad_characteristic {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hskip : q ∉ T) :
    ¬ q ∣ 2*∏ p ∈ T,p := by
  intro h
  rcases hq.dvd_mul.mp h with h2 | hprod
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  · obtain ⟨p,hp,hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
    exact hskip (((Nat.prime_dvd_prime_iff_eq hq (hT p hp)).mp hqp) ▸ hp)

theorem order_erase {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime)
    (hd : q ∣ ((cyclotomic (2*∏ p ∈ T,p) ℤ).eval 2).natAbs) :
    orderOf (2:ZMod q) = 2*∏ p ∈ T.erase q,p := by
  let : Fact q.Prime := ⟨hq⟩
  have hn := bad_characteristic hq hq2 (T.erase q)
    (fun p hp => hT p (Finset.mem_of_mem_erase hp)) (Finset.notMem_erase _ _)
  let : NeZero ((2*∏ p ∈ T.erase q,p : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) hn
  have hr := root_mod hd
  suffices hp : IsPrimitiveRoot (2:ZMod q) (2*∏ p ∈ T.erase q,p) from hp.eq_orderOf.symm
  by_cases hm : q ∈ T
  · have hmul : 2*∏ p ∈ T,p = (2*∏ p ∈ T.erase q,p)*q := by
      rw [← Finset.mul_prod_erase T (fun p : ℕ => p) hm]
      ac_rfl
    rw [hmul, cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod q) hn, IsRoot.def, eval_pow] at hr
    apply isRoot_cyclotomic_iff.mp
    exact eq_zero_of_pow_eq_zero hr
  · rw [Finset.erase_eq_of_notMem hm] at hn ⊢
    let : NeZero ((2*∏ p ∈ T,p : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) hn
    exact isRoot_cyclotomic_iff.mp hr

end TenthCycloOrder
namespace FiveIndexWitness
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem prime_products {v : ℕ} (hv : v*v%12=1) (n : ℕ) (hn : n≠0)
    (hall : ∀ q : ℕ, q.Prime → q∣n → q%12=1 ∨ q%12=v) :
    n%12=1 ∨ n%12=v := by
  induction n using induction_on_primes with
  | zero => exact (hn rfl).elim
  | one => left; decide
  | prime_mul p n hp ih =>
    have h1 := hall p hp (dvd_mul_right _ _)
    have h2 := ih (by rintro rfl; simp at hn) (fun q hq hd => hall q hq (dvd_mul_of_dvd_right hd _))
    rw [Nat.mul_mod]
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2]
    · left; decide
    · right; rw [one_mul,←h2,Nat.mod_mod]
    · right; rw [mul_one,←h1,Nat.mod_mod]
    · left; exact hv

theorem divisor_seven {B y : ℕ} (hB : B%12=7)
    (hu : ∀ q : ℕ, q.Prime → q∣B → q%3=2 → q=y) :
    ∃ q, q.Prime ∧ q∣B ∧ q%12=7 := by
  by_contra! h
  have opts (q : ℕ) (hp : q.Prime) (hd : q∣B) : q%12=1 ∨ (q=y ∧ (q%12=5 ∨ q%12=11)) := by
    have h2 : ¬ 2∣q := fun v => by have := v.trans hd; omega
    have h3 : ¬ 3∣q := fun v => by have := v.trans hd; omega
    have hh := h q hp hd
    by_cases r : q%3=2
    · exact Or.inr ⟨hu q hp hd r,by omega⟩
    · exact Or.inl (by omega)
  by_cases hv : y%12=5 ∨ y%12=11
  · have hvv : (y%12)*(y%12)%12=1 := by rcases hv with h|h <;> rw [h]
    have hr := prime_products hvv B (by omega) (fun q hp hd => by rcases opts q hp hd with h | ⟨rfl,_⟩; exact Or.inl h; exact Or.inr rfl)
    omega
  · have hr := prime_products (v:=1) (by decide) B (by omega) (fun q hp hd => by
      rcases opts q hp hd with h | ⟨rfl,h⟩
      · exact Or.inl h
      · exact (hv h).elim)
    omega

end FiveIndexWitness

namespace FiveCyclo
open Polynomial
private theorem mod_three (T : Finset ℕ) (hT : ∀ p∈T, p.Prime ∧ p%3=1) (hne : T.Nonempty) :
    (cyclotomic (2*∏p∈T,p) (ZMod 3)).eval 2 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at hne
  | @insert p T hp ih =>
    obtain ⟨hpp,hp3⟩ := hT p (Finset.mem_insert_self _ _)
    have hp2 : p≠2 := by omega
    have hpo := hpp.odd_of_ne_two hp2
    have h6 : p%6=1 := by have := Nat.odd_iff.mp hpo; omega
    have hT' := fun q (hq:q∈T) => hT q (Finset.mem_insert_of_mem hq)
    have nd : ¬p∣2*∏q∈T,q := by
      intro h
      rcases hpp.dvd_mul.mp h with h|h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
      obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
      exact hp (((Nat.prime_dvd_prime_iff_eq hpp (hT' q hq).1).mp hpq) ▸ hq)
    rw [Finset.prod_insert hp,show 2*(p*∏q∈T,q)=(2*∏q∈T,q)*p by ring]
    by_cases hE : T=∅
    · subst T
      simp only [Finset.prod_empty,mul_one]
      have nd' : ¬p∣2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
      have eq := congrArg (Polynomial.eval (2 : ℤ)) (cyclotomic_expand_eq_cyclotomic_mul (n:=2) hpp nd' ℤ)
      rw [expand_eval,eval_mul,cyclotomic_two] at eq
      simp only [eval_add,eval_X,eval_one] at eq
      have eh := congrArg (fun x:ℤ => (x:ZMod 9)) eq
      push_cast at eh
      have hx : p=6*(p/6)+1 := by omega
      rw [hx,pow_succ,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,one_mul] at eh
      have hv := congrArg ZMod.val eh
      rw [show ((2:ZMod 9)+1)=3 by decide, ZMod.val_mul] at hv
      change 3 = (((cyclotomic (2*(6*(p/6)+1)) ℤ).eval 2 : ℤ):ZMod 9).val * 3 % 9 at hv
      rw [←hx] at hv
      let z := (cyclotomic (2*p) ℤ).eval 2
      have hz : z%3=1 := by
        have hh := ZMod.val_intCast (n:=9) z
        change 3 = (z:ZMod 9).val * 3 % 9 at hv
        omega
      have ev := cyclotomic.eval_apply (2:ℤ) (2*p) (Int.castRingHom (ZMod 3))
      have heq : (z:ZMod 3)=1 := by
        have hr : z ≡ 1 [ZMOD 3] := by change z%3=1%3; omega
        simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hr
      simpa [z] using ev.trans heq
    · have hv := ih hT' (Finset.nonempty_iff_ne_empty.mpr hE)
      have eq := congrArg (Polynomial.eval (2:ZMod 3)) (cyclotomic_expand_eq_cyclotomic_mul hpp nd (ZMod 3))
      rw [expand_eval,eval_mul,hv,mul_one] at eq
      have twop : (2:ZMod 3)^p = 2 := by change (-1:ZMod 3)^p = -1; exact hpo.neg_one_pow
      rw [twop,hv] at eq
      exact eq.symm

theorem absolute_three (T : Finset ℕ) (hT : ∀ p∈T, p.Prime ∧ p%3=1) (hne : T.Nonempty) :
    ((cyclotomic (2*∏p∈T,p) ℤ).eval 2).natAbs%3=1 := by
  let d := 2*∏p∈T,p
  have hpos := cyclotomic_pos' d (show (1:ℤ)<2 by decide)
  have he := cyclotomic.eval_apply (2:ℤ) d (Int.castRingHom (ZMod 3))
  have hh : (((cyclotomic d ℤ).eval 2 : ℤ) : ZMod 3) = 1 := by
    simpa [d] using he.symm.trans (by simpa [d] using mod_three T hT hne)
  have hz : (((cyclotomic d ℤ).eval 2).natAbs : ZMod 3)=1 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hpos]; exact hh
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  exact hv
end FiveCyclo



namespace FiveFamily
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)

theorem shell_witness {n a y : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (heq : a=padicValNat 2 n) (hSy : S=({5,y}:Finset ℕ)) (ha : a%6=1)
    (hi : ∀ p : ℕ, p.Prime → p∣a → p%3=1)
    (hs : ∀ q∈n.primeFactors, q≠2 → q≠3 → q∉S → q%3=1)
    (hT : T⊆a.primeFactors) (hne : T.Nonempty) :
    ∃ q : ℕ, q.Prime ∧ q∈n.primeFactors ∧ q%24=19 ∧ q∣2^a+1 ∧
      orderOf (2:ZMod q)=2*∏p∈T.erase q,p := by
  classical
  let C := ((cyclotomic (2*∏p∈T,p) ℤ).eval 2).natAbs
  have hodd : Odd a := Nat.odd_iff.mpr (by omega)
  have ht (p:ℕ) (hp:p∈T) : p.Prime ∧ p%3=1 := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp (hT hp)
    exact ⟨pr,hi p pr hd⟩
  have ht2 (p:ℕ) (hp:p∈T) : p.Prime ∧ p≠2 := ⟨(ht p hp).1,by have := (ht p hp).2; omega⟩
  have h8 : C%8=3 := SquarefreeWitness.absolute_residue T ht2
  have h3 : C%3=1 := FiveCyclo.absolute_three T ht hne
  have binary {q:ℕ} (hp:q.Prime) (hd:q∣C) :
      q∣2^a+1 ∧ orderOf (2:ZMod q)=2*∏p∈T.erase q,p := by
    have hq2 : q≠2 := by rintro rfl; omega
    have hord := TenthCycloOrder.order_erase hp hq2 T (fun p hp => (ht p hp).1) hd
    let d := ∏ p ∈ T.erase q,p
    have hpos : 0 < d := Finset.prod_pos fun p hh => (ht p (Finset.mem_of_mem_erase hh)).1.pos
    have hd0 : q∣2^d+1 := SquarefreeWitness.root_of_double_order hp hpos hord
    have ddiv : d∣a := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      ((Finset.erase_subset q T).trans hT)).trans (Nat.prod_primeFactors_dvd a)
    obtain ⟨k,hk⟩ := ddiv
    have hkodd := (Nat.odd_mul.mp (hk ▸ hodd)).2
    have lift := hkodd.nat_add_dvd_pow_add_pow (2^d) 1
    rw [one_pow,←pow_mul,←hk] at lift
    exact ⟨hd0.trans lift,hord⟩
  have hmem {q:ℕ} (hq:q.Prime) (hd:q∣C) : q∈n.primeFactors := by
    have hq2 : q≠2 := by rintro rfl; omega
    have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have dv := (binary hq hd).1
    exact Nat.mem_primeFactors.mpr ⟨hq,(cop2 hq hq2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn ht (by rw [fact2_eq,add_comm,←heq]; exact dv)),hn.2.ne'⟩
  have huq (q:ℕ) (hq:q.Prime) (hd:q∣C) (h:q%3=2) : q=y := by
    have hq2 : q≠2 := by rintro rfl; omega
    have qS : q∈S := by by_contra H; have := hs q (hmem hq hd) hq2 (by omega) H; omega
    rw [hSy] at qS
    rcases Finset.mem_insert.mp qS with rfl|h
    · have := TenthOrder.factor_classes hodd hq hq2 (binary hq hd).1
      omega
    · exact Finset.mem_singleton.mp h
  obtain ⟨q,hq,hqd,r⟩ := FiveIndexWitness.divisor_seven (B:=C) (by omega) huq
  have hl := binary hq hqd
  have := TenthOrder.factor_classes hodd hq (by omega) hl.1
  exact ⟨q,hq,hmem hq hqd,by omega,hl⟩

end FiveFamily

/- A distinct binary witness uses at least one unit of odd valuation at a repeated prime,
unless the witness itself is the second repeated prime. -/
namespace BinaryWitnessBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_quot_mod two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

-- Exact total valuation of the unitary components, as in desk note #210553.
private theorem total {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z≠2) :
    ∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization z = n.factorization z := by
  have eq := congrArg (fun x : ℕ => x.factorization z) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod (g:=fun p : ℕ => 1+p^n.factorization p)
    (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne hz,zero_add] at eq
  exact eq

private theorem one_charge {n q z : ℕ} (hz:z.Prime) (div:z∣1+q^n.factorization q) :
    1 ≤ (1+q^n.factorization q).factorization z :=
  (hz.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using div)

private theorem partial_sum {n z : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz:z≠2) (hs:T⊆n.primeFactors) :
    ∑ q∈T,(1+q^n.factorization q).factorization z ≤ n.factorization z := by
  rw [←total hn hz]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

/-- A common prime of the binary exponent and its unitary component repeats. This is the
common-prime lift also used in the reduction on the neighbouring index branch. -/
private theorem intersection {n q : ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (hp:q.Prime)
    (q2:q≠2) (dv:q∣padicValNat 2 n) (src:q∣2^(padicValNat 2 n)+1) : q^2∣n := by
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := dv
  have eq := (ZMod.natCast_eq_zero_iff _ q).mpr src
  push_cast at eq
  rw [hk,mul_comm q k,pow_mul,ZMod.pow_card] at eq
  have old : q∣2^k+1 := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; exact eq)
  obtain ⟨T,hT,modT⟩ := exists_quot_mod (z:=2^k) (hp.odd_of_ne_two q2)
  have qT : q∣T := Nat.dvd_of_mod_eq_zero ((show T%q=q%q from Nat.ModEq.of_dvd old modT).trans (Nat.mod_self q))
  have sq : q^2∣2^(padicValNat 2 n)+1 := by
    rw [hk,mul_comm q k,pow_mul,Nat.add_comm _ 1,hT,pow_two]
    exact Nat.mul_dvd_mul old qT
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  exact ((cop2 hp q2).pow_left 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn two
    (by rw [fact2_eq,add_comm]; exact sq))


namespace TenthCount

theorem count_values {U Q : Finset ℕ} (f : ℕ → ℕ) (hU : ∀ p ∈ U, p.Prime)
    (hw : ∀ T ⊆ U, ∃ q ∈ Q, f q = 2*∏ p∈T.erase q,p) :
    2^U.card ≤ Q.card + (Q∩U).card := by
  classical
  let index (T : Finset ℕ) := 2*∏ p∈T,p
  have hinj : Set.InjOn index (U.powerset : Set (Finset ℕ)) := by
    intro T hT V hV hEq
    have hTE : T⊆U := Finset.mem_powerset.mp hT
    have hVE : V⊆U := Finset.mem_powerset.mp hV
    have hm : (∏ p∈T,p) = ∏ p∈V,p := by
      change 2*(∏ p∈T,p)=2*∏ p∈V,p at hEq
      omega
    have h1 := Nat.primeFactors_prod (s:=T) (fun p hp => hU p (hTE hp))
    have h2 := Nat.primeFactors_prod (s:=V) (fun p hp => hU p (hVE hp))
    rw [←h1,hm,h2]
  have hsub : U.powerset.image index ⊆ Q.image f ∪ (Q∩U).image (fun q => q*f q) := by
    intro x hx
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hx
    have hTU := Finset.mem_powerset.mp hT
    obtain ⟨q,hq,hord⟩ := hw T hTU
    by_cases he : q ∈ T
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨q,Finset.mem_inter.mpr ⟨hq,hTU he⟩,?_⟩
      rw [hord,show index T = 2*(q*∏p∈T.erase q,p) by
        dsimp [index]
        rw [Finset.mul_prod_erase T (fun p : ℕ => p) he]]
      ac_rfl
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨q,hq,by simpa only [index,Finset.erase_eq_of_notMem he] using hord⟩
  calc
    2^U.card = (U.powerset.image index).card := by rw [Finset.card_image_of_injOn hinj,Finset.card_powerset]
    _ ≤ (Q.image f ∪ (Q∩U).image (fun q => q*f q)).card := Finset.card_le_card hsub
    _ ≤ (Q.image f).card + ((Q∩U).image (fun q => q*f q)).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le

theorem count_orders {U Q : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hw : ∀ T ⊆ U, ∃ q ∈ Q, orderOf (2:ZMod q) = 2*∏ p∈T.erase q,p) :
    2^U.card ≤ Q.card + (Q∩U).card := count_values (fun q => orderOf (2:ZMod q)) hU hw

end TenthCount
private theorem supply {n y q : ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (simpleRes : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (hm:q∈n.primeFactors) (h19:q%24=19) (ne:q≠y) :
    5∣1+q^n.factorization q ∨ y%3=2 ∧ y∣1+q^n.factorization q := by
  have qp := Nat.prime_of_mem_primeFactors hm
  have sq : ¬q^2∣n := fun h => (show q∉({5,y}:Finset ℕ) by simp [ne,show q≠5 by omega])
    ((hS q).mpr ⟨qp,by omega,h⟩)
  have lt := mt (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr sq
  have pos := fact_pos hm
  have eq : n.factorization q=1 := by omega
  rw [eq,pow_one,add_comm]
  obtain ⟨z,zp,zd,zm⟩ := exists_prime_mod3 ((q+1)/4) (by omega)
  have z2 : z≠2 := by rintro rfl; omega
  have d : z∣q+1 := zd.trans (Nat.div_dvd_of_dvd (by omega : 4∣q+1))
  have zn := (cop2 zp z2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hm (by rwa [eq,pow_one,add_comm]))
  have zmem : z∈({5,y}:Finset ℕ) := by
    by_contra h
    have := simpleRes z (Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩) z2 (by omega) h
    omega
  rcases Finset.mem_insert.mp zmem with rfl|h
  · exact Or.inl d
  · obtain rfl := Finset.mem_singleton.mp h
    exact Or.inr ⟨zm,d⟩

private theorem charge {n y k : ℕ} {C : Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hy:y.Prime) (y2:y≠2) (cut:2∉C) (mem:C⊆n.primeFactors)
    (src : ∀q∈C, 5∣1+q^n.factorization q ∨ y%3=2 ∧ y∣1+q^n.factorization q)
    (reserve : y%3=2 → y^k∣1+2^n.factorization 2) :
    C.card + (if y%3=2 then k else 0) ≤ n.factorization 5 + (if y%3=2 then n.factorization y else 0) := by
  classical
  have five : Nat.Prime 5 := by decide
  by_cases ry:y%3=2
  · rw [if_pos ry,if_pos ry]
    have one (q : ℕ) (hq:q∈C) : 1 ≤ (1+q^n.factorization q).factorization 5 +
        (1+q^n.factorization q).factorization y := by
      rcases src q hq with hd|⟨_,hd⟩
      · exact (one_charge five hd).trans (Nat.le_add_right _ _)
      · exact (one_charge hy hd).trans (Nat.le_add_left _ _)
    have hc := Finset.sum_le_sum one
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_add_distrib] at hc
    have hyk := (hy.pow_dvd_iff_le_factorization (by positivity)).mp (reserve ry)
    have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have by' := partial_sum (T:=insert 2 C) hn y2 (Finset.insert_subset h2 mem)
    rw [Finset.sum_insert cut] at by'
    have bf := partial_sum (z:=5) hn (by decide) mem
    omega
  · rw [if_neg ry,if_neg ry,add_zero,add_zero]
    have one (q : ℕ) (hq:q∈C) : 1≤(1+q^n.factorization q).factorization 5 :=
      one_charge five ((src q hq).resolve_right (fun h => ry h.1))
    simpa using (Finset.sum_le_sum one).trans (partial_sum hn (by decide) mem)

theorem squarefree_budget {n y k : ℕ} {R : Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (indexRes : ∀p : ℕ,p.Prime → p∣padicValNat 2 n → p%3=1)
    (simpleRes : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (witness : ∀ T ⊆ (padicValNat 2 n).primeFactors, T.Nonempty →
      ∃ q : ℕ, q.Prime ∧ q∈n.primeFactors ∧ q%24=19 ∧ q∣2^(padicValNat 2 n)+1 ∧
        orderOf (2:ZMod q)=2*∏p∈T.erase q,p)
    (hR : ∀q∈R,q∈n.primeFactors ∧ q≠2 ∧ (q%24≠19 ∨ ¬q∣2^(padicValNat 2 n)+1)
      ∧ 5∣1+q^n.factorization q)
    (reserve : y%3=2 → y^k∣1+2^n.factorization 2) :
    2^(padicValNat 2 n).primeFactors.card + R.card + (if y%3=2 then k else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) := by
  classical
  let a := padicValNat 2 n
  let U := a.primeFactors
  let Q := n.primeFactors.filter (fun q => q%24=19 ∧ q∣2^a+1)
  have yh := (hS y).mp (by simp)
  have hQ {q} (e:q∈Q) : q∈n.primeFactors ∧ q%24=19 ∧ q∣2^a+1 := Finset.mem_filter.mp e
  have three : 3∉U := by
    intro h
    have := indexRes 3 Nat.prime_three (Nat.dvd_of_mem_primeFactors h)
    omega
  have count := TenthCount.count_orders (U:=U) (Q:=insert 3 Q) (fun _ h => Nat.prime_of_mem_primeFactors h) (by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl|hNE
    · refine ⟨3,Finset.mem_insert_self ..,?_⟩
      simp only [Finset.erase_empty,Finset.prod_empty,mul_one]
      exact orderOf_eq_prime (by decide) (by decide)
    · obtain ⟨q,_,hq,modq,d,ordq⟩ := witness T hT hNE
      exact ⟨q,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,modq,d⟩),ordq⟩)
  have hsub : (insert 3 Q) ∩ U ⊆ if y%24=19 then {y} else ∅ := by
    intro q hq
    obtain ⟨h,hU⟩ := Finset.mem_inter.mp hq
    have hQq : q∈Q := (Finset.mem_insert.mp h).resolve_left (fun he => three (he ▸ hU))
    obtain ⟨hpf,m,d⟩ := hQ hQq
    have pr := Nat.prime_of_mem_primeFactors hpf
    have q2 : q≠2 := by omega
    have sq := intersection hn pr q2 (Nat.dvd_of_mem_primeFactors hU) d
    have qy : q=y := by
      have repMem := (hS q).mpr ⟨pr,q2,sq⟩
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp repMem).resolve_left (by omega))
    subst q
    simp [m]
  have ci := Finset.card_le_card hsub
  have ci' : ((insert 3 Q) ∩ U).card ≤ if y%24=19 then 1 else 0 := by
    by_cases m:y%24=19 <;> simpa only [m,if_true,if_false,Finset.card_singleton,Finset.card_empty] using ci
  have qbound : Q.card ≤ (Q.erase y).card + (if y%24=19 then 1 else 0) := by
    by_cases h:y∈Q
    · rw [if_pos (hQ h).2.1,Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨y,h⟩; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have dis : Disjoint (Q.erase y) R := Finset.disjoint_left.mpr (by
    intro q hq hr
    have h := (hQ (Finset.mem_erase.mp hq).2).2
    exact (hR q hr).2.2.1.elim (fun z => z h.1) (fun z => z h.2))
  have ch := charge (C:=(Q.erase y) ∪ R) hn yh.1 yh.2.1 (by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have := (hQ (Finset.mem_erase.mp h).2).2.1; omega
    · exact (hR 2 h).2.1 rfl) (by
    intro q h; rcases Finset.mem_union.mp h with h|h
    · exact (hQ (Finset.mem_erase.mp h).2).1
    · exact (hR q h).1) (by
    intro q h; rcases Finset.mem_union.mp h with h|h
    · obtain ⟨ne,hq⟩ := Finset.mem_erase.mp h
      exact supply hn hS simpleRes (hQ hq).1 (hQ hq).2.1 ne
    · exact Or.inl (hR q h).2.2.2) reserve
  rw [Finset.card_union_of_disjoint dis] at ch
  have ins := Finset.card_insert_le 3 Q
  change 2^U.card+R.card+_≤_
  by_cases m:y%24=19
  · have r : y%3≠2 := by omega
    simp only [if_pos m,if_neg r,add_zero] at ci' qbound ch ⊢
    omega
  · by_cases r:y%3=2
    · simp only [if_neg m,if_pos r,add_zero] at ci' qbound ch ⊢
      omega
    · simp only [if_neg m,if_neg r,add_zero] at ci' qbound ch ⊢
      omega


/-- Nineteen has binary order eighteen, so an exponent one modulo six cannot use it. -/
private theorem no_nineteen {a : ℕ} (ha:a%6=1) : ¬19∣2^a+1 := by
  have rem : 2^a ≡ 2^(a%18) [MOD 19] := calc
    2^a = (2^18)^(a/18)*2^(a%18) := by rw [←pow_mul,←pow_add,Nat.div_add_mod]
    _ ≡ 1^(a/18)*2^(a%18) [MOD 19] := ((by decide : 2^18 ≡ 1 [MOD 19]).pow _).mul_right _
    _ = _ := by simp
  have hm := rem.add_right 1
  rcases (show a%18=1 ∨ a%18=7 ∨ a%18=13 by omega) with h|h|h <;>
    rw [h] at hm <;> revert hm <;> unfold Nat.ModEq <;> norm_num <;> omega

/-- Charge each of the known simple suppliers 19 and 79, and exactly the binary exponent
at y whenever y is a residue-two prime. -/
theorem explicit_reserves {n y : ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (a6 : padicValNat 2 n%6=1)
    (indexRes : ∀p : ℕ,p.Prime → p∣padicValNat 2 n → p%3=1)
    (simpleRes : ∀p∈n.primeFactors,p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (witness : ∀ T ⊆ (padicValNat 2 n).primeFactors, T.Nonempty →
      ∃ q : ℕ, q.Prime ∧ q∈n.primeFactors ∧ q%24=19 ∧ q∣2^(padicValNat 2 n)+1 ∧
        orderOf (2:ZMod q)=2*∏p∈T.erase q,p) :
    2^(padicValNat 2 n).primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^padicValNat 2 n+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) := by
  let R := ({19,79}:Finset ℕ).filter (fun p => n.factorization p=1)
  have hy := ((hS y).mp (by simp)).1
  have mem {q : ℕ} (h:n.factorization q=1) : q∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,h]; decide
  have hR (q : ℕ) (hq:q∈R) := Finset.mem_filter.mp hq
  have B := squarefree_budget (R:=R) (k:=(2^padicValNat 2 n+1).factorization y) hn hS indexRes simpleRes witness (by
    intro q hq
    obtain ⟨p,f⟩ := hR q hq
    rcases Finset.mem_insert.mp p with rfl|s
    · exact ⟨mem f,by decide,Or.inr (no_nineteen a6),by rw [f]; decide⟩
    · obtain rfl := Finset.mem_singleton.mp s
      exact ⟨mem f,by decide,Or.inl (by decide),by rw [f]; decide⟩) (by
    intro _
    rw [fact2_eq,add_comm 1]
    exact Nat.ordProj_dvd ..)
  have c : R.card=(if n.factorization 19=1 then 1 else 0)+(if n.factorization 79=1 then 1 else 0) := by
    by_cases h:n.factorization 19=1 <;> by_cases k:n.factorization 79=1 <;>
      simp [R,Finset.filter_insert,Finset.filter_singleton,h,k]
  rw [c] at B
  omega


end BinaryWitnessBudget

/- Exceptional binary primes in the two-repeated-prime branch. -/
namespace FiveBinary
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- Removing a binary prime power from the exponent of two costs no factor of that
prime when passing from twice the binary index to the Fermat exponent. -/
theorem fermat_lift {p a k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (ha : ¬p ∣ a)
    (hk : 0 < k) (hd : p^k ∣ 2^a+1) : p^k ∣ 2^(p-1)-1 := by
  let u : ZMod (p^k) := 2
  have hzn := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzn
  have hbase : u^a = -1 := eq_neg_of_add_eq_zero_left hzn
  have hm : orderOf u ∣ 2*a := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [mul_comm,pow_mul,hbase]; norm_num)
  have co := cop2 hp h2
  have he := Nat.ModEq.pow_totient (co.symm.pow_right k)
  have he' : u^(p^k).totient = 1 := by
    have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    push_cast at he'; exact he'
  have horder := orderOf_dvd_iff_pow_eq_one.mpr he'
  rw [Nat.totient_prime_pow hp hk] at horder
  have cop : (orderOf u).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (hp.dvd_mul.mp (h.trans hm)).elim
      (fun hh => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)) ha)).symm
  have drop := (cop.pow_right (k-1)).dvd_of_dvd_mul_left horder
  have hr : u^(p-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp drop
  have hn : ((2^(p-1):ℕ) : ZMod (p^k)) = ((1:ℕ) : ZMod (p^k)) := by push_cast; exact hr
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hn).symm.dvd'

private theorem square_of_unique {B y : ℕ} (hr : B%3 = 1) (hy : y%3=2) (hd : y∣B)
    (hu : ∀ q : ℕ, q.Prime → q∣B → q%3=2 → q=y) : y^2∣B := by
  obtain ⟨z,hz⟩ := hd
  have hz3 : z%3 = 2 := by rw [hz,Nat.mul_mod,hy] at hr; omega
  obtain ⟨p,hp,hpz,hrp⟩ := exists_prime_mod3 z hz3
  have eq := hu p hp (hz ▸ dvd_mul_of_dvd_right hpz y) hrp
  subst p
  rw [hz,pow_two]
  exact Nat.mul_dvd_mul_left _ hpz

theorem exceptional_binary {n a y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (heq : a = padicValNat 2 n)
    (hc : S.card=2) (h5 : 5∈S) (ha : a%6=1)
    (hi : ∀ p : ℕ, p.Prime → p∣a → p%3=1)
    (hs : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hy : y.Prime) (hy3 : y%3=2) (hd : y∣2^a+1) :
    y≠5 ∧ y∈S ∧ y^2 ∣ 2^a+1 ∧ y^2 ∣ 2^(y-1)-1 := by
  have hp2 : 2^a%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : a≠0))
  have hno5 : ¬5∣2^a+1 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hh
    have hh' : (2:ZMod 5)^a = -1 := eq_neg_of_add_eq_zero_left hh
    have sq := congrArg (fun z : ZMod 5 => z^2) hh'
    rw [←pow_mul,mul_comm,pow_mul,show (2:ZMod 5)^2 = -1 by decide,(Nat.odd_iff.mpr (by omega : a%2=1)).neg_one_pow] at sq
    exact (by decide : (-1:ZMod 5) ≠ (-1)^2) sq
  have hmem {q : ℕ} (hq:q.Prime) (hr:q%3=2) (hh:q∣2^a+1) : q∈S := by
    have hq2 : q≠2 := by rintro rfl; omega
    have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have hdvn : q∣n := (cop2 hq hq2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn ht (by rwa [fact2_eq,add_comm,←heq]))
    by_contra nh
    have := hs q (Nat.mem_primeFactors.mpr ⟨hq,hdvn,hn.2.ne'⟩) hq2 (by omega) nh
    omega
  have y5 : y≠5 := fun h => hno5 (h ▸ hd)
  have yS := hmem hy hy3 hd
  have sub : S = {y,5} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro yS h5
    · rw [hc,Finset.card_pair y5]
  let B := (2^a+1)/3
  have hg : 2^a%9=2 := by
    have hx : a=6*(a/6)+1 := by omega
    rw [hx,pow_succ,pow_mul]
    have modpow := (show 2^6 ≡ 1 [MOD 9] by decide).pow (a/6)
    simp only [one_pow] at modpow
    change (2^6)^(a/6)%9=1%9 at modpow
    rw [Nat.mul_mod,modpow]
    decide
  have hB : 2^a+1=3*B := by dsimp [B]; omega
  have dy : y∣B := (hy.dvd_mul.mp (hB ▸ hd)).resolve_left (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hy (by decide : Nat.Prime 3)).mp h
    omega)
  have sqB := square_of_unique (B:=B) (by dsimp [B]; omega) hy3 dy (fun q hq hqd hq3 => by
    have qb : q∣2^a+1 := hB ▸ dvd_mul_of_dvd_right hqd 3
    have mem := hmem hq hq3 qb
    rw [sub] at mem
    rcases Finset.mem_insert.mp mem with h|h
    · exact h
    · exact False.elim (hno5 ((Finset.mem_singleton.mp h) ▸ qb)))
  have sq : y^2∣2^a+1 := hB ▸ dvd_mul_of_dvd_right sqB 3
  exact ⟨y5,yS,sq,fermat_lift hy (by rintro rfl; omega) (fun h => by have := hi y hy h; omega) (by decide) sq⟩

/- At the indicated finite cutoff even a possible composite passes the filter
only when its square divides the Fermat difference. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem finite_fermat : ∀ k : Fin 2000,
    2^(6*k.val+4) % (6*k.val+5)^2 ≠ 1 := by decide +kernel

theorem lower {p : ℕ} (hp : p.Prime) (h2 : p≠2)
    (h3 : p%3=2) (hsq : p^2 ∣ 2^(p-1)-1) : 12005 ≤ p := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have he : p=6*(p/6)+5 := by omega
  by_contra! hlt
  have h := finite_fermat ⟨p/6,by omega⟩
  have hmod : 1 ≡ 2^(p-1) [MOD p^2] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hsq
  have hgt : 1 < p^2 := by have := hp.two_le; nlinarith
  change 1%(p^2)=2^(p-1)%(p^2) at hmod
  rw [Nat.mod_eq_of_lt hgt] at hmod
  apply h
  change 2^(6*(p/6)+4)%(6*(p/6)+5)^2=1
  rw [←he,show 6*(p/6)+4=p-1 by omega]
  exact hmod.symm

end FiveBinary

/- Exact binary orders for all prime-power index layers with prime index above three. -/
namespace FivePrimePowerIndex
open Polynomial

private theorem order_factor {p k q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic (2*p^k) ℤ).eval 2).natAbs) :
    orderOf (2:ZMod q) = 2*p^k := by
  let : Fact q.Prime := ⟨hq⟩
  have hr : IsRoot (cyclotomic (2*p^k) (ZMod q)) 2 := by
    have ev := cyclotomic.eval_apply (2:ℤ) (2*p^k) (Int.castRingHom (ZMod q))
    rw [IsRoot.def]
    change (cyclotomic (2*p^k) (ZMod q)).eval 2 = 0
    rw [show (2:ZMod q)=(Int.castRingHom (ZMod q)) (2:ℤ) by simp,ev]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_natAbs.mp (by exact_mod_cast hd)
  have hc : Nat.Coprime 2 q := coprime_of_root_cyclotomic (by positivity : 0<2*p^k) hr
  have hq2 : ¬q∣2 := (hq.coprime_iff_not_dvd).mp hc.symm
  have hqp : q≠p := by
    rintro rfl
    let : NeZero ((2:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hq2
    rw [Nat.mul_comm] at hr
    have prim : IsPrimitiveRoot (2:ZMod q) 2 :=
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=q) (k:=k)).mp hr
    have z : (3:ZMod q)=0 := by linear_combination prim.pow_eq_one
    have d3 : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp z
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) d3)
  have hn : ¬q∣2*p^k := by
    intro d
    rcases hq.dvd_mul.mp d with h|h
    · exact hq2 h
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
  let : NeZero ((2*p^k:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hn
  exact (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm

/-- Primitive divisors exist at every positive prime-power index for p greater than three. -/
theorem primitive {p k : ℕ} (hp : p.Prime) (hp3 : 3<p) (_hk : 0<k) :
    ∃ q : ℕ, q.Prime ∧ q∣2^(p^k)+1 ∧ orderOf (2:ZMod q)=2*p^k := by
  have hpos : 0<p^k := pow_pos hp.pos _
  have hc : 1 < ((cyclotomic (2*p^k) ℤ).eval 2).natAbs :=
    sub_one_lt_natAbs_cyclotomic_eval (q:=2) (by omega) (by decide)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  have ho := order_factor hp hp3 hq hd
  let : Fact q.Prime := ⟨hq⟩
  have hl : (2:ZMod q)^(p^k) ≠ 1 := by
    intro hh
    have d := orderOf_dvd_of_pow_eq_one hh
    rw [ho] at d
    have := Nat.le_of_dvd hpos d
    omega
  have sq : ((2:ZMod q)^(p^k))^2=1 := by
    simpa only [←pow_mul,Nat.mul_comm (p^k) 2,←ho] using (pow_orderOf_eq_one (2:ZMod q))
  have neg := (sq_eq_one_iff.mp sq).resolve_left hl
  refine ⟨q,hq,(ZMod.natCast_eq_zero_iff _ _).mp ?_,ho⟩
  push_cast
  rw [neg]; ring

theorem first_value {p : ℕ} (hp : p.Prime) (hp3 : 3<p) :
    (2^p+1)/3 = ((cyclotomic (2*p) ℤ).eval 2).natAbs := by
  have nd : ¬p∣2 := fun h => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) h)
  have eq := congrArg (Polynomial.eval (2:ℤ)) (cyclotomic_expand_eq_cyclotomic_mul (n:=2) hp nd ℤ)
  rw [expand_eval,eval_mul,cyclotomic_two] at eq
  simp only [eval_add,eval_X,eval_one] at eq
  have pos := cyclotomic_pos' (2*p) (show (1:ℤ)<2 by decide)
  have H : (2^p+1:ℕ)=((cyclotomic (2*p) ℤ).eval 2).natAbs*3 := by
    exact_mod_cast (show (2:ℤ)^p+1=((((cyclotomic (2*p) ℤ).eval 2).natAbs:ℕ):ℤ)*3 by
      rw [Int.natCast_natAbs,abs_of_pos pos]; exact eq)
  rw [H, Nat.mul_div_cancel _ (by decide : 0<3)]

theorem first_order {p q : ℕ} (hp : p.Prime) (hp3 : 3<p) (_h1:p%3=1) (hq : q.Prime)
    (hd : q∣(2^p+1)/3) : orderOf (2:ZMod q)=2*p := by
  rw [first_value hp hp3] at hd
  simpa using order_factor (k:=1) hp hp3 hq (by simpa using hd)
end FivePrimePowerIndex

/- The successor chain forced by five and its two-source valuation budget. -/
namespace FiveShifted
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_two_mul_of_src fact_pos two_src le_fact_of_sq)

private theorem ordinary {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p.Prime) (h2 : p≠2) (hd : p∣n) (hm : p∉S) :
    n.factorization p=1 := by
  have hf := fact_pos (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)
  have hlt : ¬2≤n.factorization p := fun h => hm ((hs p).mpr
    ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem shell {n p r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p∣n) (hc : Nat.Coprime r 2)
    (he : n.factorization p % (2*d)=d) (hv : r∣1+p^d) : r∣n :=
  hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)
    (hv.trans (one_add_pow_dvd_of_odd_mul he)))

/-- Each edge up to and including the edge into the second repeated prime is forced. -/
theorem chain {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (h5 : 5∈S)
    (he : n.factorization 5%8=4) : 313∣n ∧
      (313∉S → 157∣n ∧ (157∉S → 79∣n ∧ (79∉S → n.factorization 79=1))) := by
  have start : 313∣n := shell (d:=4) hn Nat.prime_five
    ((by decide : 5∣5^2).trans ((hs 5).mp h5).2.2) (by decide) he (by decide)
  refine ⟨start, fun h313 => ?_⟩
  have v := ordinary hn hs (by norm_num : Nat.Prime 313) (by decide) start h313
  have next : 157∣n := shell (d:=1) hn (by norm_num : Nat.Prime 313) start (by decide)
    (by rw [v]) (by decide)
  refine ⟨next, fun h157 => ?_⟩
  have u := ordinary hn hs (by norm_num : Nat.Prime 157) (by decide) next h157
  have last : 79∣n := shell (d:=1) hn (by norm_num : Nat.Prime 157) next (by decide)
    (by rw [u]) (by decide)
  exact ⟨last, ordinary hn hs (by norm_num) (by decide) last⟩
end FiveShifted

/- The exceptional pure binary cofactor cannot have odd exponent at the second core. -/
namespace ExceptionalCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src cop2)

theorem even_of_pure {n y p h : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hpair : S = {5,y})
    (hs : ∀ z ∈ n.primeFactors, z ≠ 2 → z ≠ 3 → z ∉ S → z % 3 = 1)
    (hy : y % 24 = 19) (hp : Odd p) (hh : Odd h) (heq : 2^p+1=3*y^h) :
    Even (n.factorization y) := by
  have hym : y ∈ S := by simp [hpair]
  have yr := (hS y).mp hym
  have yn : y ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨yr.1,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans yr.2.2,hn.2.ne'⟩
  rcases Nat.even_or_odd (n.factorization y) with he | ho
  · exact he
  exfalso
  let u := (y+1)/4
  have u3 : u%3=2 := by dsimp [u]; omega
  have uodd : u%2=1 := by dsimp [u]; omega
  have yu : y+1=4*u := by dsimp [u]; omega
  obtain ⟨z,zp,zu,zr⟩ := exists_prime_mod3 u u3
  have z2 : z ≠ 2 := by rintro rfl; omega
  have z3 : z ≠ 3 := by rintro rfl; omega
  have zy : z ≠ y := by omega
  have zd : z ∣ y+1 := by rw [yu]; exact dvd_mul_of_dvd_right zu 4
  have lift := Odd.nat_add_dvd_pow_add_pow y 1 ho
  simp only [one_pow] at lift
  have zn : z ∣ n := (cop2 zp z2).dvd_of_dvd_mul_left
    (dvd_two_mul_of_src hn yn (by simpa only [add_comm 1] using zd.trans lift))
  have zmem : z ∈ S := by
    by_contra hnot
    have := hs z (Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩) z2 z3 hnot
    omega
  have z5 : z = 5 := by simpa [hpair,zy] using zmem
  subst z
  have y5 : (y:ZMod 5) = -1 := eq_neg_of_add_eq_zero_left (by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr zd)
  have e := congrArg (fun a : ℕ => (a:ZMod 5)) heq
  push_cast at e
  rw [y5,hh.neg_one_pow] at e
  have one : (2:ZMod 5)^p=1 := by
    calc
      (2:ZMod 5)^p = 3 * (-1) - 1 := by linear_combination e
      _ = 1 := by decide
  have minus : (2:ZMod 5)^(2*p) = -1 := by
    rw [pow_mul, show (2:ZMod 5)^2 = -1 by decide, hp.neg_one_pow]
  rw [two_mul,pow_add,one,one_mul] at minus
  exact (by decide : (1:ZMod 5)≠-1) minus

end ExceptionalCore

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)

private theorem first_residues {p y h : ℕ} (hp : p.Prime) (high : 100<p) (hp3 : p%3=1)
    (hy : y.Prime) (y2 : y≠2) (eq : 2^p+1=3*y^h) : y%24=19 ∧ Odd h := by
  have op := hp.odd_of_ne_two (by omega)
  have op6 : p%6=1 := by have := Nat.odd_iff.mp op; omega
  have h9 : 2^p%9=2 := by
    have hx : p=6*(p/6)+1 := by omega
    rw [hx,pow_succ,pow_mul]
    have z := (show 2^6≡1 [MOD 9] by decide).pow (p/6)
    simp only [one_pow] at z
    change (2^6)^(p/6)%9=1%9 at z
    rw [Nat.mul_mod,z]; decide
  have h8 : 8 ∣ 2^p := (show 2^3 ∣ 2^p from pow_dvd_pow _ (by omega))
  have res : y^h%24=19 := by omega
  have even_sq : ∀ z : Fin 24, z.val%2=1 → z.val%3≠0 → z.val^2%24=1 := by decide
  have oy := Nat.odd_iff.mp (hy.odd_of_ne_two y2)
  have y3 : y%3≠0 := by
    intro hh
    have dv := Nat.dvd_of_mod_eq_zero hh
    by_cases hz:h=0
    · simp [hz] at res
    · have := dv.trans (dvd_pow_self y hz); omega
  have ysq : y^2 ≡ 1 [MOD 24] := by
    change y^2%24=1%24
    rw [Nat.pow_mod]
    have hh := even_sq ⟨y%24,Nat.mod_lt _ (by decide)⟩ (by change y%24%2=1; omega) (by change y%24%3≠0; omega)
    exact hh
  rcases Nat.even_or_odd h with he|ho
  · obtain ⟨k,hk⟩ := he
    have hh := ysq.pow k
    rw [←pow_mul,one_pow] at hh
    have e : h=2*k := by omega
    rw [←e] at hh
    change y^h%24=1%24 at hh
    omega
  · obtain ⟨k,hk⟩ := ho
    have hh := (ysq.pow k).mul_right y
    rw [←pow_mul,one_pow,one_mul,←pow_succ,←hk] at hh
    exact ⟨by change y^h%24=y%24 at hh; omega,⟨k,hk⟩⟩

/-- Bound the half-orders of ordinary binary primes that witness a large prime power in the index. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n a y : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ a=padicValNat 2 n ∧
    (∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) ∧ y≠5 ∧
    n.factorization 5%8=4 ∧ n.factorization 3=1 ∧ a%6=1 ∧
    (∀ p : ℕ, p.Prime → p∣a → p%3=1) ∧
    (∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) ∧
    (∀ z∈({5,y}:Finset ℕ), z%3=2 → Even (n.factorization z)) ∧
    (∀ z∈({5,y}:Finset ℕ), z^2∣2^a+1 ∨ ∃ r∈n.primeFactors, r≠2 ∧ r≠z ∧ z∣1+r^n.factorization r) ∧
    (∀ p : ℕ, p.Prime → p≤100 → ¬p^2∣a) ∧ (∃ p : ℕ, p.Prime ∧ p∣a ∧ 100<p) ∧
    2^a.primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^a+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) ∧
    (y%3=2 → y∣2^a+1 → 12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1)) →
    ∀ p k q : ℕ, p.Prime → 100 < p → 0 < k → p^k ∣ a →
    q.Prime → q%3=1 → n.factorization q=1 → q ∣ 2^(p^k)+1 →
    orderOf (2:ZMod q)=2*p^k → p^k ≤ M

/-- Bound the isolated prime index for which the whole non-three part of the first
binary factor is an odd power of the second repeated prime. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n a y : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ a=padicValNat 2 n ∧
    (∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) ∧ y≠5 ∧
    n.factorization 5%8=4 ∧ n.factorization 3=1 ∧ a%6=1 ∧
    (∀ p : ℕ, p.Prime → p∣a → p%3=1) ∧
    (∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) ∧
    (∀ z∈({5,y}:Finset ℕ), z%3=2 → Even (n.factorization z)) ∧
    (∀ z∈({5,y}:Finset ℕ), z^2∣2^a+1 ∨ ∃ r∈n.primeFactors, r≠2 ∧ r≠z ∧ z∣1+r^n.factorization r) ∧
    (∀ p : ℕ, p.Prime → p≤100 → ¬p^2∣a) ∧ (∃ p : ℕ, p.Prime ∧ p∣a ∧ 100<p) ∧
    2^a.primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^a+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) ∧
    (y%3=2 → y∣2^a+1 → 12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1)) →
    ∀ p h : ℕ, p.Prime → 100 < p → p∣a → ¬p^2∣a →
    y%24=19 → Odd h → 2^p+1=3*y^h → orderOf (2:ZMod y)=2*p →
    Even (n.factorization y) → n.factorization 79=1 → p ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  rintro ⟨M,hM⟩ ⟨N,hN⟩
  let K := max 100 (max (max M (M*M)) N)
  refine ⟨K.factorial,?_⟩
  intro n hn S hS hc h5 he5 h3 ha hi hs even src low big
  let a := padicValNat 2 n
  have ex : ∃ y∈S, y≠5 := by
    by_contra! h
    have sub : S⊆{5} := fun q hq => Finset.mem_singleton.mpr (h q hq)
    have := Finset.card_le_card sub
    simp [hc] at this
  obtain ⟨y,hyS,y5⟩ := ex
  have eqS : S=({5,y}:Finset ℕ) := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h5 hyS
    · rw [hc,Finset.card_pair y5.symm]
  subst S
  obtain ⟨hy,y2,_⟩ := (hS y).mp hyS
  have budget := BinaryWitnessBudget.explicit_reserves hn hS ha hi hs
    (fun T hT ne => FiveFamily.shell_witness hn rfl rfl ha hi hs hT ne)
  have zw (h1:y%3=2) (h2:y∣2^a+1) :
      12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1 := by
    obtain ⟨_,_,hA,hF⟩ := FiveBinary.exceptional_binary hn rfl hc h5 ha hi hs hy h1 h2
    exact ⟨FiveBinary.lower hy y2 h1 hF,hA,hF⟩
  have reg : (Erdos1052.IsUnitaryPerfect n ∧ a=padicValNat 2 n ∧
    (∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) ∧ y≠5 ∧
    n.factorization 5%8=4 ∧ n.factorization 3=1 ∧ a%6=1 ∧
    (∀ p : ℕ, p.Prime → p∣a → p%3=1) ∧
    (∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) ∧
    (∀ z∈({5,y}:Finset ℕ), z%3=2 → Even (n.factorization z)) ∧
    (∀ z∈({5,y}:Finset ℕ), z^2∣2^a+1 ∨ ∃ r∈n.primeFactors, r≠2 ∧ r≠z ∧ z∣1+r^n.factorization r) ∧
    (∀ p : ℕ, p.Prime → p≤100 → ¬p^2∣a) ∧ (∃ p : ℕ, p.Prime ∧ p∣a ∧ 100<p) ∧
    2^a.primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^a+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) ∧
    (y%3=2 → y∣2^a+1 → 12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1)) := ⟨hn,rfl,hS,y5,he5,h3,ha,hi,hs,even,src,low,big,budget,zw⟩
  have hodd : Odd a := Nat.odd_iff.mpr (by change a%6=1 at ha; omega)
  have ordinary {p k q : ℕ} (hp : p.Prime) (high : 100<p) (hk : 0<k) (hd:p^k∣a)
      (hq:q.Prime) (div:q∣2^(p^k)+1) (ord:orderOf (2:ZMod q)=2*p^k) (neq:q≠y) : p^k≤M := by
    obtain ⟨m,hm⟩ := hd
    have lift := ((Nat.odd_mul.mp (hm ▸ hodd)).2).nat_add_dvd_pow_add_pow (2^(p^k)) 1
    rw [one_pow,←pow_mul,←hm] at lift
    have binary := div.trans lift
    have q2 : q≠2 := by
      rintro rfl
      have h0 : 2∣2^a := dvd_pow_self 2 (by have := Nat.odd_iff.mp hodd; omega)
      omega
    have q5 : q≠5 := by
      rintro rfl
      have := TenthOrder.factor_classes hodd hq q2 binary
      omega
    have q3 : q≠3 := by
      rintro rfl
      have div2 : orderOf (2:ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
      have le := Nat.le_of_dvd (by decide : 0<2) div2
      have := Nat.le_self_pow (by omega : k≠0) p
      omega
    have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have qn : q∣n := (cop2 hq q2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn two (by rw [fact2_eq,add_comm]; exact binary))
    have mem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have ns : q∉({5,y}:Finset ℕ) := by simp [q5,neq]
    have pos := hq.factorization_pos_of_dvd hn.2.ne' qn
    have lt : ¬2≤n.factorization q := fun h => ns ((hS q).mpr ⟨hq,q2,(hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact hM n a y reg p k q hp high hk ⟨m,hm⟩ hq (hs q mem q2 q3 ns) (by omega) div ord
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  by_cases zero : k=0
  · simp [zero,K]
  have hk : 0<k := by omega
  have pd := (dvd_pow_self p zero).trans hd
  by_cases high : 100<p
  · by_cases found : ∃ q : ℕ, q.Prime ∧ q∣2^(p^k)+1 ∧ orderOf (2:ZMod q)=2*p^k ∧ q≠y
    · obtain ⟨q,hq,dv,ord,ne⟩ := found
      exact (ordinary hp high hk hd hq dv ord ne).trans (by dsimp [K]; omega)
    obtain ⟨q,hq,dv,ord⟩ := FivePrimePowerIndex.primitive hp (by omega) hk
    have ey : q=y := by by_contra H; exact found ⟨q,hq,dv,ord,H⟩
    subst q
    have hpgt := hp.one_lt
    by_cases h1 : k=1
    · subst k
      simp only [pow_one] at hd ord found ⊢
      by_cases sq : p^2∣a
      · obtain ⟨r,hr,dr,oo⟩ := FivePrimePowerIndex.primitive hp (by omega) (by decide : 0<2)
        have ry : r≠y := by rintro rfl; rw [ord] at oo; nlinarith
        have hh := ordinary hp high (by decide : 0<2) sq hr dr oo ry
        dsimp [K]; nlinarith [le_max_left M (M*M),le_max_left (max M (M*M)) N,le_max_right 100 (max (max M (M*M)) N)]
      · let W := (2^p+1)/3
        have r3 := hi p hp hd
        have uq {r:ℕ} (hr:r.Prime) (d:r∣W) : r=y := by
          have ro := FivePrimePowerIndex.first_order hp (by omega) r3 hr d
          have op := hp.odd_of_ne_two (by omega)
          have d3 : 3∣2^p+1 := by simpa only [one_pow] using op.nat_add_dvd_pow_add_pow 2 1
          have hW : W∣2^p+1 := Nat.div_dvd_of_dvd d3
          by_contra H
          exact found ⟨r,hr,d.trans hW,ro,H⟩
        have op := hp.odd_of_ne_two (by omega)
        have d3 : 3∣2^p+1 := by simpa only [one_pow] using op.nat_add_dvd_pow_add_pow 2 1
        have large : 2 ≤ (2:ℕ)^p := by
          simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤p by omega) : 2^1≤2^p)
        have wn : W≠0 := by dsimp [W]; omega
        have pw := Nat.eq_prime_pow_of_unique_prime_dvd (p:=y) wn uq
        have equation : 2^p+1 = 3*y^W.primeFactorsList.length := by rw [←pw]; exact (Nat.mul_div_cancel' d3).symm
        obtain ⟨y19,oh⟩ := first_residues hp high r3 hy y2 equation
        have ee := ExceptionalCore.even_of_pure hn hS rfl hs y19 op oh equation
        have ch := FiveShifted.chain hn hS h5 he5
        have z313 : 313∉({5,y}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
        have z157 : 157∉({5,y}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
        have z79 : 79∉({5,y}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
        have bound := hN n a y reg p _ hp high hd sq y19 oh equation ord ee (((ch.2 z313).2 z157).2 z79)
        dsimp [K]; omega
    · let j := k-1
      have hj : 0<j := by dsimp [j]; omega
      have jk : j+1=k := by dsimp [j]; omega
      have sj : p^j∣a := (pow_dvd_pow p (by omega : j≤k)).trans hd
      obtain ⟨r,hr,dr,oo⟩ := FivePrimePowerIndex.primitive hp (by omega) hj
      have strict : p^j < p^k := Nat.pow_lt_pow_right hpgt (by omega)
      have ry : r≠y := by rintro rfl; rw [ord] at oo; omega
      have u := ordinary hp high hj sj hr dr oo ry
      have pb : p≤p^j := by simpa using (Nat.pow_le_pow_right hp.pos hj : p^1≤p^j)
      have bound : p^k ≤ M*M := by rw [←jk,pow_succ]; exact Nat.mul_le_mul u (pb.trans u)
      dsimp [K]; omega
  · have hsmall := low p hp (by omega)
    have ke : k=1 := by
      by_contra H
      exact hsmall ((pow_dvd_pow p (by omega : 2≤k)).trans hd)
    rw [ke,pow_one]; dsimp [K]; omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1

