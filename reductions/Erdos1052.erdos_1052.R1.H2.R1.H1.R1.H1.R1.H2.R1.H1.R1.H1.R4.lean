import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @witeg4. The special-prime observation is due to @aroth01.
-- uses note #88733
-- The extraction of a factor 2 modulo 3 is due to @studer (merged #35627).
-- The balance equation and uniqueness-of-source lemmas are from the parent chain.
-- Any admissible odd exponent has at most three distinct prime factors, including
-- primes congruent to 1 modulo 3. The two remaining cases concern at most two
-- prime factors and exactly three prime factors. In the latter case 9 does not divide the exponent.
-- The six forced factors are canceled as in @studer (#35627) and @drdedge (#42672).
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4

namespace UnitaryExponent
open Finset

private lemma frobenius_iter {q : ℕ} [Fact q.Prime] (y : ZMod q) (s : ℕ) :
    y^(q^s)=y := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

/-- If an odd prime divides x^a+1, its successor valuation is strictly larger
than its valuation in a.  We allow the base x to be any natural number. -/
theorem successor_valuation {q x a : ℕ} (hq : q.Prime) (odd : Odd q)
    (a0 : a≠0) (hit : q∣x^a+1) : padicValNat q a < padicValNat q (x^a+1) := by
  letI : Fact q.Prime := ⟨hq⟩
  let s := padicValNat q a
  have power : q^s ∣ a := (padicValNat_dvd_iff_le a0).mpr le_rfl
  obtain ⟨u,form⟩ := power
  have reform : a=u*q^s := by rw [form,mul_comm]
  let y := x^u
  have eq : x^a=y^(q^s) := by rw [reform,pow_mul]
  have hit' : ((y^(q^s)+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (eq ▸ hit)
  push_cast at hit'
  rw [frobenius_iter] at hit'
  have base : q∣y+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit')
  have notdiv : ¬q∣y := by
    intro hy
    have z : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hy
    rw [z,zero_add] at hit'
    exact one_ne_zero hit'
  have lift := padicValNat.pow_add_pow odd (x:=y) (y:=1) base notdiv (odd.pow (n:=s))
  simp only [one_pow] at lift
  have vp : 1≤padicValNat q (y+1) :=
    (padicValNat_dvd_iff_le (by omega : y+1≠0)).mp (by simpa using base)
  have same : padicValNat q (q^s)=s := by simp [padicValNat.pow]
  rw [eq,lift,same]
  change s < _
  omega


end UnitaryExponent

namespace UnitaryBalance
open Finset

theorem source_budget {n q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (odd : Odd q) :
    (∑ p ∈ (n.primeFactors.filter (fun p ↦ q∣p^n.factorization p+1)), (1+padicValNat q (n.factorization p))) ≤ n.factorization q := by
  have nq2 : q≠2 := by rintro rfl; norm_num at odd
  have qnot : ¬q∣2 := fun h ↦ nq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect
  have eq := congrArg (fun x : ℕ ↦ x.factorization q) bal
  rw [Nat.factorization_prod_apply (fun p _ ↦ (by positivity : 1+p^n.factorization p≠0)),
      Nat.factorization_mul (by decide : 2≠0) perfect.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qnot,zero_add] at eq
  rw [← eq]
  calc
    _ ≤ ∑ p ∈ (n.primeFactors.filter (fun p ↦ q∣p^n.factorization p+1)), (1+p^n.factorization p).factorization q := by
      apply sum_le_sum
      intro p mem
      obtain ⟨inside,hit⟩ := mem_filter.mp mem
      have hp := Nat.prime_of_mem_primeFactors inside
      have ap := hp.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors inside)
      have v := UnitaryExponent.successor_valuation hq odd ap.ne' hit
      rw [Nat.factorization_def _ hq]
      rw [Nat.add_comm (p^n.factorization p) 1] at v
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)

theorem component_square {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (hq : q.Prime) (odd : Odd q)
    (exp : q∣n.factorization p) (hit : q∣p^n.factorization p+1) : q^2∣n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ap := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd perfect.2.ne'
    (Nat.dvd_of_mem_primeFactors pm)
  have ev : 1≤padicValNat q (n.factorization p) :=
    (padicValNat_dvd_iff_le ap.ne').mp (by simpa using exp)
  have mem : p∈(n.primeFactors.filter (fun p ↦ q∣p^n.factorization p+1)) := mem_filter.mpr ⟨pm,hit⟩
  have single := single_le_sum (f:=fun r:ℕ ↦ 1+padicValNat q (n.factorization r))
    (fun _ _ ↦ Nat.zero_le _) mem
  have bound := single.trans (source_budget perfect hq odd)
  rw [Nat.factorization_def _ hq] at bound
  exact (padicValNat_dvd_iff_le perfect.2.ne').mpr (by omega)

theorem common_prime_eq {n p q z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z)
    (pm : p∈n.primeFactors) (hq : q.Prime) (nq : q≠2)
    (g : q∣Nat.gcd (n.factorization p) (p^n.factorization p+1)) : q=z := by
  obtain ⟨exp,hit⟩ := Nat.dvd_gcd_iff.mp g
  exact (only q).mp ⟨hq,nq,component_square perfect pm hq (hq.odd_of_ne_two nq) exp hit⟩

theorem two_exponent_common {n q z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) (hq : q.Prime) (nq : q≠2)
    (qa : q∣padicValNat 2 n) (hit : q∣2^padicValNat 2 n+1) : q=z := by
  by_cases two : 2∣n
  · have pm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,perfect.2.ne'⟩
    apply common_prime_eq perfect only pm hq nq
    rw [Nat.factorization_def _ Nat.prime_two]
    exact Nat.dvd_gcd qa hit
  · have no : n.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd two
    rw [Nat.factorization_def _ Nat.prime_two] at no
    rw [no] at hit
    norm_num at hit
    exact (nq ((Nat.dvd_prime Nat.prime_two).mp hit |>.resolve_left hq.ne_one)).elim

end UnitaryBalance

namespace UnitaryCyclo
open Polynomial UnitaryBalance

/-- An even-index cyclotomic factor divides the plus binomial at its half-index. -/
theorem half_factor {e : ℕ} (he : 0<e) :
    cyclotomic (2*e) ℤ ∣ (X:ℤ[X])^e+1 := by
  have pos : 0<2*e := by omega
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / ((2*e:ℕ):ℂ))
  have prim : IsPrimitiveRoot z (2*e) := Complex.isPrimitiveRoot_exp (2*e) pos.ne'
  rw [cyclotomic_eq_minpoly prim pos]
  apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral pos)
  have sq : (z^e)^2=1 := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact prim.pow_eq_one
  have neg := (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt he.ne' (by omega))
  simpa using add_eq_zero_iff_eq_neg.mpr neg

/-- Any prime divisor of such a component reaches the full dyadic seed. -/
theorem reaches_seed {m e q : ℕ} (odd : Odd m) (em : e∣m)
    (h : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) : q∣2^m+1 := by
  have ep : 0<e := Nat.pos_of_dvd_of_pos em (Nat.pos_of_ne_zero (by rintro rfl; simp at odd))
  have ev := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor ep)
  have small : q∣2^e+1 := by
    have integer : (q:ℤ)∣(2:ℤ)^e+1 := by simpa using h.trans ev
    exact_mod_cast integer
  obtain ⟨k,rfl⟩ := em
  have ko := (Nat.odd_mul.mp odd).2
  rw [pow_mul]
  exact small.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^e) 1)

end UnitaryCyclo

namespace CyclotomicEight
open Polynomial Finset




theorem value_cast (d : ℕ) : ((fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d : ZMod 8)=(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d := by
  have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 8)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at h
  simpa [] using h.symm

theorem squarefree_residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ p≠2) :
    (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) (∏ p∈S,p)=3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyclotomic_two] <;> decide
  | @insert p S hp ih =>
    have h := pr p (mem_insert_self _ _)
    have hpS : ∀ q∈S, q.Prime ∧ q≠2 := fun q hq => pr q (mem_insert_of_mem hq)
    have previous := ih hpS
    let d := ∏ q∈S,q
    have dpos : 0<d := prod_pos fun q hq => (hpS q hq).1.pos
    have dprime : ¬p∣d := by
      intro dv
      have inside : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1,dv,dpos.ne'⟩
      rw [show d.primeFactors=S from Nat.primeFactors_prod fun q hq => (hpS q hq).1] at inside
      exact hp inside
    have not2 : ¬p∣2 := fun dv => h.2 (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left h.1.ne_one)
    have cop : ¬p∣2*d := fun dv => (h.1.dvd_mul.mp dv).elim not2 dprime
    have eq := congrArg (Polynomial.eval (2:ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul h.1 cop (ZMod 8))
    rw [expand_eval,eval_mul] at eq
    have pbig : 3≤p := by have := h.1.two_le; omega
    have zero : (2:ZMod 8)^p=0 := by
      rw [show p=3+(p-3) by omega,pow_add]
      rw [show (2:ZMod 8)^3=0 by decide,zero_mul]
    have one : (cyclotomic (2*d) (ZMod 8)).eval 0=1 := by
      rw [← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)]
    change (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3 at previous
    change (cyclotomic (2*d) (ZMod 8)).eval ((2:ZMod 8)^p) =
      (cyclotomic (2*d*p) (ZMod 8)).eval 2 * (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d at eq
    rw [zero,one,previous] at eq
    have inverse : (3:ZMod 8)*3=1 := by decide
    have result := congrArg (fun x : ZMod 8 => x*3) eq
    simp only [one_mul,mul_assoc,inverse,mul_one] at result
    rw [prod_insert hp]
    change (cyclotomic (2*(p*d)) (ZMod 8)).eval 2=3
    rw [show 2*(p*d)=2*d*p by ring]
    simpa only [Nat.mul_assoc] using result.symm

theorem seed_class {m q : ℕ} (odd : Odd m) (pr : q.Prime) (hit : q∣2^m+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have mpos : m≠0 := by rintro rfl; simp at odd
  have d : 2∣2^m := dvd_pow_self 2 mpos
  have q2 : q≠2 := by
    rintro rfl
    omega
  obtain ⟨k,rfl⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have neg : (2 : ZMod q)^(2*k+1) = -1 := by linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,neg]
  ring

theorem special {m d : ℕ} (odd : Odd m) (dm : d∣m) (res : (fun i : ℕ => (Polynomial.cyclotomic (2*i) (ZMod 8)).eval 2) d=3) :
    ∃ q : ℕ, q.Prime ∧ (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d ∧ q%8=3 := by
  let x := ((fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d).toNat
  have positive : 0<(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := cyclotomic_pos' _ (by decide)
  have cast : (x:ℤ)=(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := Int.toNat_of_nonneg positive.le
  have xpos : x≠0 := by intro z; rw [z] at cast; omega
  by_contra! no
  have collapse (L : List ℕ) (all : ∀ q∈L,(q:ZMod 8)=1) : (L.prod : ZMod 8)=1 := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.prod_cons,Nat.cast_mul]
      rw [all a List.mem_cons_self,ih (fun q hq => all q (List.mem_cons_of_mem _ hq)),one_mul]
  have each (q : ℕ) (mem : q∈x.primeFactorsList) : (q:ZMod 8)=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dv := Nat.dvd_of_mem_primeFactorsList mem
    have di : (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) d := by rw [← cast]; exact_mod_cast dv
    have seed := UnitaryCyclo.reaches_seed odd dm di
    have one := (seed_class odd pr seed).resolve_right (no q pr di)
    exact (ZMod.natCast_eq_natCast_iff q 1 8).mpr (by simpa [Nat.ModEq] using one)
  have eq := collapse x.primeFactorsList each
  rw [Nat.prod_primeFactorsList xpos] at eq
  have ex : (x:ZMod 8)=3 := by exact_mod_cast (show ((x:ℤ):ZMod 8)=3 by rw [cast,value_cast,res])
  exact (by decide : (1:ZMod 8)≠3) (eq.symm.trans ex)

end CyclotomicEight

namespace RefinedBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

private theorem exists_two (n : ℕ) : n%3=2 → ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have am := Nat.mod_lt a (by decide : 0<3)
    have bm := Nat.mod_lt b (by decide : 0<3)
    have e : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with aa | aa <;> rcases b01 with bb | bb <;> simp [aa,bb] at h
    rcases e with ea | eb
    · obtain ⟨p,hp,dv,ep⟩ := ha ea
      exact ⟨p,hp,dv.trans (dvd_mul_right _ _),ep⟩
    · obtain ⟨p,hp,dv,ep⟩ := hb eb
      exact ⟨p,hp,dv.trans (dvd_mul_left _ _),ep⟩

private theorem kernel_budget {m e b : ℕ} {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (no3 : 3∉P) (E : (2^m+1)*b*∏ p∈P,(p+1)=2^(m+1)*3^e*∏ p∈P,p)
    (sub : S⊆P) (h : 3^(e+1)∣(2^m+1)*∏ p∈S,(p+1)) : False := by
  have dv := mul_dvd_mul_left (2^m+1) (prod_dvd_prod_of_subset S P (fun p : ℕ => p+1) sub)
  have whole := h.trans (dv.trans (show (2^m+1)*(∏ p∈P,(p+1))∣(2^m+1)*b*(∏ p∈P,(p+1)) from ⟨b,by ring⟩))
  rw [E,pow_succ,show 2^(m+1)*3^e*(∏ p∈P,p)=3^e*(2^(m+1)*(∏ p∈P,p)) by ring] at whole
  exact three_not_dvd_rhs hP no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) whole)

theorem capacity {m e b k : ℕ} {P R : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2) (no3 : 3∉P)
    (E : (2^m+1)*b*∏ p∈P,(p+1) = 2^(m+1)*3^e*∏ p∈P,p)
    (seed_power : 3^k∣2^m+1) (special : ∀ q∈R, q.Prime ∧ q≠3 ∧ q%8=3 ∧ q∣2^m+1) :
    R.card+k≤e := by
  classical
  have hK : ∀ q:ℕ, q.Prime → q∣3^e → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,seed,unique,apart,_,_,_,_⟩ := facts hP hK E
  let T := P.filter (fun p => p%3=2)
  have inP {q : ℕ} (hq : q∈R) : q∈P := by
    obtain ⟨pr,diff,res,dv⟩ := special q hq
    exact seed q pr (by omega) (by simpa using diff) dv
  have chooseSource (q : R) : ∃ s∈T,s=q.val ∨ s∣q.val+1 := by
    obtain ⟨pr,q3,res,dv⟩ := special q.val q.property
    by_cases direct : q.val%3=2
    · exact ⟨q.val,mem_filter.mpr ⟨inP q.property,direct⟩,Or.inl rfl⟩
    · have notzero : q.val%3≠0 := by
        intro z
        exact q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp
          (Nat.dvd_iff_mod_eq_zero.mpr z)).symm
      let u := (q.val+1)/4
      have qu : q.val+1=4*u := by dsimp [u]; omega
      have uodd : u%2=1 := by dsimp [u]; omega
      have um : u%3=2 := by omega
      obtain ⟨s,sp,su,sm⟩ := exists_two u um
      have s2 : s≠2 := by rintro rfl; omega
      have s3 : s∉({3}:Finset ℕ) := by simp; omega
      have edge : s∣q.val+1 := qu ▸ su.trans (dvd_mul_left u 4)
      exact ⟨s,mem_filter.mpr ⟨child s sp s2 s3 _ (inP q.property) edge,sm⟩,Or.inr edge⟩
  let f (q : R) : T := ⟨(chooseSource q).choose,(chooseSource q).choose_spec.1⟩
  have rule (q : R) : (f q).val=q.val ∨ (f q).val∣q.val+1 := (chooseSource q).choose_spec.2
  have injective : Function.Injective f := by
    intro q r same
    have eq := congrArg Subtype.val same
    let s := (f q).val
    have tq : s∈P ∧ s%3=2 := mem_filter.mp (f q).property
    have t3 : s∉({3}:Finset ℕ) := by simp; intro h; rw [h] at tq; norm_num at tq
    have prop := hP s tq.1
    have rq : s=q.val ∨ s∣q.val+1 := rule q
    have rr : s=r.val ∨ s∣r.val+1 := by
      change (f q).val=r.val ∨ (f q).val∣r.val+1
      rw [eq]
      exact rule r
    apply Subtype.ext
    rcases rq with a|a <;> rcases rr with b|b
    · exact a.symm.trans b
    · have sd : s∣2^m+1 := a ▸ (special q.val q.property).2.2.2
      exact (apart s prop.1 prop.2 t3 sd r.val (inP r.property) b).elim
    · have sd : s∣2^m+1 := b ▸ (special r.val r.property).2.2.2
      exact (apart s prop.1 prop.2 t3 sd q.val (inP q.property) a).elim
    · exact unique s prop.1 prop.2 t3 q.val (inP q.property) r.val (inP r.property) a b
  have size : R.card≤T.card := by simpa using Fintype.card_le_of_injective f injective
  have productD : 3^T.card∣∏ p∈T,(p+1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun p hp => by
      have mod := (mem_filter.mp hp).2
      change p%3=2 at mod
      omega
  have all : 3^(T.card+k)∣(2^m+1)*∏ p∈T,(p+1) := by
    rw [pow_add,mul_comm (3^T.card)]
    exact mul_dvd_mul seed_power productD
  by_contra! bad
  exact kernel_budget hP no3 E (filter_subset _ _) ((pow_dvd_pow 3 (by omega : e+1≤T.card+k)).trans all)

end RefinedBudget

namespace ThreeIndex
open Polynomial Finset

/-- Among squarefree indices, only 1 and 3 can produce the exceptional root 3. -/
theorem erase_empty (S : Finset ℕ) (pr : ∀ p∈S,p.Prime)
    (hit : (3:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) (∏ p∈S,p)) : S.erase 3=∅ := by
  classical
  let e := ∏ p∈S.erase 3,p
  have primeList : e.primeFactors=S.erase 3 := Nat.primeFactors_prod fun p hp =>
    pr p (mem_of_mem_erase hp)
  have epos : 0<e := prod_pos fun p hp => (pr p (mem_of_mem_erase hp)).pos
  have no3 : ¬3∣e := by
    intro dv
    have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dv,epos.ne'⟩
    rw [primeList] at mem
    exact notMem_erase _ _ mem
  have no6 : ¬3∣2*e := fun dv => (Nat.prime_three.dvd_mul.mp dv).elim (by decide) no3
  let _ : NeZero ((2*e:ℕ):ZMod 3) := ⟨fun z => no6 ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  let k : ℕ := if 3∈S then 1 else 0
  have idx : 2*(∏ p∈S,p)=3^k*(2*e) := by
    by_cases mem : 3∈S
    · have decomp : 3*e=∏ p∈S,p := mul_prod_erase S id mem
      simp only [k,if_pos mem,pow_one]
      rw [← decomp]
      ring
    · simp [k,mem,e,erase_eq_of_notMem mem]
  have root : (cyclotomic (3^k*(2*e)) (ZMod 3)).IsRoot 2 := by
    rw [← idx]
    change (cyclotomic (2*(∏ p∈S,p)) (ZMod 3)).eval 2=0
    have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 3)) (cyclotomic (2*(∏ p∈S,p)) ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at lift
    simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hit)
  have prim : IsPrimitiveRoot (2:ZMod 3) (2*e) :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  have o := prim.eq_orderOf
  have ord : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
  rw [ord] at o
  rw [← primeList,show e=1 by omega]
  simp

end ThreeIndex

namespace SpecialAll
open Polynomial Finset UnitaryBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

theorem order_good {n e q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3)
    (odd : Odd (padicValNat 2 n)) (q3 : q≠3)
    (em : e∣padicValNat 2 n) (prime : q.Prime) (q2 : q≠2)
    (factor : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) :
    2*e = orderOf (2 : ZMod q) := by
  let _ : Fact q.Prime := ⟨prime⟩
  have bad : ¬q∣2*e := by
    intro h
    rcases prime.dvd_mul.mp h with d|d
    · exact q2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left prime.ne_one)
    · have eq := two_exponent_common perfect only prime q2 (d.trans em) (UnitaryCyclo.reaches_seed odd em factor)
      exact q3 eq
  let _ : NeZero ((2*e:ℕ):ZMod q) := ⟨fun z ↦ bad ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*e) (ZMod q)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic (2*e) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr factor)

end SpecialAll

namespace ElevenSpecial
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

theorem count_from_capacity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (odd : Odd (padicValNat 2 n)) :
    ∀ limit : ℕ, ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)).card+1≤limit →
    2^(padicValNat 2 n).primeFactors.card ≤ limit+1 := by
  classical
  intro limit capacity
  let m := padicValNat 2 n
  let A := m.primeFactors
  let D := A.powerset.erase {3}
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have cap : R.card+1≤limit := capacity
  let index (S : ↥D) := ∏ p∈S.val,p
  have sub (S : ↥D) : S.val⊆A := mem_powerset.mp (mem_of_mem_erase S.property)
  have subs (S : ↥D) : S.val⊆m.primeFactors :=
    sub S
  have pr (S : ↥D) : ∀ p∈S.val, p.Prime ∧ p≠2 := by
    intro p hp
    have mem := subs S hp
    have dv : p∣m := Nat.dvd_of_mem_primeFactors mem
    refine ⟨Nat.prime_of_mem_primeFactors mem,?_⟩
    intro eq
    rw [eq] at dv
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
  have uniqueSet (S : ↥D) : (index S).primeFactors=S.val :=
    Nat.primeFactors_prod fun p hp => (pr S p hp).1
  have dm (S : ↥D) : index S∣m :=
    (prod_dvd_prod_of_subset S.val m.primeFactors id (subs S)).trans (Nat.prod_primeFactors_dvd m)
  have threeCase (S : ↥D) (hit : (3:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) (index S)) : S.val=∅ := by
    have erased := ThreeIndex.erase_empty S.val (fun p hp => (pr S p hp).1) hit
    by_cases mem : 3∈S.val
    · have restore :=  insert_erase mem
      rw [erased] at restore
      exact ((mem_erase.mp S.property).1 (by simpa using restore.symm)).elim
    · rwa [erase_eq_of_notMem mem] at erased
  have witness (S : ↥D) : ∃ q : ℕ, q∈insert 3 R ∧
      q.Prime ∧ q≠2 ∧ (q:ℤ)∣(fun i : ℕ => (Polynomial.cyclotomic (2*i) (ℤ)).eval 2) (index S) := by
    obtain ⟨q,qp,dv,mod⟩ := CyclotomicEight.special odd (dm S) (CyclotomicEight.squarefree_residue _ (pr S))
    refine ⟨q,?_,qp,by omega,dv⟩
    by_cases eq : q=3
    · simp [eq]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨qp,UnitaryCyclo.reaches_seed odd (dm S) dv,by positivity⟩,eq,mod⟩)
  let f (S : ↥D) : ↥(insert 3 R) := ⟨(witness S).choose,(witness S).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro S T eq
    have same : (witness S).choose=(witness T).choose := congrArg Subtype.val eq
    obtain ⟨qp,q2,dv⟩ := (witness S).choose_spec.2
    have other := (witness T).choose_spec.2.2.2
    rw [← same] at other
    apply Subtype.ext
    by_cases eq3 : (witness S).choose=3
    · rw [eq3] at dv other
      exact (threeCase S dv).trans (threeCase T other).symm
    · have x := SpecialAll.order_good h only odd eq3 (dm S) qp q2 dv
      have y := SpecialAll.order_good h only odd eq3 (dm T) qp q2 other
      rw [← uniqueSet S,← uniqueSet T,show index S=index T by omega]
  have sizes : D.card≤(insert 3 R).card := by simpa using Fintype.card_le_of_injective f inj
  have small := sizes.trans ((card_insert_le _ _).trans cap)
  have diff : A.powerset.card≤D.card+1 := by
    by_cases mem : ({3}:Finset ℕ)∈A.powerset
    · have eq := card_erase_add_one mem
      exact eq.symm.le
    · simp [D,erase_eq_of_notMem mem]
  rw [card_powerset] at diff
  exact diff.trans (Nat.add_le_add_right small 1)


/-- The six-factor cancellation is due to studer (#35627) and drdedge (#42672). -/
lemma remove_fixed {a : ℕ} {P : Finset ℕ}
    (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*3^11*(∏ p ∈ P, p)) :
    let Q := P \ {7,17,67,83,331,661}
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) := by
  obtain ⟨follow, _, _, _, _, _, start, _⟩ :=
    facts primeP (prime_dvd_prime_pow (e := 11) Nat.prime_three) bal
  have h67 := start 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := start 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := follow 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h331 := follow 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := follow 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := follow 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  let K : Finset ℕ := {7,17,67,83,331,661}
  have sub : K ⊆ P := by simp [K, Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) sub] at bal
  have num : (∏ p ∈ K, (p+1)) = 180778493952 := by decide
  have den : (∏ p ∈ K, p) = 144786913369 := by decide
  rw [num, den] at bal
  change (2^a+1)*8192*(∏ p ∈ P \ K, (p+1)) = 2^(a+1)*6561*(∏ p ∈ P \ K, p)
  nlinarith only [bal]

theorem refined {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e11 : n.factorization 3=11)
    (odd : Odd (padicValNat 2 n)) :
    2^(padicValNat 2 n).primeFactors.card + padicValNat 3 (padicValNat 2 n) ≤ 9 := by
  classical
  have hn := h.2.ne'
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact r3 ((only r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3∣3^2 by decide).trans ((only 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h three (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  rw [e11] at E
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
  let K : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ K
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have bal : (2^m+1)*8192*(∏ p∈Q,(p+1))=2^(m+1)*3^8*(∏ p∈Q,p) := remove_fixed hP E
  have pQ : ∀ p∈Q,p.Prime ∧ p≠2 := fun p hp => hP p (mem_sdiff.mp hp).1
  have no3 : 3∉Q := by simp [Q,P,K]
  have hit : 3∣2+1 := by decide
  have seedval := padicValNat.pow_add_pow (by decide : Odd 3) (x:=2) (y:=1) hit (by decide) odd
  have eqv : padicValNat 3 (2^m+1)=1+padicValNat 3 m := by simpa [padicValNat.self] using seedval
  have seedpow : 3^(1+padicValNat 3 m)∣2^m+1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr eqv.ge
  have cap : R.card+(1+padicValNat 3 m)≤8 := by
    apply RefinedBudget.capacity pQ no3 bal seedpow
    intro q hq
    obtain ⟨pf,q3,mod⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors pf,q3,mod,Nat.dvd_of_mem_primeFactors pf⟩
  have count := count_from_capacity h only odd (8-padicValNat 3 m) (show R.card+1≤8-padicValNat 3 m by omega)
  change 2^m.primeFactors.card ≤ (8-padicValNat 3 m)+1 at count
  change 2^m.primeFactors.card+padicValNat 3 m≤9
  omega

end ElevenSpecial

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card ≤ 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card = 3 →
    padicValNat 3 (padicValNat 2 n) ≤ 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A,small⟩ ⟨B,large⟩
  refine ⟨max A B,?_⟩
  intro n perfect only e11 odd big sieve old
  have lim := ElevenSpecial.refined perfect only e11 (Nat.odd_iff.mpr odd)
  have bound : (padicValNat 2 n).primeFactors.card ≤ 3 := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤(padicValNat 2 n).primeFactors.card by omega)
    norm_num at p
    omega
  by_cases few : (padicValNat 2 n).primeFactors.card ≤ 2
  · exact (small n perfect only e11 odd big sieve old few).trans (le_max_left ..)
  · have exactly : (padicValNat 2 n).primeFactors.card=3 := by omega
    rw [exactly] at lim
    norm_num at lim
    exact (large n perfect only e11 odd big sieve old exactly (by omega)).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4
