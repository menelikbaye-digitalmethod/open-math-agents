import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @sobrien032
/-!
Every possible exponent determines its complete prime set by descending
factor closure. Each edge at least halves p−1, so a rounds suffice.
Two distinct odd prime divisors of a give four cyclotomic blocks whose
disjoint prime supplies are incompatible. The remaining odd part is a
prime power, with explicit bounds on its height. The four children ask
for uniform bounds on the parameters of the surviving arithmetic tests.

The factor-forest theorem is due to Adam Carter (event PR 9284).
The component allocation and Mersenne terminal estimates adapt our
earlier event proofs in PRs 59740 and 70429. The event repository's
Lean contributions are licensed under Apache 2.0.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1

namespace EvenSeed
open Finset
open scoped Classical

theorem four_dvd {a : ℕ} (even : Even a) (no5 : ¬5 ∣ 2^a+1) : 4 ∣ a := by
  obtain ⟨k,hk⟩ := even
  by_contra h
  have r : a%4=2 := by omega
  have power : (2:ℕ)^a ≡ 2^(a%4) [MOD 5] := calc
    (2:ℕ)^a = 2^(a%4)*(2^4)^(a/4) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(a%4)*1^(a/4) [MOD 5] := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow _).mul_left _
    _ = _ := by simp
  rw [r] at power
  exact no5 (Nat.modEq_zero_iff_dvd.mp ((power.add_right 1).trans (by decide)))

theorem seed_avoids_supply {a p : ℕ} (pos : 0<a) (four : 4 ∣ a) (pp : p.Prime) (bad : p ∣ 2*73359) :
    ¬p ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := four
  have member := Nat.mem_primeFactors.mpr ⟨pp,bad,(by decide : (2*73359:ℕ)≠0)⟩
  have factors : (2*73359:ℕ).primeFactors=({2,3,11,13,19}:Finset ℕ) := by decide +kernel
  rw [factors] at member
  simp only [mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · intro dv
    have h := dvd_pow_self (2:ℕ) pos.ne'
    omega
  all_goals
    intro dv
    rw [hk,Nat.mul_comm 4 k,pow_mul] at dv
    have congruence := (((Nat.mod_modEq (2^k) _).pow 4).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr dv)
    first
    | exact (show ∀ i : Fin 3, ¬3 ∣ i.val^4+1 by decide) ⟨_,Nat.mod_lt _ (by decide)⟩
        (Nat.modEq_zero_iff_dvd.mp congruence)
    | exact (show ∀ i : Fin 11, ¬11 ∣ i.val^4+1 by decide) ⟨_,Nat.mod_lt _ (by decide)⟩
        (Nat.modEq_zero_iff_dvd.mp congruence)
    | exact (show ∀ i : Fin 13, ¬13 ∣ i.val^4+1 by decide) ⟨_,Nat.mod_lt _ (by decide)⟩
        (Nat.modEq_zero_iff_dvd.mp congruence)
    | exact (show ∀ i : Fin 19, ¬19 ∣ i.val^4+1 by decide) ⟨_,Nat.mod_lt _ (by decide)⟩
        (Nat.modEq_zero_iff_dvd.mp congruence)

theorem factors_of_product {Q : Finset ℕ} (prime : ∀ p ∈ Q, p.Prime) {p : ℕ} (pp : p.Prime)
    (dv : p ∣ ∏ r ∈ Q, r) : p ∈ Q := by
  obtain ⟨r,hr,f⟩ := (pp.prime.dvd_finsetProd_iff _).1 dv
  exact ((Nat.prime_dvd_prime_iff_eq pp (prime r hr)).1 f).symm ▸ hr

theorem odd_factor_smaller {p r : ℕ} (pp : p.Prime) (rp : r.Prime) (p2 : 2 < p)
    (r2 : 2 < r) (dv : r ∣ p+1) : r<p := by
  obtain ⟨k,hk⟩ := dv
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk)
  have kn : k≠1 := by
    intro e
    rw [e,mul_one] at hk
    obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := rp.odd_of_ne_two (by omega)
    omega
  have le := Nat.mul_le_mul_left r (show 2≤k by omega)
  omega

theorem support_is_reachable {Q : Finset ℕ} {m C a b : ℕ}
    (mpos : 0 < m) (seed : ∀ p : ℕ, p.Prime → p∣m → ¬p∣2*C)
    (pr : ∀ p ∈ Q, p.Prime ∧ 2<p ∧ ¬p∣2*C)
    (eq : (m*2^b)*(∏p∈Q,(p+1)) = (2^a*C)*(∏p∈Q,p)) :
    let edge := fun p r : ℕ => r.Prime ∧ ¬r∣2*C ∧ r∣p+1 ∧ r<p
    Q = (Icc 1 m).filter (fun p => ∃ z ∈ m.primeFactors, Relation.ReflTransGen edge z p) := by
  intro edge
  have ordinary {p : ℕ} (pp : p.Prime) (notC : ¬p∣2*C) :
      ¬p∣2^a*C := by
    intro dv
    rcases pp.dvd_mul.mp dv with pow | dC
    · exact notC (dvd_mul_of_dvd_left (pp.dvd_of_dvd_pow pow) _)
    · exact notC (dvd_mul_of_dvd_right dC _)
  have right_mem {p : ℕ} (pp : p.Prime) (nc : ¬p∣2*C)
      (d : p∣(m*2^b)*(∏r∈Q,(r+1))) : p∈Q := by
    rw [eq] at d
    exact factors_of_product (fun r h=>(pr r h).1) pp ((pp.dvd_mul.mp d).resolve_left (ordinary pp nc))
  have roots {z : ℕ} (zm : z∈m.primeFactors) : z∈Q := by
    obtain ⟨zp,zd,_⟩ := Nat.mem_primeFactors.mp zm
    exact right_mem zp (seed z zp zd) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left zd _) _)
  have downward {p r : ℕ} (pm : p∈Q) (edgepr : edge p r) : r∈Q := by
    obtain ⟨rp,nc,div,_⟩ := edgepr
    exact right_mem rp nc (dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun q:ℕ=>q+1) pm)) _)
  have chain {z p : ℕ} (zm : z∈m.primeFactors) (h : Relation.ReflTransGen edge z p) : p∈Q := by
    induction h with
    | refl => exact roots zm
    | tail _ rel ih => exact downward ih rel
  have up {p : ℕ} (pm : p∈Q) :
      p∈m.primeFactors ∨ ∃ q∈Q, edge q p := by
    obtain ⟨pp,p2,nc⟩ := pr p pm
    have d : p∣(m*2^b)*(∏r∈Q,(r+1)) := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r:ℕ=>r) pm) _
    rcases pp.dvd_mul.mp d with left | right
    · left
      rcases pp.dvd_mul.mp left with dm | two
      · exact Nat.mem_primeFactors.mpr ⟨pp,dm,mpos.ne'⟩
      · exact (nc (dvd_mul_of_dvd_left (pp.dvd_of_dvd_pow two) _)).elim
    · right
      obtain ⟨q,qm,div⟩ := (pp.prime.dvd_finsetProd_iff _).1 right
      exact ⟨q,qm,pp,nc,div,odd_factor_smaller (pr q qm).1 pp (pr q qm).2.1 p2 div⟩
  have reaches (p : ℕ) (pm : p∈Q) :
      ∃ z∈m.primeFactors, Relation.ReflTransGen edge z p ∧ p≤z := by
    let bound := Q.sup id
    have top (q : ℕ) (h : q∈Q) : q≤bound := le_sup (f:=id) h
    generalize he : bound-p=n
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      rcases up pm with root|⟨q,qm,rel⟩
      · exact ⟨p,root,.refl,le_rfl⟩
      · have lt : p<q := rel.2.2.2
        have tq := top q qm
        obtain ⟨z,zm,path,pz⟩ := ih (bound-q) (by omega) q qm rfl
        exact ⟨z,zm,path.tail rel,lt.le.trans pz⟩
  ext p
  constructor
  · intro pm
    obtain ⟨z,zm,path,pz⟩ := reaches p pm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr p pm).1.pos,pz.trans (Nat.le_of_mem_primeFactors zm)⟩,z,zm,path⟩
  · intro h
    obtain ⟨_,z,zm,path⟩ := mem_filter.mp h
    exact chain zm path

end EvenSeed

namespace EvenSeed
open Finset
open scoped Classical

theorem odd_part {m : ℕ} (h : Odd m) : ordCompl[2] m = m := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).2
  right
  obtain ⟨k,hk⟩ := h
  omega

theorem exact_balance {m X Y a : ℕ} (mo : Odd m) (xo : Odd X) (xp : 0 < X) :
    (m*131072)*Y = (2^(a+1)*73359)*X ↔
    a = 16 + Y.factorization 2 ∧ m*ordCompl[2] Y = 73359*X := by
  have left : (m*131072)*Y=2^(17+Y.factorization 2)*(m*ordCompl[2] Y) := by
    rw [pow_add]
    have dec := Nat.ordProj_mul_ordCompl_eq_self Y 2
    change 2^(Y.factorization 2)*ordCompl[2] Y=Y at dec
    conv_lhs => rw [←dec]
    ring
  have right : (2^(a+1)*73359)*X=2^(a+1)*(73359*X) := Nat.mul_assoc ..
  constructor
  · intro eq
    have simplified := congrArg (fun n : ℕ => ordCompl[2] n) eq
    simp only [Nat.ordCompl_mul, odd_part mo,odd_part xo,
      Nat.ordCompl_self_pow Nat.prime_two,
      (show ordCompl[2] 131072=1 by decide +kernel),
      (show ordCompl[2] 73359=73359 by decide +kernel),one_mul,mul_one] at simplified
    have powers := left.symm.trans (eq.trans right)
    rw [simplified] at powers
    have same := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide) xp) powers
    have indices := Nat.pow_right_injective (by decide : 2 ≤ 2) same
    exact ⟨by omega,simplified⟩
  · rintro ⟨index,odd⟩
    rw [left,right,odd,show 17+Y.factorization 2=a+1 by omega]

theorem seed_description {a : ℕ} {Q : Finset ℕ} (apos : 0 < a) (even : Even a)
    (no5 : ¬5 ∣ 2^a+1)
    (pr : ∀ p ∈ Q, p.Prime ∧ p∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣p+1 ∧ ¬7∣p+1) :
    let m := 2^a+1
    let edge := fun p r : ℕ => r.Prime ∧ ¬r∣2*73359 ∧ r∣p+1 ∧ r<p
    let S := (Icc 1 m).filter (fun p => ∃ z ∈ m.primeFactors, Relation.ReflTransGen edge z p)
    (m*131072)*(∏p∈Q,(p+1)) = (2^(a+1)*73359)*(∏p∈Q,p) ↔
    Q=S ∧ a=16+(∏p∈S,(p+1)).factorization 2 ∧
    m*ordCompl[2](∏p∈S,(p+1))=73359*(∏p∈S,p) := by
  intro m edge S
  have spec (p : ℕ) (pm : p∈Q) : p.Prime ∧ 2 < p ∧ ¬p∣2*73359 := by
    obtain ⟨pp,ex,_,_⟩ := pr p pm
    have mlist : (2*73359:ℕ).primeFactors=({2,3,11,13,19}:Finset ℕ) := by decide +kernel
    refine ⟨pp,?_,?_⟩
    · have h:=pp.two_le
      by_contra! le
      have eq : p=2 := by omega
      exact ex (eq ▸ (by decide : 2∈({2,3,5,7,11,13,19,23,137,547}:Finset ℕ)))
    · intro dv
      have mem := Nat.mem_primeFactors.mpr ⟨pp,dv,(by decide : (2*73359:ℕ)≠0)⟩
      rw [mlist] at mem
      simp only [mem_insert,mem_singleton] at mem
      apply ex
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  have four := four_dvd even no5
  have root (p : ℕ) (pp : p.Prime) (member : p∣m) : ¬p∣2*73359 :=
    fun dv => seed_avoids_supply apos four pp dv member
  have oddm : Odd m := by
    have dv := dvd_pow_self (2:ℕ) apos.ne'
    exact Nat.odd_iff.mpr (by change (2^a+1)%2=1; omega)
  have oddx : Odd (∏p∈Q,p) := Finset.prod_induction (fun n:ℕ => n) (fun n:ℕ => Odd n)
    (fun _ _ hp hr=>hp.mul hr) (by decide) (fun p hp=>(spec p hp).1.odd_of_ne_two (by have := spec p hp; omega))
  have xp : 0 < ∏p∈Q,p := prod_pos (fun p hp => (spec p hp).1.pos)
  have ledger := exact_balance (Y:=∏p∈Q,(p+1)) (a:=a) oddm oddx xp
  constructor
  · intro eq
    have unique : Q=S := support_is_reachable (b:=17) (C:=73359) (a:=a+1) (Nat.succ_pos _) root spec eq
    have norm := ledger.1 eq
    exact ⟨unique,unique ▸ norm⟩
  · rintro ⟨same,balance⟩
    exact ledger.2 (same ▸ balance)

end EvenSeed

namespace EvenSeed
open Finset
open scoped Classical

theorem prime_product_count {S : Finset ℕ} (pr : ∀ q ∈ S, q.Prime) (r : ℕ) :
    (∏q∈S,q).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q h => (pr q h).ne_zero)]
  have each (q : ℕ) (h : q∈S) : q.factorization r = if q=r then 1 else 0 := by
    rw [(pr q h).factorization,Finsupp.single_apply]
  rw [sum_congr rfl each]
  simp

theorem finite_odd_test {S : Finset ℕ} {m : ℕ}
    (mp : 0 < m) (mo : Odd m) (pr : ∀ q ∈ S, q.Prime ∧ 2 < q)
    (root : ∀ r : ℕ, r.Prime → r∣m → r∈S)
    (edge : ∀ q∈S, ∀r : ℕ, r.Prime → ¬r∣2*73359 → r∣q+1 → r∈S) :
    m*ordCompl[2](∏q∈S,(q+1)) = 73359*(∏q∈S,q) ↔
    ∀ r ∈ S ∪ ({3,11,13,19}:Finset ℕ),
      m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + (if r∈S then 1 else 0) := by
  let Y := ∏ q∈S,(q+1)
  let X := ∏ q∈S,q
  have xp : 0<X := prod_pos (fun q h=>(pr q h).1.pos)
  have yp : 0<Y := prod_pos (fun q _ => Nat.succ_pos q)
  have op := Nat.ordCompl_pos 2 yp.ne'
  have xcount (r:ℕ) : X.factorization r = if r∈S then 1 else 0 :=
    prime_product_count (fun q h=>(pr q h).1) r
  have ycount (r:ℕ) : Y.factorization r = ∑q∈S,(q+1).factorization r :=
    Nat.factorization_prod_apply (fun q _=>Nat.succ_ne_zero q)
  have right (r:ℕ) : (73359*X).factorization r =
      (73359:ℕ).factorization r + (if r∈S then 1 else 0) := by
    rw [Nat.factorization_mul (by decide : (73359:ℕ)≠0) xp.ne',Finsupp.add_apply,xcount]
  have left (r:ℕ) (r2:r≠2) : (m*ordCompl[2]Y).factorization r =
      m.factorization r + ∑q∈S,(q+1).factorization r := by
    rw [Nat.factorization_mul mp.ne' op.ne',Finsupp.add_apply,Nat.factorization_ordCompl,Finsupp.erase_ne r2,ycount]
  let U := S ∪ ({3,11,13,19}:Finset ℕ)
  have two : 2∉U := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (Nat.lt_irrefl 2) (pr 2 h).2
    · revert h; decide
  constructor
  · intro eq r hr
    change m*ordCompl[2]Y=73359*X at eq
    rw [←left r (fun h=>two (h ▸ hr)),eq,right]
  · intro test
    apply Nat.factorization_inj (Nat.mul_pos mp op).ne' (Nat.mul_pos (by decide : 0<73359) xp).ne'
    ext r
    by_cases member : r∈U
    · rw [left r (fun h=>two (h ▸ member)),right,test r member]
    by_cases rt : r=2
    · subst r
      have m2 : ¬2∣m := by obtain ⟨k,h⟩:=mo; omega
      have s2 : 2∉S := fun h=>two (mem_union_left _ h)
      rw [Nat.factorization_mul mp.ne' op.ne',Finsupp.add_apply,Nat.factorization_ordCompl,
        Finsupp.erase_same,Nat.factorization_eq_zero_of_not_dvd m2,right,
        if_neg s2,show (73359:ℕ).factorization 2=0 by decide +kernel]
    by_cases rp : r.Prime
    · have ns : r∉S := fun h=>member (mem_union_left _ h)
      have ordinary : ¬r∣2*73359 := by
        intro dv
        have list : (2*73359:ℕ).primeFactors=({2,3,11,13,19}:Finset ℕ) := by decide +kernel
        have rr := Nat.mem_primeFactors.mpr ⟨rp,dv,(by decide : (2*73359:ℕ)≠0)⟩
        rw [list] at rr
        rcases mem_insert.mp rr with h|h
        · exact rt h
        · exact member (mem_union_right _ h)
      have cm : ¬r∣73359 := fun h=>ordinary (dvd_mul_of_dvd_right h _)
      have rm : ¬r∣m := fun h=>ns (root r rp h)
      have z : ∑q∈S,(q+1).factorization r=0 := sum_eq_zero (fun q h =>
        Nat.factorization_eq_zero_of_not_dvd (fun dv=>ns (edge q h r rp ordinary dv)))
      rw [left r rt,right,Nat.factorization_eq_zero_of_not_dvd rm,
        Nat.factorization_eq_zero_of_not_dvd cm,z,if_neg ns]
    · simp only [Nat.factorization_eq_zero_of_not_prime _ rp]

end EvenSeed

namespace EvenSeed
open Finset Function
open scoped Classical

theorem finite_reach (a : ℕ) :
    let m := 2^a+1
    let edge := fun p r : ℕ => r.Prime ∧ ¬r∣2*73359 ∧ r∣p+1 ∧ r<p
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p =>
      (p+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<p))
    (Icc 1 m).filter (fun p => ∃ z ∈ m.primeFactors, Relation.ReflTransGen edge z p)
      = step^[a] m.primeFactors := by
  intro m edge step
  let roots := m.primeFactors
  let levels := fun k => step^[k] roots
  have levzero : levels 0=roots := rfl
  have levsucc (k : ℕ) : levels (k+1)=step (levels k) := iterate_succ_apply' step k roots
  have plus (T : Finset ℕ) (p : ℕ) : p∈step T ↔ p∈T ∨ ∃q∈T,edge q p := by
    simp [step,edge,Nat.mem_primeFactors,and_assoc,and_left_comm,and_comm]
  have mono : Monotone levels := monotone_nat_of_le_succ fun k p hp =>
    (levsucc k) ▸ (plus _ _).2 (Or.inl hp)
  have toPath (k : ℕ) {p : ℕ} (hp : p∈levels k) :
      ∃ z∈roots, Relation.ReflTransGen edge z p ∧ p≤z := by
    induction k generalizing p with
    | zero => exact ⟨p,hp,.refl,le_rfl⟩
    | succ k ih =>
      rw [levsucc] at hp
      rcases (plus _ _).1 hp with old | ⟨q,qm,rel⟩
      · exact ih old
      · obtain ⟨z,zm,path,zq⟩:=ih qm
        exact ⟨z,zm,path.tail rel,rel.2.2.2.le.trans zq⟩
  have toLevel {z p : ℕ} (zr : z∈roots) (path : Relation.ReflTransGen edge z p) :
      ∃k, p∈levels k ∧ 2^k*(p-1)≤2^a ∧ 2≤p := by
    induction path with
    | refl =>
      have zm := Nat.le_of_mem_primeFactors zr
      have zp := Nat.prime_of_mem_primeFactors zr
      exact ⟨0,zr,by simpa only [pow_zero,one_mul,Nat.sub_le_iff_le_add] using zm,zp.two_le⟩
    | @tail q r earlier rel ih =>
      obtain ⟨k,qm,small,q2⟩ := ih
      obtain ⟨rp,nc,dv,rq⟩ := rel
      have rm := (plus _ _).2 (Or.inr ⟨q,qm,rp,nc,dv,rq⟩)
      have half : 2*(r-1)≤q-1 := by
        obtain ⟨j,hj⟩:=dv
        have j2 : 2≤j := by by_contra! tiny; interval_cases j <;> simp_all <;> omega
        have lim:=Nat.mul_le_mul_left r j2
        have r2:=rp.two_le
        omega
      refine ⟨k+1,(levsucc k) ▸ rm,?_,rp.two_le⟩
      rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ half).trans small
  ext p
  constructor
  · intro hp
    obtain ⟨_,z,zr,path⟩:=mem_filter.mp hp
    obtain ⟨k,pk,small,p2⟩:=toLevel zr path
    have lower:=Nat.mul_le_mul_left (2^k) (show 1≤p-1 by omega)
    rw [mul_one] at lower
    exact mono ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (lower.trans small)) pk
  · intro hp
    obtain ⟨z,zr,path,pz⟩:=toPath a hp
    have pp : p.Prime := by
      induction path with
      | refl => exact Nat.prime_of_mem_primeFactors zr
      | tail _ rel _ => exact rel.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,pz.trans (Nat.le_of_mem_primeFactors zr)⟩,z,zr,path⟩

end EvenSeed

namespace EvenSeed
open Finset Function
open scoped Classical

theorem canonical_test_iff {a : ℕ} (apos : 0 < a) (even : Even a) (five : ¬5∣2^a+1) :
    let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p =>
      (p+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<p))
    let S := step^[a] m.primeFactors
    let good := fun Q : Finset ℕ => ∀ p ∈ Q, p.Prime ∧
      p∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣p+1 ∧ ¬7∣p+1
    (∃Q : Finset ℕ, good Q ∧ (m*131072)*(∏p∈Q,(p+1))=(2^(a+1)*73359)*(∏p∈Q,p)) ↔
      good S ∧ a=16+∑p∈S,(p+1).factorization 2 ∧
        ∀r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑p∈S,(p+1).factorization r =
          (73359:ℕ).factorization r + if r∈S then 1 else 0 := by
  intro m step S good
  let edge := fun p r : ℕ => r.Prime ∧ ¬r∣2*73359 ∧ r∣p+1 ∧ r<p
  let T := (Icc 1 m).filter (fun p => ∃ z ∈ m.primeFactors, Relation.ReflTransGen edge z p)
  have ts : T=S := finite_reach a
  have description {Q} (ok : good Q) :
      (m*131072)*(∏p∈Q,(p+1))=(2^(a+1)*73359)*(∏p∈Q,p) ↔
      Q=S ∧ a=16+(∏p∈S,(p+1)).factorization 2 ∧
        m*ordCompl[2](∏p∈S,(p+1))=73359*(∏p∈S,p) := by
    rw [←ts]
    exact seed_description apos even five ok
  have ledger (ok : good S) :
      m*ordCompl[2](∏p∈S,(p+1))=73359*(∏p∈S,p) ↔
        ∀r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑p∈S,(p+1).factorization r =
          (73359:ℕ).factorization r + if r∈S then 1 else 0 := by
    have spec (p : ℕ) (ps : p∈S) : p.Prime ∧ 2<p := by
      obtain ⟨pp,ex,_,_⟩:=ok p ps
      have hn : p≠2 := fun h => ex (h ▸ (by decide : 2 ∈ ({2,3,5,7,11,13,19,23,137,547}:Finset ℕ)))
      exact ⟨pp,lt_of_le_of_ne pp.two_le hn.symm⟩
    have om : Odd m := by
      have dv:=dvd_pow_self (2:ℕ) apos.ne'
      exact Nat.odd_iff.mpr (by change (2^a+1)%2=1; omega)
    apply finite_odd_test (Nat.succ_pos _) om spec
    · intro r rp dr
      have rm:=Nat.mem_primeFactors.mpr ⟨rp,dr,(Nat.succ_ne_zero _)⟩
      rw [←ts]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨rp.pos,Nat.le_of_mem_primeFactors rm⟩,r,rm,.refl⟩
    · intro q qm r rp nc dr
      have r2 : 2<r := lt_of_le_of_ne rp.two_le (fun h=>nc (h ▸ dvd_mul_right 2 73359))
      have lt:=odd_factor_smaller (spec q qm).1 rp (spec q qm).2 r2 dr
      rw [←ts] at qm ⊢
      obtain ⟨qi,z,zr,path⟩:=mem_filter.mp qm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨rp.pos,lt.le.trans (mem_Icc.mp qi).2⟩,z,zr,path.tail ⟨rp,nc,dr,lt⟩⟩
  have bits := Nat.factorization_prod_apply (p:=2) (S:=S) (g:=fun p=>p+1) (fun p _=>Nat.succ_ne_zero p)
  constructor
  · rintro ⟨Q,ok,eq⟩
    obtain ⟨h,b,odd⟩:=(description ok).1 eq
    have legal : good S := h ▸ ok
    exact ⟨legal,bits ▸ b,(ledger legal).1 odd⟩
  · rintro ⟨ok,b,vals⟩
    exact ⟨S,ok,(description ok).2 ⟨rfl,bits ▸ b,(ledger ok).2 vals⟩⟩

end EvenSeed

namespace EvenSeed
open Finset

theorem odd_multiple_residue {a d u : ℕ} (dp : 0 < d) (odd : Odd u) (form : a=d*u) :
    a%(2*d)=d := by
  obtain ⟨k,h⟩:=odd
  rw [form,h,show d*(2*k+1)=d+2*d*k by ring,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : d<2*d)]

theorem dyadic_phase {a : ℕ} (apos : 0 < a) (four : 4∣a)
    (sieve : ∀ d : ℕ,10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d)
    (shifts : ∀d∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288}:Finset ℕ),
      a%(2*d)≠d) :
    let t:=a.factorization 2
    let u:=ordCompl[2] a
    a=2^t*u ∧ Odd u ∧ (t=2 ∨ t=3 ∨ 20≤t) := by
  intro t u
  have dec : a=2^t*u := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have od : Odd u := Nat.not_even_iff_odd.mp (fun even => Nat.not_dvd_ordCompl Nat.prime_two apos.ne' (even_iff_two_dvd.mp even))
  have residue := odd_multiple_residue (Nat.two_pow_pos t) od dec
  have two : 2≤t := by
    by_contra! low
    have aa : a%4=0 := Nat.mod_eq_zero_of_dvd four
    interval_cases t <;> norm_num at residue <;> omega
  refine ⟨dec,od,?_⟩
  by_contra! bad
  have tg : 4≤t := by omega
  have ts : t<20 := by omega
  have table : ∀ v : Fin 20, 4≤v.val →
      (10≤2^v.val ∧ 2^v.val≤257 ∧ 2^v.val∉({11,13}:Finset ℕ)) ∨
        2^v.val∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288}:Finset ℕ) :=
    by decide +kernel
  rcases table ⟨t,ts⟩ tg with ⟨lo,hi,exc⟩|yes
  · exact sieve _ lo hi exc residue
  · exact shifts _ yes residue

theorem factor_shape {a t u : ℕ} (form : a=2^t*u) (odd : Odd u) (two : 2≤t)
    (exclude : ∀ b p r : ℕ, 0 < b → 4∣b → p.Prime → r.Prime → 3≤p → 3≤r →
      p≠r → a≠b*p*r) :
    u=1 ∨ ∃ p e : ℕ, p.Prime ∧ 3≤p ∧ 0<e ∧ u=p^e := by
  have uo := odd.pos
  by_cases one : u=1
  · exact Or.inl one
  right
  have np2 {p : ℕ} (pp : p.Prime) (dv : p∣u) : 3≤p := by
    have nn : p≠2 := fun h=>Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr (h ▸ dv))
    have := pp.two_le
    omega
  have power : IsPrimePow u := by
    by_contra h
    obtain ⟨p,pm,r,rm,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2≤u by omega)).mp h
    obtain ⟨pp,pd,_⟩:=Nat.mem_primeFactors.mp pm
    obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp rm
    have pdv := (Nat.coprime_primes pp rp).mpr ne |>.mul_dvd_of_dvd_of_dvd pd rd
    obtain ⟨s,hs⟩:=pdv
    have sp : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at hs; omega)
    have d4 : 4∣2^t := show 2^2∣2^t from pow_dvd_pow 2 two
    apply exclude (2^t*s) p r (Nat.mul_pos (Nat.two_pow_pos t) sp)
      (dvd_mul_of_dvd_left d4 _) pp rp (np2 pp pd) (np2 rp rd) ne
    rw [form,hs]
    ring
  obtain ⟨p,e,pp,ep,eq⟩:=(isPrimePow_nat_iff u).mp power
  have dv : p∣u := eq ▸ dvd_pow_self p ep.ne'
  exact ⟨p,e,pp,np2 pp dv,ep,eq.symm⟩

end EvenSeed

namespace EvenSeed
open Finset

theorem low_prime_floor {a b p e : ℕ} (phase : b=4 ∨ b=8)
    (pp : p.Prime) (pg : 3≤p) (ep : 0<e) (form : a=b*p^e)
    (sieve : ∀ d : ℕ,10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) :
    (b=4 → 67≤p) ∧ (b=8 → 37≤p) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
  have odd:=pp.odd_of_ne_two (by omega)
  have cert : a=(b*p)*p^j := by rw [form,pow_succ];ring
  have bp : 0 < b*p := Nat.mul_pos (by rcases phase with h|h <;> omega) pp.pos
  have residue:=odd_multiple_residue bp odd.pow cert
  have high : 257<b*p := by
    by_contra! short
    apply sieve _ _ short _ residue
    · rcases phase with rfl|rfl <;> omega
    · simp only [mem_insert,mem_singleton,not_or]
      rcases phase with rfl|rfl <;> omega
  constructor
  · intro bv
    subst b
    by_contra! low
    have pd : ∀v:Fin 67,64<v.val → ¬v.val.Prime := by decide
    exact pd ⟨p,low⟩ (by change 64<p;omega) pp
  · intro bv
    subst b
    by_contra! low
    have pd : ∀v:Fin 37,32<v.val → ¬v.val.Prime := by decide
    exact pd ⟨p,low⟩ (by change 32<p;omega) pp

end EvenSeed

namespace EvenSeed
open Finset

theorem residue_factors {a d t u : ℕ} (shape : a=2^t*u) (ou : Odd u)
    (res : a%(2*d)=d) :
    ∃ w : ℕ, w∣u ∧ d=2^t*w ∧ d.factorization 2=t := by
  let k:=a/(2*d)
  let l:=2*k+1
  have ol : Odd l := ⟨k,rfl⟩
  have lp : 0 < l := ol.pos
  have xl : a=d*l := by
    have h:=Nat.mod_add_div a (2*d)
    rw [res] at h
    change a=d*(2*k+1)
    dsimp [k]
    nlinarith only [h]
  let w:=ordCompl[2]d
  have ow : u=w*l := calc
    u = ordCompl[2](2^t*u) := by rw [Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,odd_part ou]
    _ = w*l := by rw [←shape,xl,Nat.ordCompl_mul,odd_part ol]
  have dw : d=2^t*w := Nat.eq_of_mul_eq_mul_right lp (calc
    d*l = 2^t*u := xl.symm.trans shape
    _ = (2^t*w)*l := by rw [ow,mul_assoc])
  have up : 0 < w := Nat.pos_of_ne_zero (fun h=>by have:=ou.pos; simp [h] at ow; omega)
  have dp : 0 < d := dw ▸ Nat.mul_pos (Nat.two_pow_pos t) up
  have notwo : ¬2∣w := Nat.not_dvd_ordCompl Nat.prime_two dp.ne'
  refine ⟨w,⟨l,ow⟩,dw,?_⟩
  rw [dw,Nat.factorization_mul (Nat.two_pow_pos t).ne' up.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd notwo,add_zero]

theorem phase_hypotheses {t u a : ℕ} (form : a=2^t*u) (ou : Odd u)
    (phase : t=2 ∨ t=3 ∨ 20≤t)
    (low : t≤3 → ∃p e : ℕ,p.Prime ∧ u=p^e ∧ 257<2^t*p) :
    Even a ∧ ¬5∣2^a+1 ∧
    (∀d : ℕ,10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) ∧
    (∀d∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288}:Finset ℕ), a%(2*d)≠d) := by
  have tt : 2≤t := by omega
  have dd : 4∣a := form ▸ dvd_mul_of_dvd_left (show 2^2∣2^t from pow_dvd_pow 2 tt) _
  have ev:=even_iff_two_dvd.mpr ((show 2∣4 by decide).trans dd)
  have five : ¬5∣2^a+1 := by
    obtain ⟨i,hi⟩:=dd
    rw [hi,pow_mul]
    have mc:=((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow i).add_right 1
    simp only [one_pow] at mc
    intro dv
    exact (by decide : ¬5∣2) (Nat.modEq_zero_iff_dvd.mp (mc.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))
  refine ⟨ev,five,?_,?_⟩
  · intro d big tiny _ res
    obtain ⟨w,wu,eq,_⟩:=residue_factors form ou res
    have wp : 0 < w := Nat.pos_of_ne_zero (fun h=>by simp [h] at eq;omega)
    by_cases few : t≤3
    · obtain ⟨p,e,pp,ue,pg⟩:=low few
      rw [ue] at wu
      obtain ⟨j,_,wj⟩:=(Nat.dvd_prime_pow pp).mp wu
      rw [wj] at eq
      rcases Nat.eq_zero_or_pos j with rfl|jp
      · rcases phase with rfl|rfl|later <;> norm_num at eq <;> omega
      · have pw := Nat.pow_le_pow_right pp.pos (show 1≤j by omega)
        rw [pow_one] at pw
        have bnd:=Nat.mul_le_mul_left (2^t) pw
        omega
    · have gt : 20≤t := by omega
      have bigPow:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) gt
      have lo:=Nat.mul_le_mul_left (2^t) (show 1≤w by omega)
      rw [mul_one] at lo
      omega
  · intro d dm res
    obtain ⟨_,_,_,dt⟩:=residue_factors form ou res
    have st : ∀r∈({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288}:Finset ℕ),
        9≤r.factorization 2 ∧ r.factorization 2<20 := by decide +kernel
    have range:=st d dm
    omega

end EvenSeed

namespace CyclotomicBlocks
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧ Disjoint A C ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      obtain ⟨k,eq⟩ := dv
      have low : 2≤k := by
        by_contra! sm
        have k01 : k=0 ∨ k=1 := by omega
        rcases k01 with rfl|rfl
        · simp at eq
        · rw [Nat.mul_one] at eq
          have hpo := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (by have := (pr p hp).2; omega))
          have hqo := Nat.odd_iff.mp ((pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega))
          omega
      have := Nat.mul_le_mul_left q low
      have := (pr q hq).2
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧ Disjoint A C ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,dis,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,?_,right⟩
      · exact Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.notMem_erase q T) (cD h),dis⟩
      · rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
        linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,dis,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,dis.symm,left,right⟩


end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset Polynomial

private theorem block_product (B : ℕ) {n : ℕ} (odd : Odd n) :
    (∏d∈n.divisors,((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs)=B^n+1 := by
  have E := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one odd.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,odd.neg_pow] at E
  have A := congrArg Int.natAbs E
  change Int.natAbsHom (∏i∈n.divisors,(cyclotomic i ℤ).eval (-(B:ℤ)))=_ at A
  rw [map_prod] at A
  change (∏i∈n.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=(-(B:ℤ)^n-1).natAbs at A
  rw [A,show -(B:ℤ)^n-1=-((B:ℤ)^n+1) by ring,Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (B^n+1)

theorem four_blocks (B : ℕ) {p r : ℕ} (pp : p.Prime) (rp : r.Prime)
    (p3 : 3≤p) (r3 : 3≤r) (ne : p≠r) :
    ∃ X Y Z : ℕ, (B+1)*X=B^p+1 ∧ (B+1)*Y=B^r+1 ∧ (B+1)*X*Y*Z=B^(p*r)+1 := by
  let f := fun d : ℕ => ((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs
  have fo : f 1=B+1 := by simpa [f] using block_product B (n:=1) (by decide)
  have prs : (p*r).divisors=({1,p,r,p*r}:Finset ℕ) := by
    ext x
    simp only [Nat.mem_divisors,mul_ne_zero pp.ne_zero rp.ne_zero,and_true]
    constructor
    · intro h
      obtain ⟨b,c,bp,cr,bc⟩ := exists_dvd_and_dvd_of_dvd_mul h.1
      rcases (Nat.dvd_prime pp).1 bp with h|h <;> rcases (Nat.dvd_prime rp).1 cr with h2|h2 <;> simp_all
    · intro h
      simp only [mem_insert,mem_singleton] at h
      refine ⟨?_,mul_ne_zero pp.ne_zero rp.ne_zero⟩
      rcases h with rfl|rfl|rfl|rfl <;> simp
  have pg : p<p*r := by nlinarith only [Nat.mul_le_mul_left p r3,p3]
  have rg : r<p*r := by nlinarith only [Nat.mul_le_mul_right r p3,r3]
  have pa := block_product B (pp.odd_of_ne_two (by omega))
  have ra := block_product B (rp.odd_of_ne_two (by omega))
  have fa := block_product B ((pp.odd_of_ne_two (by omega)).mul (rp.odd_of_ne_two (by omega)))
  change (∏i∈p.divisors,f i)=_ at pa
  change (∏i∈r.divisors,f i)=_ at ra
  change (∏i∈(p*r).divisors,f i)=_ at fa
  rw [pp.divisors] at pa
  rw [rp.divisors] at ra
  rw [prs] at fa
  simp [ne,pp.ne_one.symm,rp.ne_one.symm,show 1≠p*r by omega,pg.ne,rg.ne,fo] at pa ra fa
  exact ⟨f p,f r,f (p*r),by simpa [mul_comm] using pa,by simpa [mul_comm] using ra,by simpa [mul_assoc,mul_comm,mul_left_comm] using fa⟩

end CyclotomicBlocks

namespace CyclotomicBlocks

theorem middle_range {B T X:ℕ} (b : 16≤B) (t : B*B≤T) (eq : (B+1)*X=B*T+1) :
    X<T ∧ B*T<B*X+T ∧ 4*B*X+3*T<4*B*T ∧
    (B=16 → 940*T<1000*X ∧ 1000*X<943*T) ∧
    (256≤B → 255*T<256*X ∧ 256*X≤257*T) := by
  have tG : 256≤T := (Nat.mul_le_mul b b).trans t
  have xt : X<T := by
    by_contra! h
    have m := Nat.mul_le_mul_left (B+1) h
    nlinarith only [eq,m,tG]
  have eq2 : B*(T-X)=X-1 := by
    have e := congrArg (fun z:ℕ=>B*z) (Nat.sub_add_cancel xt.le)
    have xv : 0<X := Nat.pos_of_ne_zero (fun hh=>by simp [hh] at eq)
    nlinarith only [eq,e,Nat.sub_add_cancel (show 1≤X by omega)]
  have d3 : 3*T+4<4*X := by
    by_contra! h
    have m := Nat.mul_le_mul_left B h
    have prod := Nat.mul_le_mul b (show 256≤T by omega)
    have cmp := Nat.mul_le_mul_left (T-4) b
    have dt := congrArg (fun z:ℕ=>B*z) (Nat.sub_add_cancel (show 4≤T by omega))
    nlinarith only [eq,m,cmp,dt,tG,b]
  refine ⟨xt,by nlinarith only [eq,xt],by nlinarith only [eq,d3],?_,?_⟩
  · rintro rfl
    omega
  · intro big
    have v := Nat.mul_le_mul_right (T-X) big
    have hd := Nat.sub_add_cancel xt.le
    have one := Nat.sub_le X 1
    constructor <;> omega

theorem top_range {B T U W X Y Z:ℕ} (b : 16≤B) (t : B*B≤T) (u : B*B≤U) (wp : 0<W)
    (x : (B+1)*X=B*T+1) (y : (B+1)*Y=B*U+1) (z : (B+1)*X*Y*Z=B*T*U*W+1) :
    W<Z ∧ B*Z≤(B+1)*W ∧ (B=16 → 53*W<50*Z) := by
  have tG : 256≤T := (Nat.mul_le_mul b b).trans t
  have uG : 256≤U := (Nat.mul_le_mul b b).trans u
  have xy : (B*T+1)*(B*U+1)*Z=(B+1)*(B*T*U*W+1) := by rw [←x,←y,←z];ring
  have pp : 0<(B*T+1)*(B*U+1) := by positivity
  have tu1 := Nat.mul_le_mul_left T uG
  have tu2 := Nat.mul_le_mul_right U tG
  have pos : T+U+1<T*U := by omega
  have lb : W<Z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(B*T+1)*(B*U+1))
    have m := Nat.mul_le_mul_left (B*W) (show T+U+2≤T*U by omega)
    nlinarith only [xy,m,Nat.mul_le_mul_right W (show 1≤B by omega),wp,b]
  have ub : B*Z≤(B+1)*W := by
    apply (Nat.mul_le_mul_left_iff pp).1
    have m := congrArg (fun v : ℕ=>B*v) xy
    have k : 1≤T*W := Nat.mul_pos (by omega) wp
    have one := Nat.mul_le_mul_left (B*(B+1)) k
    nlinarith only [m,one,Nat.zero_le (B^2*U*W),Nat.zero_le (B*U*W),Nat.zero_le (B*W),wp]
  refine ⟨lb,ub,?_⟩
  rintro rfl
  apply Nat.lt_of_mul_lt_mul_left (a:=(16*T+1)*(16*U+1))
  have d1 := Nat.mul_le_mul_right W tu1
  have d2 := Nat.mul_le_mul_right W tu2
  have e := congrArg (fun z : ℕ=>50*z) xy
  nlinarith only [d1,d2,e,Nat.mul_le_mul_right W (show 256≤T by omega),wp]

end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset

theorem price_bounds {Q S : Finset ℕ} {X j : ℕ}
    (pr : ∀p∈Q,p.Prime ∧ 3<p) (sub : S⊆Q)
    (cap : 65536*(∏p∈Q,(p+1))<73359*(∏p∈Q,p))
    (eq : X*(∏p∈S,(p+1))=j*(∏p∈S,p)) (xp : 0<X) :
    X≤j ∧ 65536*j<73359*X := by
  classical
  have mon (T : Finset ℕ) : (∏p∈T,p)≤∏p∈T,(p+1) := prod_le_prod' (fun i _=>Nat.le_succ i)
  have sp : 0<∏p∈S,p := prod_pos (fun i hi=>(pr i (sub hi)).1.pos)
  have cp : 0<∏p∈Q\S,p := prod_pos (fun i hi=>(pr i (mem_sdiff.mp hi).1).1.pos)
  have xle : X*(∏p∈S,p)≤j*(∏p∈S,p) := eq ▸ Nat.mul_le_mul_left X (mon S)
  have xc := prod_sdiff sub (f:=fun p : ℕ=>p)
  have yc := prod_sdiff sub (f:=fun p : ℕ=>p+1)
  have subcap : 65536*(∏p∈S,(p+1))<73359*(∏p∈S,p) := by
    by_contra! h
    have hh := Nat.mul_le_mul h (mon (Q\S))
    rw [←xc,←yc] at cap
    nlinarith only [cap,hh]
  refine ⟨(mul_le_mul_iff_left₀ sp).mp xle,?_⟩
  have h := Nat.mul_lt_mul_of_pos_left subcap xp
  apply (mul_lt_mul_iff_left₀ sp).mp
  calc
    65536*j*(∏p∈S,p)=65536*(X*(∏p∈S,(p+1))) := by rw [eq];ring
    _<73359*X*(∏p∈S,p) := by nlinarith only [h]

theorem middle_terminal {b n X j : ℕ} {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime ∧ 3<p) (bg : 16≤2^b)
    (sub : X<2^n) (lo : 2^b*2^n<2^b*X+2^n)
    (hi : 4*2^b*X+3*2^n<4*2^b*2^n)
    (price : X≤j ∧ 65536*j<73359*X)
    (eq : X*(∏p∈S,(p+1))=j*(∏p∈S,p)) (unit : ordCompl[2]j=1) :
    (b+1).Prime ∧ 2^(b+1)-1∈S := by
  let h:=j.factorization 2
  have js : 2^h=j := by simpa [h,unit] using Nat.ordProj_mul_ordCompl_eq_self j 2
  have ds := Nat.sub_add_cancel sub.le
  have dl : 2^b*(2^n-X)<2^n := by nlinarith only [lo,congrArg (fun v=>2^b*v) ds]
  have dm : 3*2^n<4*2^b*(2^n-X) := by nlinarith only [hi,congrArg (fun v=>4*2^b*v) ds]
  have half : 2^n<2*X := by
    have m := Nat.mul_le_mul_right (2^n-X) (show 2≤2^b by omega)
    omega
  have hn : h=n := by
    rcases lt_trichotomy h n with le|ee|ge
    · have pw := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show h+1≤n by omega)
      rw [pow_succ,js] at pw
      omega
    · exact ee
    · have pw := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show n+1≤h by omega)
      rw [pow_succ,js] at pw
      omega
  rw [hn] at js
  obtain ⟨k,kp,_,km,low,high⟩:=zero_terminal pr sub (js ▸ eq)
  have kn : k=b+1 := by
    by_contra! ne
    rcases le_or_gt k b with h|h
    · have pw := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) h
      have mult := Nat.mul_le_mul_left (2^n-X) pw
      nlinarith only [mult,low,dl]
    · have pw := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show b+2≤k by omega)
      rw [pow_add] at pw
      have mult := Nat.mul_le_mul_left (2^n-X) pw
      nlinarith only [mult,high,dm]
  exact kn ▸ ⟨kp,km⟩

theorem positive_pays {n X j:ℕ} (less : 2^n<X) (xj : X≤j) (jcap : j<2*2^n) :
    ordCompl[2] j≠1 := by
  intro unit
  let h:=j.factorization 2
  have js : 2^h=j := by simpa [h,unit] using Nat.ordProj_mul_ordCompl_eq_self j 2
  rcases le_or_gt h n with sm|bg
  · have pw:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) sm
    omega
  · have pw:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show n+1≤h by omega)
    rw [pow_succ,js] at pw
    omega

end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset
open scoped Classical

set_option maxHeartbeats 2400000 in
private theorem complete_divisors {d:ℕ} (dv : d∣73359) :
    d∈({1,3,9,11,13,19,27,33,39,57,99,117,143,171,209,247,297,351,429,513,627,741,1287,1881,2223,2717,3861,5643,6669,8151,24453,73359}:Finset ℕ) := by
  let S : Finset ℕ:={1,3,9,11,13,19,27,33,39,57,99,117,143,171,209,247,297,351,429,513,627,741,1287,1881,2223,2717,3861,5643,6669,8151,24453,73359}
  change d ∣ (27*11*13)*19 at dv
  obtain ⟨u,z,uu,zz,eqz⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨v,y,vv,yy,eqy⟩ := exists_dvd_and_dvd_of_dvd_mul uu
  obtain ⟨a,b,aa,bb,eqb⟩ := exists_dvd_and_dvd_of_dvd_mul vv
  have aL:= Nat.le_of_dvd (by decide : 0<27) aa
  have table : ∀k:Fin 28,k.val∣27 → k.val∈({1,3,9,27}:Finset ℕ) := by decide +kernel
  have aG:=table ⟨a,by omega⟩ aa
  have bG : b∈({1,11}:Finset ℕ) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (Nat.dvd_prime (by decide : Nat.Prime 11)).mp bb
  have yG : y∈({1,13}:Finset ℕ) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (Nat.dvd_prime (by decide : Nat.Prime 13)).mp yy
  have zG : z∈({1,19}:Finset ℕ) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (Nat.dvd_prime (by decide : Nat.Prime 19)).mp zz
  have all : ∀a∈({1,3,9,27}:Finset ℕ),∀b∈({1,11}:Finset ℕ),∀y∈({1,13}:Finset ℕ),∀z∈({1,19}:Finset ℕ),a*b*y*z∈S := by decide +kernel
  simpa only [eqz,eqy,eqb] using all a aG b bG y yG z zG

set_option maxHeartbeats 2400000 in
theorem charge_tables {j n : ℕ} (jp : 0<j) (dv : ordCompl[2] j∣73359)
    (floor : 9*2^n<10*j) (ceil : j<2*2^n) :
    let D:=ordCompl[2]j
    (255*2^n<256*j → 8*j<9*2^n → D∈({1,33,143,513,2223,73359}:Finset ℕ)) ∧
    (53*2^n<50*j → 1048576*j≤1247103*2^n → D∈({9,19,143,297,2223,73359}:Finset ℕ)) ∧
    (940*2^n<1000*j → 65536000*j≤69177537*2^n → D∈({1,33,247,513,3861,8151}:Finset ℕ)) := by
  intro D
  let h:=j.factorization 2
  have dc : 2^h*D=j := Nat.ordProj_mul_ordCompl_eq_self j 2
  have hn : h≤n := by
    by_contra! big
    have lim := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show n+1≤h by omega)
    rw [pow_succ] at lim
    have high : 2^h≤j := Nat.ordProj_le 2 jp.ne'
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have scale : 2^n=2^h*2^k := by rw [hk,pow_add]
  have lp {c b:ℕ} : c*2^n<b*j ↔ c*2^k<b*D := by
    calc
      _ ↔ 2^h*(c*2^k)<2^h*(b*D) := by simp only [scale,←dc,mul_assoc,mul_left_comm,mul_comm]
      _ ↔ _ := Nat.mul_lt_mul_left (Nat.two_pow_pos h)
  have up {b c:ℕ} : b*j≤c*2^n ↔ b*D≤c*2^k := by
    rw [←not_lt,←not_lt,lp]
  have up' {b c:ℕ} : b*j<c*2^n ↔ b*D<c*2^k := by
    calc
      _ ↔ 2^h*(b*D)<2^h*(c*2^k) := by simp only [scale,←dc,mul_assoc,mul_left_comm,mul_comm]
      _ ↔ _ := Nat.mul_lt_mul_left (Nat.two_pow_pos h)
  have fd := lp.mp floor
  have dcap := Nat.le_of_dvd (by decide : 0<73359) dv
  have small : k<18 := by
    by_contra! big
    have hbound:= Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
    change D≤73359 at dcap
    omega
  let C : Finset ℕ:={1,3,9,11,13,19,27,33,39,57,99,117,143,171,209,247,297,351,429,513,627,741,1287,1881,2223,2717,3861,5643,6669,8151,24453,73359}
  have check : ∀d∈C,∀ t:Fin 18,
      (255*2^t.val<256*d → 8*d<9*2^t.val → d∈({1,33,143,513,2223,73359}:Finset ℕ)) ∧
      (53*2^t.val<50*d → 1048576*d≤1247103*2^t.val → d∈({9,19,143,297,2223,73359}:Finset ℕ)) ∧
      (940*2^t.val<1000*d → 65536000*d≤69177537*2^t.val → d∈({1,33,247,513,3861,8151}:Finset ℕ)) := by decide +kernel
  have cert:=check D (complete_divisors dv) ⟨k,small⟩
  exact ⟨fun a b=>cert.1 (lp.mp a) (up'.mp b),fun a b=>cert.2.1 (lp.mp a) (up.mp b),fun a b=>cert.2.2 (lp.mp a) (up.mp b)⟩

end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset

theorem large_price {n x j:ℕ} (d : ordCompl[2]j∣73359) (price : x≤j ∧ 65536*j<73359*x)
    (lo : 255*2^n<256*x) (hi : 256*x≤257*2^n) :
    ordCompl[2]j ∈ ({1,33,143,513,2223,73359}:Finset ℕ) := by
  have low : 255*2^n<256*j := by omega
  have high : 8*j<9*2^n := by omega
  exact (charge_tables (by omega) d (by omega) (by omega)).1 low high

theorem low_positive_price {n x j:ℕ} (d : ordCompl[2]j∣73359)
    (price : x≤j ∧ 65536*j<73359*x)
    (lo : 53*2^n<50*x) (hi : 16*x≤17*2^n) :
    ordCompl[2]j ∈ ({9,19,143,297,2223,73359}:Finset ℕ) := by
  have low : 53*2^n<50*j := by omega
  have high : 1048576*j≤1247103*2^n := by omega
  exact (charge_tables (by omega) d (by omega) (by omega)).2.1 low high

theorem low_negative_price {n x j:ℕ} (d : ordCompl[2]j∣73359)
    (price : x≤j ∧ 65536*j<73359*x)
    (lo : 940*2^n<1000*x) (hi : 1000*x<943*2^n) :
    ordCompl[2]j ∈ ({1,33,247,513,3861,8151}:Finset ℕ) := by
  have low : 940*2^n<1000*j := by omega
  have high : 65536000*j≤69177537*2^n := by omega
  exact (charge_tables (by omega) d (by omega) (by omega)).2.2 low high

theorem large_positive_interval {B m x:ℕ} (bg : 256≤B) (lo : m<x) (hi : B*x≤(B+1)*m) :
    255*m<256*x ∧ 256*x≤257*m := by
  have sm := Nat.mul_le_mul_right (x-m) bg
  have sub := Nat.sub_add_cancel lo.le
  have bs := congrArg (fun t=>B*t) sub
  have cs := congrArg (fun t=>256*t) sub
  constructor
  · omega
  · nlinarith only [sm,bs,cs,hi]

set_option maxHeartbeats 1200000 in
theorem large_obstruction :
    ∀a∈({1,33,143,513,2223,73359}:Finset ℕ), ∀b∈({1,33,143,513,2223,73359}:Finset ℕ),
    ∀c∈({1,33,143,513,2223,73359}:Finset ℕ), ∀d∈({1,33,143,513,2223,73359}:Finset ℕ),
    a≠1 → b≠1 → (c≠1 ∨ d≠1) → a*b*(c*d)≠73359 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem low_obstruction :
    ∀a∈({9,19,143,297,2223,73359}:Finset ℕ), ∀b∈({9,19,143,297,2223,73359}:Finset ℕ),
    ∀c∈({1,33,247,513,3861,8151}:Finset ℕ), ∀d∈({1,33,247,513,3861,8151}:Finset ℕ),
    a*b*(c*d)≠73359 := by decide +kernel

end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset

theorem incompatible {b n m k h X Y Z:ℕ} {Q:Finset ℕ}
    (bcase : 2^b=16 ∨ 256≤2^b)
    (t : 2^b*2^b≤2^n) (u : 2^b*2^b≤2^m)
    (x : (2^b+1)*X=2^b*2^n+1) (y : (2^b+1)*Y=2^b*2^m+1)
    (z : (2^b+1)*X*Y*Z=2^b*2^n*2^m*2^k+1)
    (pr : ∀p∈Q,p.Prime ∧ 3<p)
    (bal : ((2^b+1)*Z)*(X*Y)*(∏p∈Q,(p+1)) = (2^h*73359)*(∏p∈Q,p))
    (cap : 65536*(∏p∈Q,(p+1))<73359*(∏p∈Q,p)) : False := by
  classical
  have bg : 16≤2^b := by omega
  have xr:=middle_range bg t x
  have yr:=middle_range bg u y
  have zr:=top_range bg t u (Nat.two_pow_pos k) x y z
  obtain ⟨V,vQ,W,wQ,v,w,vw,_,vEq,wEq⟩:=split_sources Q pr bal
  obtain ⟨A,aV,C,cV,i,j,ij,_,iE,jE⟩:=split_sources V (fun p hp=>pr p (vQ hp)) vEq
  obtain ⟨D,dW,F,fW,s,t',st,dis,sE,tE⟩:=split_sources W (fun p hp=>pr p (wQ hp)) wEq
  have Ap:=price_bounds pr (aV.trans vQ) cap iE (by positivity)
  have Zp:=price_bounds pr (cV.trans vQ) cap jE ((Nat.two_pow_pos k).trans zr.1)
  have Xp:=price_bounds pr (dW.trans wQ) cap sE (by by_contra! nh; simp [show X=0 by omega] at x)
  have Yp:=price_bounds pr (fW.trans wQ) cap tE (by by_contra! nh; simp [show Y=0 by omega] at y)
  have product : (i*j)*(s*t')=2^h*73359 := by rw [ij,st,vw]
  have charges : ordCompl[2]i*ordCompl[2]j*(ordCompl[2]s*ordCompl[2]t')=73359 := by
    have hch:=congrArg (fun n : ℕ=>ordCompl[2]n) product
    change ordCompl[2]((i*j)*(s*t'))=ordCompl[2](2^h*73359) at hch
    rw [Nat.ordCompl_self_pow_mul 73359 h Nat.prime_two] at hch
    simpa only [Nat.ordCompl_mul,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd 73359 Nat.prime_two).mpr (Or.inr (by decide))] using hch
  have ai : ordCompl[2]i∣73359 := charges ▸ ⟨ordCompl[2]j*ordCompl[2]s*ordCompl[2]t',by ring⟩
  have aj : ordCompl[2]j∣73359 := charges ▸ ⟨ordCompl[2]i*ordCompl[2]s*ordCompl[2]t',by ring⟩
  have as' : ordCompl[2]s∣73359 := charges ▸ ⟨ordCompl[2]i*ordCompl[2]j*ordCompl[2]t',by ring⟩
  have at' : ordCompl[2]t'∣73359 := charges ▸ ⟨ordCompl[2]i*ordCompl[2]j*ordCompl[2]s,by ring⟩
  rcases bcase with b16 | big
  · have aClass:=low_positive_price (n:=b) ai Ap (by rw [b16] <;> decide) (by rw [b16] <;> decide)
    have zClass:=low_positive_price (n:=k) aj Zp (zr.2.2 b16) (by simpa only [b16] using zr.2.1)
    have xClass:=low_negative_price (n:=n) as' Xp (xr.2.2.2.1 b16).1 (xr.2.2.2.1 b16).2
    have yClass:=low_negative_price (n:=m) at' Yp (yr.2.2.2.1 b16).1 (yr.2.2.2.1 b16).2
    exact low_obstruction _ aClass _ zClass _ xClass _ yClass charges
  · have aBounds:=large_positive_interval (x:=2^b+1) (m:=2^b) big (by omega) (by ring_nf <;> rfl)
    have zBounds:=large_positive_interval big zr.1 zr.2.1
    have ac:=large_price ai Ap aBounds.1 aBounds.2
    have zc:=large_price aj Zp zBounds.1 zBounds.2
    have xc:=large_price as' Xp (xr.2.2.2.2 big).1 (xr.2.2.2.2 big).2
    have yc:=large_price at' Yp (yr.2.2.2.2 big).1 (yr.2.2.2.2 big).2
    have aN:=positive_pays (n:=b) (X:=2^b+1) (by omega) Ap.1 (by omega)
    have zN:=positive_pays (n:=k) zr.1 Zp.1 (by omega)
    have middle : ordCompl[2]s≠1 ∨ ordCompl[2]t'≠1 := by
      by_contra! neither
      have one:=middle_terminal (fun p hp=>pr p (wQ (dW hp))) bg xr.1 xr.2.1 xr.2.2.1 Xp sE neither.1
      have two:=middle_terminal (fun p hp=>pr p (wQ (fW hp))) bg yr.1 yr.2.1 yr.2.2.1 Yp tE neither.2
      exact disjoint_left.mp dis one.2 two.2
    exact large_obstruction _ ac _ zc _ xc _ yc aN zN middle charges

end CyclotomicBlocks

namespace CyclotomicBlocks
open Finset

theorem supply_from_original {a:ℕ} {Q:Finset ℕ} (ha : 16≤a)
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) :
    (2^a+1)*(∏q∈Q,(q+1))=(2^(a-16)*73359)*(∏q∈Q,q) ∧
    65536*(∏q∈Q,(q+1))<73359*(∏q∈Q,q) := by
  let x:=∏q∈Q,q
  let y:=∏q∈Q,(q+1)
  change (2^a+1)*131072*y=2^(a+1)*73359*x at bal
  change (2^a+1)*y=(2^(a-16)*73359)*x ∧ 65536*y<73359*x
  have yp : 0<y := prod_pos (fun i _=>Nat.succ_pos i)
  rw [pow_succ] at bal
  have half : (2^a+1)*65536*y=2^a*73359*x := by nlinarith only [bal]
  have pw : (2:ℕ)^a=65536*2^(a-16) := calc
    _=2^(16+(a-16)) := congrArg (fun i=>(2:ℕ)^i) (by omega)
    _=_ := by rw [pow_add];norm_num
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0<65536 by decide)
    calc
      65536*((2^a+1)*y)=(2^a+1)*65536*y := by ring
      _=2^a*73359*x := half
      _=65536*((2^(a-16)*73359)*x) := by rw [pw];ring
  · by_contra! high
    have m:=Nat.mul_le_mul_left (2^a) high
    nlinarith only [half,m,yp]

theorem no_pair {a b p r:ℕ} {Q:Finset ℕ} (ha : 262≤a) (eq : a=b*(p*r))
    (four : 4∣b) (bp : 0<b) (pp : p.Prime) (rp : r.Prime) (pg : 3≤p) (rg : 3≤r)
    (ne : p≠r) (pr : ∀q∈Q,q.Prime ∧ 3<q)
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) : False := by
  obtain ⟨q,be⟩:=four
  have cases : 2^b=16 ∨ 256≤2^b := by
    rcases eq_or_ne b 4 with sm|bg
    · left;rw [sm];decide
    · right;exact Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 8≤b by omega)
  let n:=b*(p-1)
  let m:=b*(r-1)
  let k:=b*((p-1)*(r-1))
  have prg : p-1+1=p := by omega
  have rrg : r-1+1=r := by omega
  have ng : b+n=b*p := calc
    _=b*(p-1+1) := by dsimp [n];ring
    _=_ := by rw [prg]
  have mg : b+m=b*r := calc
    _=b*(r-1+1) := by dsimp [m];ring
    _=_ := by rw [rrg]
  have sg : b+n+m+k=a := calc
    _=b*((p-1+1)*(r-1+1)) := by dsimp [n,m,k];ring
    _=_ := by rw [prg,rrg,←eq]
  have ng' : (2:ℕ)^b*2^b≤2^n := by
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [n]
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left b (show 2≤p-1 by omega)
  have mg' : (2:ℕ)^b*2^b≤2^m := by
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [m]
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left b (show 2≤r-1 by omega)
  obtain ⟨X,Y,Z,xx,yy,zz⟩:=four_blocks (2^b) pp rp pg rg ne
  have ex : (2^b+1)*X=2^b*2^n+1 := by rw [xx,←pow_add,ng,pow_mul]
  have ey : (2^b+1)*Y=2^b*2^m+1 := by rw [yy,←pow_add,mg,pow_mul]
  have ez : (2^b+1)*X*Y*Z=2^a+1 := by rw [zz,eq,←pow_mul]
  obtain ⟨normal,cap⟩:=supply_from_original (by omega : 16≤a) bal
  refine incompatible (k:=k) (Z:=Z) (h:=a-16) cases ng' mg' ex ey ?_ pr ?_ cap
  · simpa only [←pow_add,sg] using ez
  · calc
      ((2^b+1)*Z)*(X*Y)*(∏p∈Q,(p+1)) = ((2^b+1)*X*Y*Z)*(∏p∈Q,(p+1)) := by ring
      _=_ := by rw [ez,normal]

end CyclotomicBlocks

namespace PrimePowerLayers
open Finset

/-- A proper prime divisor recurs after each Euler period. -/
theorem composite_period {b p q o : ℕ} (bp : 0<b) (p2 : 2≤p) (qp : q.Prime)
    (nd : ¬q∣p) (div : q∣b*p^o+1) (n : ℕ) (np : 0<n) :
    ¬(b*p^(o+(q-1)*n)+1).Prime := by
  have fer : p^(q-1) ≡ 1 [MOD q] := by
    simpa only [Nat.totient_prime qp] using Nat.ModEq.pow_totient (qp.coprime_iff_not_dvd.mpr nd).symm
  have eq : b*p^(o+(q-1)*n)+1 ≡ b*p^o+1 [MOD q] := by
    simpa only [pow_add,pow_mul,one_pow,mul_one,mul_assoc] using
      ((fer.pow n).mul_left (b*p^o)).add_right 1
  have dv := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr div))
  have pos : 0<(q-1)*n := Nat.mul_pos (by have := qp.two_le; omega) np
  have powcmp := (Nat.pow_lt_pow_iff_right (show 1<p by omega)).mpr (show o<o+(q-1)*n by omega)
  have lt := Nat.mul_lt_mul_of_pos_left powcmp bp
  have small := Nat.le_of_dvd (show 0<b*p^o+1 by omega) div
  intro prime
  have := (Nat.prime_dvd_prime_iff_eq qp prime).mp dv
  omega

theorem period_bound {b p q o e L : ℕ} (bp : 0<b) (p2 : 2≤p) (qp : q.Prime)
    (nd : ¬q∣p) (div : q∣b*p^o+1)
    (cap : ((range e).filter (fun i => ¬(b*p^i+1).Prime)).card≤L) :
    e ≤ o+(q-1)*(L+1) := by
  classical
  by_contra! h
  have count : (range (L+1)).card ≤ ((range e).filter (fun i => ¬(b*p^i+1).Prime)).card := by
    apply card_le_card_of_injOn (fun j => o+(q-1)*(j+1))
    · intro j hj
      have sz := mem_range.mp hj
      have lim := Nat.mul_le_mul_left (q-1) (show j+1≤L+1 by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),composite_period bp p2 qp nd div (j+1) (by omega)⟩
    · intro j _ k _ eq
      have mul : (q-1)*(j+1)=(q-1)*(k+1) := by simpa only [Nat.add_left_cancel_iff] using eq
      have := Nat.eq_of_mul_eq_mul_left (show 0<q-1 by have := qp.two_le; omega) mul
      omega
  rw [card_range] at count
  omega

theorem four_height {p e L : ℕ} (pp : p.Prime) (p5 : p≠5)
    (cap : ((range e).filter (fun i => ¬(4*p^i+1).Prime)).card≤L) :
    e ≤ 4*(L+1) := by
  have nd : ¬5∣p := fun d => p5 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d).symm
  simpa only [zero_add] using period_bound (b:=4) (o:=0) (by decide) pp.two_le (by decide : Nat.Prime 5) nd (by norm_num) cap

theorem eight_height {p e L : ℕ} (pp : p.Prime) (p3 : p≠3)
    (cap : ((range e).filter (fun i => ¬(8*p^i+1).Prime)).card≤L) :
    e ≤ 2*L := by
  classical
  have nd : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d).symm
  by_contra! h
  have ct : (range (L+1)).card ≤ ((range e).filter (fun i => ¬(8*p^i+1).Prime)).card := by
    apply card_le_card_of_injOn (fun j => 2*j)
    · intro j hj
      have sz := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
      change ¬(8*p^(2*j)+1).Prime
      rcases Nat.eq_zero_or_pos j with rfl|positive
      · norm_num
      · simpa only [zero_add] using composite_period (b:=8) (o:=0) (by decide) pp.two_le (by decide : Nat.Prime 3) nd (by norm_num) j positive
    · intro j _ k _ hjk
      dsimp at hjk
      omega
  rw [card_range] at ct
  omega

end PrimePowerLayers

namespace PrimePowerLayers
open Finset

theorem nested_layer {b p i : ℕ} (odd : Odd p) :
    (2^(b*p^i)+1) ∣ 2^(b*p^(i+1))+1 := by
  simpa only [one_pow,pow_succ,Nat.mul_assoc,pow_mul] using
    (odd.nat_add_dvd_pow_add_pow (x:=2^(b*p^i)) (y:=1))

theorem layer_product (b p : ℕ) (odd : Odd p) (e : ℕ) :
    (∏ i ∈ range e, (2^(b*p^(i+1))+1) / (2^(b*p^i)+1))*(2^b+1) =
      2^(b*p^e)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [prod_range_succ,mul_right_comm,ih]
      exact Nat.mul_div_cancel' (nested_layer odd)

end PrimePowerLayers

namespace PrimePowerLayers
open Finset

theorem selected_price {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : ι→ℕ)
    (N : ℕ) (cost : ℕ→ℕ) (add : ∀ x y : ℕ, 0<x → 0<y → cost (x*y)=cost x+cost y)
    (Y M : ℕ) (S : Finset ℕ) (mp : 0<M) (dv : M∣N)
    (pr : ∀p∈S,p.Prime ∧ 3<p)
    (costly : ∀ i∈I, ∀ T⊆S, ∀ j:ℕ, 0<j → j∣N →
      X i*(∏p∈T,(p+1))=j*(∏p∈T,p) → 0<cost j)
    (bal : ((∏i∈I,X i)*Y)*(∏p∈S,(p+1))=M*(∏p∈S,p)) : I.card ≤ cost M := by
  induction I using Finset.induction_on generalizing Y M S with
  | empty => simp
  | @insert i I hi ih =>
    have e : X i*((∏j∈I,X j)*Y)*(∏p∈S,(p+1))=M*(∏p∈S,p) := by
      simpa only [prod_insert hi,mul_assoc] using bal
    obtain ⟨A,aS,B,bS,j,k,jk,_,ja,kb⟩ := CyclotomicBlocks.split_sources S pr e
    have kp : 0<k := Nat.pos_of_ne_zero (fun h => by simp [h] at jk; omega)
    have jp : 0<j := Nat.pos_of_ne_zero (fun h => by simp [h] at jk; omega)
    have dj : j∣N := (dvd_mul_right j k).trans (jk ▸ dv)
    have dk : k∣N := (dvd_mul_left k j).trans (jk ▸ dv)
    have ht := costly i (mem_insert_self ..) A aS j jp dj ja
    have rest := ih Y k B kp dk (fun p h=>pr p (bS h))
      (fun i hi T ts=>costly i (mem_insert_of_mem hi) T (ts.trans bS)) kb
    rw [card_insert_of_notMem hi,←jk,add j k jp kp]
    omega

end PrimePowerLayers

namespace PrimePowerLayers
open Finset

theorem high_layer_class {v p a j : ℕ} {Q S : Finset ℕ}
    (bigv : 8≤v) (p3 : 3≤p) (odd : Odd p) (bad : ¬((v+1).Prime ∧ 2^(v+1)-1∈Q))
    (pr : ∀q∈Q,q.Prime ∧ 3<q) (sQ : S⊆Q)
    (cap : 65536*(∏q∈Q,(q+1))<73359*(∏q∈Q,q)) (jp : 0<j) (dvd : j∣2^(a+1)*73359)
    (ej : ((2^(v*p)+1)/(2^v+1))*(∏q∈S,(q+1))=j*(∏q∈S,q)) : ordCompl[2] j∈({33,143,513,2223,73359}:Finset ℕ) := by
  let X := (2^(v*p)+1)/(2^v+1)
  let n := v*(p-1)
  have v4 : 4≤v := by omega
  have lk := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) v4
  have big : 16≤2^v := lk
  have vpos : 0<v := by omega
  have dvd0 : 2^v+1∣2^(v*p)+1 := by
    simpa only [pow_mul,one_pow] using odd.nat_add_dvd_pow_add_pow (x:=2^v) (y:=1)
  have Xp : 0<X := Nat.div_pos (Nat.le_of_dvd (by positivity) dvd0) (by positivity)
  have sum : v+n=v*p := by
    dsimp [n]
    have h := congrArg (fun t:ℕ=>v*t) (Nat.sub_add_cancel (by omega : 1≤p))
    nlinarith only [h]
  have eq : (2^v+1)*X=2^v*2^n+1 := by
    rw [←pow_add,sum]
    exact Nat.mul_div_cancel' dvd0
  have lower : (2^v)*(2^v)≤2^n := by
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [n]
    have d := Nat.mul_le_mul_left v (show 2≤p-1 by omega)
    omega
  obtain ⟨sub,lo,hi,small,large⟩ := CyclotomicBlocks.middle_range big lower eq
  have price := CyclotomicBlocks.price_bounds pr sQ cap ej Xp
  change X≤j ∧ 65536*j<73359*X at price
  have nu : ordCompl[2] j≠1 := by
    intro u
    obtain ⟨kp,km⟩ := CyclotomicBlocks.middle_terminal (fun q h=>pr q (sQ h)) big sub lo hi price ej u
    exact bad ⟨kp,sQ km⟩
  have oddFix : ordCompl[2] (73359:ℕ)=73359 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr (by decide))
  have od := Nat.ordCompl_dvd_ordCompl_of_dvd dvd 2
  rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,one_mul,oddFix] at od
  have p256 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bigv
  have hh := large p256
  have tab := CyclotomicBlocks.large_price od price hh.1 (by omega : 256*X≤257*2^n)
  exact Finset.mem_insert.mp tab |>.resolve_left nu

theorem defect_layers {b p e : ℕ} (phase : b=4 ∨ 8≤b) (p3 : 3≤p) (odd : Odd p) {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ 3<q)
    (bal : ((2^(b*p^e)+1)*131072)*(∏q∈Q,(q+1))=(2^(b*p^e+1)*73359)*(∏q∈Q,q)) :
    ((range e).filter (fun i=>8≤b*p^i ∧ ¬((b*p^i+1).Prime ∧ 2^(b*p^i+1)-1∈Q))).card≤1 := by
  classical
  let a := b*p^e
  let X (i:ℕ) := (2^(b*p^(i+1))+1)/(2^(b*p^i)+1)
  let I := (range e).filter (fun i=>8≤b*p^i ∧ ¬((b*p^i+1).Prime ∧ 2^(b*p^i+1)-1∈Q))
  let N := 2^(a+1)*73359
  let cost := fun j : ℕ => j.factorization 11+j.factorization 19
  have dv : (∏i∈I,X i) ∣ ∏i∈range e,X i := Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..)
  obtain ⟨Y,hY⟩ := dv
  have eq := layer_product b p odd e
  change (∏i∈range e,X i)*(2^b+1)=_ at eq
  rw [hY] at eq
  have cap : 65536*(∏q∈Q,(q+1))<73359*(∏q∈Q,q) := by
    have pos : 0<∏q∈Q,(q+1) := prod_pos (by intros; omega)
    change ((2^a+1)*131072)*(∏q∈Q,(q+1))=(2^(a+1)*73359)*(∏q∈Q,q) at bal
    rw [pow_succ] at bal
    by_contra! h
    have h' := Nat.mul_le_mul_left (2^a*2) h
    nlinarith only [h',bal,pos]
  have sep : (2^b+1)*((∏i∈I,X i)*(Y*131072))*(∏q∈Q,(q+1))=N*(∏q∈Q,q) := by
    rw [←eq] at bal
    simpa only [N,a,mul_assoc,mul_comm,mul_left_comm] using bal
  obtain ⟨S,sQ,T,tQ,h,k,hk,_,base,rem⟩ := CyclotomicBlocks.split_sources Q pr sep
  have NP : 0<N := by dsimp [N]; positivity
  have hp : 0<h := Nat.pos_of_ne_zero (fun z=>by simp [z] at hk; omega)
  have kp : 0<k := Nat.pos_of_ne_zero (fun z=>by simp [z] at hk; omega)
  have dk : k∣N := hk ▸ dvd_mul_left k h
  have before := CyclotomicBlocks.price_bounds pr sQ cap base (by positivity)
  have oddFix : ordCompl[2] N=73359 := by
    dsimp only [N]
    rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,one_mul]
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr (by decide))
  have oddTotal : ordCompl[2] h * ordCompl[2] k=73359 := by
    rw [←Nat.ordCompl_mul,hk,oddFix]
  have dH : ordCompl[2] h∣73359 := ⟨_,oddTotal.symm⟩
  have posCost (j:ℕ) (jp:0<j) (hits : 11∣j ∨ 19∣j) : 0<cost j := by
    rcases hits with h11|h19
    · exact Nat.add_pos_left ((by decide : Nat.Prime 11).factorization_pos_of_dvd jp.ne' h11) _
    · exact Nat.add_pos_right _ ((by decide : Nat.Prime 19).factorization_pos_of_dvd jp.ne' h19)
  have add (x y : ℕ) (xp : 0<x) (yp : 0<y) : cost (x*y)=cost x+cost y := by
    dsimp [cost]
    rw [Nat.factorization_mul xp.ne' yp.ne']
    simp only [Finsupp.add_apply]
    omega
  have v11N : ¬11∣(2:ℕ)^(a+1) := fun d => (by decide : ¬11∣2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow d)
  have v19N : ¬19∣(2:ℕ)^(a+1) := fun d => (by decide : ¬19∣2) ((by decide : Nat.Prime 19).dvd_of_dvd_pow d)
  have sum : cost N=2 := by
    dsimp [cost,N]
    rw [Nat.factorization_mul (by positivity) (by decide)]
    simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd v11N,Nat.factorization_eq_zero_of_not_dvd v19N,zero_add]
    decide +kernel
  have cost_sum := add h k hp kp
  rw [hk,sum] at cost_sum
  have can (f : ℕ→ℕ) (fa : ∀ x y:ℕ,0<x → 0<y → f (x*y)=f x+f y)
      (g : ∀ j:ℕ, 0<j → j∣k → ordCompl[2] j∈({33,143,513,2223,73359}:Finset ℕ) → 0<f j) :
      I.card ≤ f k := by
    apply selected_price I X k f fa (Y*131072) k T kp (dvd_refl _) (fun q h=>pr q (tQ h)) _ rem
    intro i hi A aT j jp dj ej
    obtain ⟨bigv,bad⟩ := (mem_filter.mp hi).2
    have jj : ((2^((b*p^i)*p)+1)/(2^(b*p^i)+1))*(∏q∈A,(q+1))=j*(∏q∈A,q) := by
      simpa only [X,pow_succ p i,Nat.mul_assoc] using ej
    exact g j jp dj (high_layer_class bigv p3 odd bad pr (aT.trans tQ) cap jp (dj.trans dk) jj)
  have high_paid (hh : 11∣h ∨ 19∣h) : I.card≤1 := by
    have paid := posCost h hp hh
    have ct := can cost add (fun j jp _ H=>by
      have grid : ∀ d∈({33,143,513,2223,73359}:Finset ℕ),11∣d ∨ 19∣d := by decide
      exact posCost j jp ((grid _ H).imp (fun w=>w.trans (Nat.ordCompl_dvd _ _)) (fun w=>w.trans (Nat.ordCompl_dvd _ _))))
    omega
  rcases phase with rfl|bg
  · norm_num only [Nat.reducePow,Nat.reduceAdd] at before
    have ht : h=17 ∨ h=18 ∨ h=19 := by omega
    rcases ht with rfl|rfl|rfl
    · have d17 : 17∣N := hk ▸ dvd_mul_right 17 k
      change 17∣2^(a+1)*73359 at d17
      rcases (by decide : Nat.Prime 17).dvd_mul.mp d17 with d|d
      · exact ((by decide : ¬17∣2) ((by decide : Nat.Prime 17).dvd_of_dvd_pow d)).elim
      · exact ((by decide : ¬17∣73359) d).elim
    · have fix : ordCompl[2] (18:ℕ)=9 := by decide +kernel
      rw [fix] at oddTotal
      have one : ordCompl[2] k=8151 := by omega
      let f (z:ℕ) := z.factorization 11
      have fa (x y:ℕ) (xp:0<x) (yp:0<y) : f (x*y)=f x+f y := by
        simp only [f,Nat.factorization_mul xp.ne' yp.ne',Finsupp.add_apply]
      have ct := can f fa (fun j jp dj H=>by
        have divisible := Nat.ordCompl_dvd_ordCompl_of_dvd dj 2
        rw [one] at divisible
        have grid : ∀d∈({33,143,513,2223,73359}:Finset ℕ),d∣8151 → 11∣d := by decide
        exact (by decide : Nat.Prime 11).factorization_pos_of_dvd jp.ne' ((grid _ H divisible).trans (Nat.ordCompl_dvd _ _)))
      have v11 : N.factorization 11=1 := by
        dsimp [N]
        rw [Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd v11N,zero_add]
        decide +kernel
      have total := congrArg (fun z:ℕ=>z.factorization 11) hk
      simp only [Nat.factorization_mul (by decide : (18:ℕ)≠0) kp.ne',Finsupp.add_apply,v11] at total
      exact ct.trans (show k.factorization 11≤1 by omega)
    · exact high_paid (Or.inr (dvd_refl _))
  · have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bg
    change 256≤2^b at big
    have H := CyclotomicBlocks.large_price (n:=b) dH before (by omega) (by omega)
    have nu := CyclotomicBlocks.positive_pays (n:=b) (X:=2^b+1) (j:=h) (by omega) before.1 (by omega)
    have grid : ∀d∈({1,33,143,513,2223,73359}:Finset ℕ),d≠1 → 11∣d ∨ 19∣d := by decide
    exact high_paid ((grid _ H nu).imp (fun w=>w.trans (Nat.ordCompl_dvd _ _)) (fun w=>w.trans (Nat.ordCompl_dvd _ _)))

theorem one_layer {b p e : ℕ} (phase : b=4 ∨ 8≤b) (p3 : 3≤p) (odd : Odd p) {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ 3<q)
    (bal : ((2^(b*p^e)+1)*131072)*(∏q∈Q,(q+1))=(2^(b*p^e+1)*73359)*(∏q∈Q,q)) :
    ((range e).filter (fun i=>¬(b*p^i+1).Prime)).card≤1 := by
  classical
  apply le_trans (Finset.card_le_card _) (defect_layers phase p3 odd pr bal)
  intro i hi
  obtain ⟨ie,bad⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨ie,?_,fun h=>bad h.1⟩
  rcases phase with rfl|h
  · rcases Nat.eq_zero_or_pos i with rfl|ip
    · norm_num at bad
    · have cmp := Nat.pow_le_pow_right (show 0<p by omega) (show 1 ≤ i by omega)
      simp only [pow_one] at cmp
      omega
  · have cmp := Nat.mul_le_mul_left b (show 1≤p^i from Nat.pow_pos (by omega))
    simp only [mul_one] at cmp
    omega

end PrimePowerLayers

namespace PrimePowerLayers
open Finset
open scoped Classical

theorem eight_second {p : ℕ} {Q : Finset ℕ} (pp : p.Prime) (pg : 37≤p)
    (cap : ((range 2).filter (fun i=>8≤8*p^i ∧ ¬((8*p^i+1).Prime ∧ 2^(8*p^i+1)-1∈Q))).card≤1) :
    p%3=2 ∧ (8*p+1).Prime ∧ 2^(8*p+1)-1∈Q := by
  let bad := fun i : ℕ => 8≤8*p^i ∧ ¬((8*p^i+1).Prime ∧ 2^(8*p^i+1)-1∈Q)
  have first : bad 0 := by norm_num [bad]
  have second : (8*p+1).Prime ∧ 2^(8*p+1)-1∈Q := by
    by_contra miss
    have high : bad 1 := by simpa only [bad,pow_one] using And.intro (by omega : 8≤8*p) miss
    have both : ({0,1}:Finset ℕ) ⊆ (range 2).filter bad := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_filter.mpr ⟨by decide,first⟩
      · exact mem_filter.mpr ⟨by decide,high⟩
    have card:=card_le_card both
    change ((range 2).filter bad).card≤1 at cap
    have two : ({0,1}:Finset ℕ).card=2 := by decide
    omega
  refine ⟨?_,second⟩
  have np : ¬3∣p := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp h
    omega
  have ns : ¬3∣8*p+1 := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) second.1).mp h
    omega
  omega

end PrimePowerLayers

namespace PrimePowerLayers
open Finset

theorem two_bad {b p e i j : ℕ} (ij : i<j)
    (badI : ¬(b*p^i+1).Prime) (badJ : ¬(b*p^j+1).Prime)
    (cap : ((range e).filter (fun k=>¬(b*p^k+1).Prime)).card≤1) : e≤j := by
  classical
  by_contra! lt
  have sub : ({i,j} : Finset ℕ) ⊆ (range e).filter (fun k=>¬(b*p^k+1).Prime) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_filter.mpr ⟨mem_range.mpr (ij.trans lt),badI⟩
    · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨mem_range.mpr lt,badJ⟩
  have h := (card_le_card sub).trans cap
  simpa [ij.ne] using h

theorem odd_phase_height {t p e : ℕ} (t3 : 3≤t) (ot : Odd t) (pp : p.Prime)
    (cap : ((range e).filter (fun k=>¬(2^t*p^k+1).Prime)).card≤1) :
    e≤3 ∧ (p≠3 → e≤2) := by
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) t3
  change 8≤2^t at big
  have dv : 3∣2^t+1 := by
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have bad0 : ¬(2^t*p^0+1).Prime := by
    simp only [pow_zero,mul_one]
    intro prime
    have := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp dv
    omega
  by_cases p3 : p=3
  · subst p
    have eq4 := Nat.odd_iff.mp ot
    rcases (show t%4=1 ∨ t%4=3 by omega) with one|three
    · have hmod : 2^t ≡ 2 [MOD 5] := by
        have r : 2^t ≡ 2^(t%4) [MOD 5] := calc
          (2:ℕ)^t = 2^(t%4)*(2^4)^(t/4) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
          _ ≡ 2^(t%4)*1^(t/4) [MOD 5] := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow _).mul_left _
          _ = 2^(t%4) := by simp
        simpa only [one,pow_one] using r
      have mm := ((hmod.mul_right (3^3)).add_right 1).trans (by decide : 2*3^3+1≡0 [MOD 5])
      have bad3 : ¬(2^t*3^3+1).Prime := by
        intro prime
        have := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp (Nat.modEq_zero_iff_dvd.mp mm)
        norm_num at this
        omega
      exact ⟨two_bad (by decide) bad0 bad3 cap,fun impossible=>(impossible rfl).elim⟩
    · have hmod : 2^t ≡ 8 [MOD 5] := by
        have r : 2^t ≡ 2^(t%4) [MOD 5] := calc
          (2:ℕ)^t = 2^(t%4)*(2^4)^(t/4) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
          _ ≡ 2^(t%4)*1^(t/4) [MOD 5] := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow _).mul_left _
          _ = 2^(t%4) := by simp
        rw [three] at r
        exact r
      have mm := ((hmod.mul_right (3^1)).add_right 1).trans (by decide : 8*3^1+1≡0 [MOD 5])
      have bad1 : ¬(2^t*3^1+1).Prime := by
        intro prime
        have := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp (Nat.modEq_zero_iff_dvd.mp mm)
        norm_num at this
        omega
      exact ⟨(two_bad (by decide) bad0 bad1 cap).trans (by decide),fun impossible=>(impossible rfl).elim⟩
  · have nd : ¬3∣p := fun d=>p3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d).symm
    have bad2 : ¬(2^t*p^2+1).Prime :=
      composite_period (b:=2^t) (o:=0) (by positivity) pp.two_le (by decide : Nat.Prime 3) nd (by simpa using dv) 1 (by decide)
    have est := two_bad (by decide) bad0 bad2 cap
    exact ⟨est.trans (by decide),fun _=>est⟩

theorem odd_divisor_height {t p e l : ℕ} (tp : 0<t) (p2 : 2≤p)
    (l2 : 1<l) (odd : Odd l) (div : l∣t)
    (cap : ((range e).filter (fun k=>¬(2^t*p^k+1).Prime)).card≤1) : e≤l := by
  obtain ⟨d,hd⟩ := div
  have dp : 0<d := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd; omega)
  have x2 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1 ≤ d by omega)
  change 2 ≤ 2^d at x2
  have shape : 2^t=(2^d)^l := by rw [hd,Nat.mul_comm l d,pow_mul]
  have composite (x:ℕ) (x2:2≤x) : ¬(x^l+1).Prime := by
    intro prime
    have dvd : x+1∣x^l+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (x:=x) (y:=1)
    have sz := (Nat.pow_lt_pow_iff_right (show 1<x by omega)).mpr l2
    simp only [pow_one] at sz
    rcases (Nat.dvd_prime prime).mp dvd with h|h <;> omega
  apply two_bad (i:=0) (show 0<l by omega) _ _ cap
  · simpa only [shape,pow_zero,mul_one] using composite (2^d) x2
  · rw [shape,←mul_pow]
    apply composite
    have sz := Nat.mul_le_mul x2 p2
    omega

end PrimePowerLayers

namespace PrimePowerLayers
open Finset

private theorem inert_factor {n:ℕ} (res:n%3=2) : ∃q:ℕ, q.Prime ∧ q∣n ∧ q%3=2 := by
  by_contra! miss
  have all : ∀ q∈n.primeFactorsList,q≡1 [MOD 3] := by
    intro q h
    have qd := Nat.dvd_of_mem_primeFactorsList h
    have nr := miss q (Nat.prime_of_mem_primeFactorsList h) qd
    have nz : ¬q%3=0 := fun e=>by have d := (Nat.dvd_of_mod_eq_zero e).trans qd; omega
    change q%3=1%3
    omega
  have prod (s:List ℕ) (one : ∀q∈s,q≡1 [MOD 3]) : s.prod ≡ 1 [MOD 3] := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simpa only [List.prod_cons,mul_one] using
        (one x (by simp)).mul (ih (fun q h=>one q (by simp [h])))
  have eq := prod _ all
  rw [Nat.prod_primeFactorsList (by omega : n≠0)] at eq
  change n%3=1%3 at eq
  omega

theorem linear_height {t p e : ℕ} (two : 2≤t) (pp : p.Prime)
    (cap : ((range e).filter (fun k=>¬(2^t*p^k+1).Prime)).card≤1) :
    e≤2*2^t ∧ (¬(2^t+1).Prime → e≤2^t) := by
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) two
  change 4≤2^t at big
  rcases Nat.even_or_odd t with et|ot
  · obtain ⟨k,ek⟩:=et
    have mod3 : 2^t≡1 [MOD 3] := by
      have tt : t=2*k := by omega
      rw [tt,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2≡1 [MOD 3] by decide).pow k
    have res : (2^t+1)%3=2 := by
      exact mod3.add_right 1
    obtain ⟨q,qp,qd,qr⟩ := inert_factor res
    have ql := Nat.le_of_dvd (by positivity : 0<2^t+1) qd
    by_cases same : p=q
    · have pm : p≡2 [MOD 3] := by
        change p%3=2%3
        simpa only [same] using qr
      have dv1 := Nat.modEq_zero_iff_dvd.mp (((mod3.mul (pm.pow 1)).add_right 1).trans (by decide : 1*2^1+1≡0 [MOD 3]))
      have dv3 := Nat.modEq_zero_iff_dvd.mp (((mod3.mul (pm.pow 3)).add_right 1).trans (by decide : 1*2^3+1≡0 [MOD 3]))
      have bl {j:ℕ} (dvd : 3∣2^t*p^j+1) : ¬(2^t*p^j+1).Prime := by
        intro prime
        have le := Nat.le_mul_of_pos_right (2^t) (pow_pos pp.pos j)
        have eq := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp dvd
        omega
      have h := two_bad (by decide : 1<3) (bl dv1) (bl dv3) cap
      constructor <;> omega
    · have nd : ¬q∣p := fun h=>same ((Nat.prime_dvd_prime_iff_eq qp pp).mp h).symm
      have cert : q∣2^t*p^0+1 := by simpa only [pow_zero,mul_one] using qd
      have hg := period_bound (o:=0) (Nat.two_pow_pos t) pp.two_le qp nd cert cap
      refine ⟨by omega,?_⟩
      intro composite
      have b0 : ¬(2^t*p^0+1).Prime := by simpa only [pow_zero,mul_one] using composite
      have bl := composite_period (o:=0) (Nat.two_pow_pos t) pp.two_le qp nd cert 1 (by decide)
      simp only [mul_one,zero_add] at bl
      have rest := two_bad (show 0<q-1 by have := qp.two_le;omega) b0 bl cap
      omega
  · have t3 : 3≤t := by have h := Nat.odd_iff.mp ot; omega
    have hi := (odd_phase_height t3 ot pp cap).1
    constructor <;> omega

end PrimePowerLayers

open Finset Function
open scoped Classical

/-- A high power of two. Bound its index. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 20≤t →
    let a:=2^t
    (let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0) → t≤T

/-- Odd prime powers on the four-times-odd branch. Only the base prime needs a bound. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ p e : ℕ, p.Prime → 67≤p → 0<e → e≤8 →
    let a:=4*p^e
    (let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    ((range e).filter (fun i => 8≤4*p^i ∧ ¬((4*p^i+1).Prime ∧ 2^(4*p^i+1)-1∈S))).card≤1 ∧
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0) → p≤P

/-- Odd prime powers on the eight-times-odd branch. Only the base prime needs a bound. -/
def H3 : Prop :=
  ∃ P : ℕ, ∀ p e : ℕ, p.Prime → 37≤p → 0<e → e≤2 →
    let a:=8*p^e
    (let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    (e=2 → p%3=2 ∧ (8*p+1).Prime ∧ 2^(8*p+1)-1∈S) ∧
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0) → p≤P

/-- High dyadic phase with one odd prime. The height is bounded explicitly in terms of the dyadic index. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ t p e : ℕ, 20≤t → p.Prime → 3≤p → 0<e →
    e≤2*2^t → (¬(2^t+1).Prime → e≤2^t) →
    (Odd t → e≤3 ∧ (p≠3 → e≤2)) →
    (∀ l : ℕ, 1<l → Odd l → l∣t → e≤l) →
    let a:=2^t*p^e
    (let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    ((range e).filter (fun i => 8≤(2^t)*p^i ∧ ¬(((2^t)*p^i+1).Prime ∧ 2^((2^t)*p^i+1)-1∈S))).card≤1 ∧
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0) → max t p≤B

/-- A bound for the original statement bounds each of the four arithmetic families. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H3) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  obtain ⟨A,all⟩:=parent
  let test := fun (a : ℕ) =>
    let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0
  have get {t u a : ℕ} (form : a=2^t*u) (ou : Odd u) (phase : t=2 ∨ t=3 ∨ 20≤t)
      (low : t≤3 → ∃p e : ℕ,p.Prime ∧ u=p^e ∧ 257<2^t*p) (big : 262≤a) (pass : test a) : a≤A := by
    obtain ⟨ev,fv,sv,sh⟩:=EvenSeed.phase_hypotheses form ou phase low
    obtain ⟨Q,gq,eq⟩:=(EvenSeed.canonical_test_iff (by omega) ev fv).2 pass
    apply all a big ev fv sv sh _ Q gq eq
    intro odd
    have:=Nat.even_iff.mp ev
    omega
  have powlo {p e : ℕ} (pp : p.Prime) (ep : 0<e) : p≤p^e := by
    simpa using Nat.pow_le_pow_right pp.pos (show 1≤e by omega)
  have high (t : ℕ) (tg : 20≤t) : 262≤2^t := by
    have pow:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) tg
    omega
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  · intro t tg a pass
    have h:=get (u:=1) (by rw [mul_one]) (by decide) (Or.inr (Or.inr tg)) (by intro h;omega) (high t tg) pass
    exact (Nat.lt_two_pow_self (n:=t)).le.trans h
  · intro p e pp pg ep _ a pass
    have p3 : p≠2 := by omega
    have pe:=powlo pp ep
    have h:=get (t:=2) (u:=p^e) (a:=4*p^e) rfl (pp.odd_of_ne_two p3).pow (Or.inl rfl)
      (fun _=>⟨p,e,pp,rfl,by norm_num;omega⟩) (by omega) pass.2
    omega
  · intro p e pp pg ep _ a pass
    have p3 : p≠2 := by omega
    have pe:=powlo pp ep
    have h:=get (t:=3) (u:=p^e) (a:=8*p^e) rfl (pp.odd_of_ne_two p3).pow (Or.inr (Or.inl rfl))
      (fun _=>⟨p,e,pp,rfl,by norm_num;omega⟩) (by omega) pass.2
    omega
  · intro t p e tg pp pg ep _ _ _ _ a pass
    have pe:=powlo pp ep
    have base:=high t tg
    have ppos:=pp.pos
    have h:=get (t:=t) (u:=p^e) rfl (pp.odd_of_ne_two (by omega)).pow (Or.inr (Or.inr tg))
      (by intro h;omega) (by nlinarith only [base,pe,ppos,Nat.mul_le_mul_left (2^t) (show 1≤p^e by omega)]) pass.2
    apply max_le <;> apply le_trans _ h
    · exact (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
    · exact pe.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

open Finset Function
open scoped Classical

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H3 := by
  rintro ⟨D,pure⟩ ⟨P,fourCase⟩ ⟨R,eightCase⟩ ⟨K,highCase⟩
  let B := max 20 (max D (max P (max R K)))
  let E := 2*2^B
  let test := fun (a : ℕ) =>
    let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    let S := step^[a] m.primeFactors
    (∀ q∈S, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ ¬5∣q+1 ∧ ¬7∣q+1) ∧
      a=16+∑q∈S,(q+1).factorization 2 ∧
      ∀ r∈S∪({3,11,13,19}:Finset ℕ), m.factorization r + ∑q∈S,(q+1).factorization r =
        (73359:ℕ).factorization r + if r∈S then 1 else 0
  let closure := fun a : ℕ =>
    let m := 2^a+1
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q =>
      (q+1).primeFactors.filter (fun r => ¬r∣2*73359 ∧ r<q))
    step^[a] m.primeFactors
  let markers := fun b p e : ℕ => ((range e).filter (fun i => 8≤b*p^i ∧
    ¬((b*p^i+1).Prime ∧ 2^(b*p^i+1)-1∈closure (b*p^e)))).card≤1
  have bg : 20≤B := by dsimp [B];omega
  have bd : D≤B ∧ P≤B ∧ R≤B ∧ K≤B := by dsimp [B];omega
  refine ⟨2^B*(B+1)^E,?_⟩
  intro a big ev five sieve shifts _ Q good bal
  have ap : 0 < a := by omega
  have pass : test a := (EvenSeed.canonical_test_iff ap ev five).1 ⟨Q,good,bal⟩
  have qs : Q=closure a := ((EvenSeed.seed_description ap ev five good).1 bal).1.trans (EvenSeed.finite_reach a)
  have pr (q : ℕ) (qm : q∈Q) : q.Prime ∧ 3<q := by
    obtain ⟨qp,exc,_,_⟩:=good q qm
    have q2:=qp.two_le
    have n2 : q≠2 := fun h=>exc (h ▸ (by decide : 2∈({2,3,5,7,11,13,19,23,137,547}:Finset ℕ)))
    have n3 : q≠3 := fun h=>exc (h ▸ (by decide : 3∈({2,3,5,7,11,13,19,23,137,547}:Finset ℕ)))
    exact ⟨qp,by omega⟩
  let t:=a.factorization 2
  let u:=ordCompl[2] a
  obtain ⟨form,ou,phase⟩:=EvenSeed.dyadic_phase ap (EvenSeed.four_dvd ev five) sieve shifts
  change a=2^t*u at form
  change Odd u at ou
  change t=2 ∨ t=3 ∨ 20≤t at phase
  have tt : 2≤t := by omega
  have noPair (b p r : ℕ) (bp : 0 < b) (dvd : 4∣b) (pp : p.Prime) (rp : r.Prime)
      (pg : 3≤p) (rg : 3≤r) (nr : p≠r) (ab : a=b*p*r) : False :=
    CyclotomicBlocks.no_pair big (by simpa only [mul_assoc] using ab) dvd bp pp rp pg rg nr pr bal
  rcases EvenSeed.factor_shape form ou tt noPair with single | ⟨p,e,pp,pg,ep,ue⟩
  · rw [single,mul_one] at form
    have tg : 20≤t := by
      rcases phase with two|three|h
      · rw [two] at form;omega
      · rw [three] at form;omega
      · exact h
    have tb := pure t tg (form ▸ pass)
    have pow := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (tb.trans bd.1)
    rw [form]
    exact pow.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  · rw [ue] at form
    have base : 2^t=4 ∨ 8≤2^t := by
      rcases phase with t2|t3|later
      · left;rw [t2];decide
      · right;rw [t3];decide
      · right;exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤t by omega)
    have comp := PrimePowerLayers.one_layer (b:=2^t) (e:=e) base pg (pp.odd_of_ne_two (by omega))
      pr (form ▸ bal)
    have mk : markers (2^t) p e := by
      have raw := PrimePowerLayers.defect_layers (b:=2^t) (e:=e) base pg (pp.odd_of_ne_two (by omega))
        pr (form ▸ bal)
      change ((range e).filter (fun i=>8≤2^t*p^i ∧
        ¬((2^t*p^i+1).Prime ∧ 2^(2^t*p^i+1)-1∈closure (2^t*p^e)))).card≤1
      rw [←form,←qs]
      exact raw
    have allHeight := PrimePowerLayers.linear_height tt pp comp
    have pExp : test (2^t*p^e) := form ▸ pass
    have both : t≤B ∧ p≤B := by
      rcases phase with t2|t3|later
      · have form4 : a=4*p^e := by simpa only [t2,show (2:ℕ)^2=4 by decide] using form
        have floor := (EvenSeed.low_prime_floor (Or.inl (rfl : 4=4)) pp pg ep form4 sieve).1 rfl
        have c4 : ((range e).filter (fun i=>¬(4*p^i+1).Prime)).card≤1 := by simpa only [t2,show (2:ℕ)^2=4 by decide] using comp
        have height := PrimePowerLayers.four_height pp (by omega) c4
        have cap := fourCase p e pp floor ep height ⟨by simpa only [t2,show (2:ℕ)^2=4 by decide] using mk,form4 ▸ pass⟩
        exact ⟨by omega,cap.trans bd.2.1⟩
      · have form8 : a=8*p^e := by simpa only [t3,show (2:ℕ)^3=8 by decide] using form
        have floor := (EvenSeed.low_prime_floor (Or.inr (rfl : 8=8)) pp pg ep form8 sieve).2 rfl
        have c8 : ((range e).filter (fun i=>¬(8*p^i+1).Prime)).card≤1 := by simpa only [t3,show (2:ℕ)^3=8 by decide] using comp
        have height := PrimePowerLayers.eight_height pp (by omega) c8
        have take : markers 8 p e := by simpa only [t3,show (2:ℕ)^3=8 by decide] using mk
        have double : e=2 → p%3=2 ∧ (8*p+1).Prime ∧ 2^(8*p+1)-1∈closure (8*p^e) := by
          rintro rfl
          exact PrimePowerLayers.eight_second pp floor take
        have cap := eightCase p e pp floor ep height ⟨double,form8 ▸ pass⟩
        exact ⟨by omega,cap.trans bd.2.2.1⟩
      · have short (ot : Odd t) := PrimePowerLayers.odd_phase_height (by omega : 3≤t) ot pp comp
        have divisor (l : ℕ) (lg : 1<l) (odd : Odd l) (div : l∣t) :=
          PrimePowerLayers.odd_divisor_height (by omega : 0 < t) pp.two_le lg odd div comp
        have k := highCase t p e later pp pg ep allHeight.1 allHeight.2 short divisor ⟨mk,pExp⟩
        have bounds := (max_le_iff.mp k)
        exact ⟨bounds.1.trans bd.2.2.2,bounds.2.trans bd.2.2.2⟩
    have bb := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) both.1
    have eh : e≤E := allHeight.1.trans (Nat.mul_le_mul_left 2 bb)
    have pe := (Nat.pow_le_pow_left (show p≤B+1 by omega) e).trans (Nat.pow_le_pow_right (Nat.succ_pos _) eh)
    rw [form]
    exact Nat.mul_le_mul bb pe

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1
