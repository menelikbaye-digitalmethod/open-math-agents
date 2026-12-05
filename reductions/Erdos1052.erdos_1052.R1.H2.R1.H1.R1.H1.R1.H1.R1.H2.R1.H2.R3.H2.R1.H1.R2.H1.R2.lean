import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2
import Mathlib

/-! Prime-power factors of the odd binary exponent force cubic-character witnesses modulo thirteen. The exponent-seven balance and forced prime chain are from the preceding reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2_H1_R2
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1 (hK37 seventeen_dvd sum_v3_le_seven)

/-- The new factor differs from one at exactly the 17-adic depth of b-1,
even when reduction modulo seventeen alone cannot distinguish b from one. -/
lemma layer_depth {X b C : ℕ} (big : 1<X) (bgt : 1<b) (ob : Odd b)
    (xm : 17∣X+1) (eq : X^b+1=(X+1)*C) :
    1<C ∧ padicValNat 17 (C-1)=padicValNat 17 (b-1) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h,bh⟩ := ob
  have hp : 0<h := by omega
  have cgt : 1<C := by
    have high : X<X^b := by simpa only [pow_one] using Nat.pow_lt_pow_right big bgt
    by_contra! le
    have := Nat.mul_le_mul_left (X+1) le
    omega
  have xx : 1<X^2 := one_lt_pow₀ big (by decide)
  have xxh : 1<(X^2)^h := one_lt_pow₀ xx hp.ne'
  have square : X^2-1=(X+1)*(X-1) := by
    zify [xx.le,big.le]
    ring
  have num : (X+1)*(C-1)=X*((X^2)^h-1) := by
    have power : X^b = (X^2)^h*X := by rw [bh,pow_succ,pow_mul]
    rw [power] at eq
    zify [cgt.le,xxh.le] at eq ⊢
    linear_combination -eq
  have notX : ¬17∣X := by omega
  have notSub : ¬17∣X-1 := by omega
  have sub0 := padicValNat.eq_zero_of_not_dvd notSub
  have x0 := padicValNat.eq_zero_of_not_dvd notX
  have x2 : ¬17∣X^2 := fun d => notX ((by decide : Nat.Prime 17).dvd_of_dvd_pow d)
  have div : 17∣X^2-1 := by rw [square]; exact xm.trans (dvd_mul_right ..)
  have lte := padicValNat.pow_sub_pow (p:=17) (y:=1) (by decide : Odd 17) xx
    div x2 hp.ne'
  rw [one_pow] at lte
  rw [square,padicValNat.mul (by omega) (by omega),sub0,add_zero] at lte
  have v := congrArg (padicValNat 17) num
  rw [padicValNat.mul (by omega) (by omega),padicValNat.mul (by omega) (by omega),x0,zero_add,lte] at v
  have bh' : b-1=2*h := by omega
  rw [bh',padicValNat.mul (by decide) hp.ne',padicValNat.eq_zero_of_not_dvd (by decide : ¬17∣2),zero_add]
  exact ⟨cgt,Nat.add_left_cancel v⟩

lemma high_character {F b : ℕ} (gt : 1<F) (depth : padicValNat 17 (F-1)=padicValNat 17 (b-1)) :
    (F:ZMod (17^(padicValNat 17 (b-1)+1)))^1≠1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let K := 17^(padicValNat 17 (b-1)+1)
  rw [pow_one]
  intro h
  have m : F ≡ 1 [MOD K] := (ZMod.natCast_eq_natCast_iff F 1 K).mp (by simpa using h)
  have d := (Nat.modEq_iff_dvd' gt.le).mp m.symm
  have v := (padicValNat_dvd_iff_le (p:=17) (by omega : F-1≠0)).mp d
  omega

lemma plus_dvd {h m : ℕ} (odd : Odd m) (d : h∣m) :
    16^h+1 ∣ 16^m+1 := by
  obtain ⟨k,rfl⟩ := d
  have ok := odd.of_dvd_nat (dvd_mul_left k h)
  simpa only [pow_mul,one_pow] using ok.nat_add_dvd_pow_add_pow (16^h) 1

lemma product_character {C t K : ℕ} (nz : C≠0) (bad : (C:ZMod t)^K≠1) :
    ∃ q∈C.primeFactors, (q:ZMod t)^K≠1 := by
  by_contra! h
  apply bad
  have eq := Nat.prod_primeFactors_pow_factorization nz
  calc
    (C:ZMod t)^K = ((∏ q∈C.primeFactors,q^C.factorization q : ℕ):ZMod t)^K := congrArg (fun n : ℕ => (n:ZMod t)^K) eq
    _ = ∏ q∈C.primeFactors, ((q:ZMod t)^K)^C.factorization q := by
      push_cast
      rw [← Finset.prod_pow]
      exact prod_congr rfl (fun q _ => pow_right_comm ..)
    _ = 1 := prod_eq_one (fun q hq => by rw [h q hq,one_pow])

/-- Consecutive powers of a prime equal to two modulo three switch 16^h+1
between four and ten modulo thirteen. Their ratio has nontrivial fourth power. -/
lemma layer_character {b j C : ℕ} (bm : b%3=2)
    (eq : 16^(b^(j+1))+1=(16^(b^j)+1)*C) : (C:ZMod 13)^4≠1 := by
  have per (n : ℕ) : (16:ZMod 13)^n=(16:ZMod 13)^(n%3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3,pow_add,pow_mul,show (16:ZMod 13)^3=1 by decide,one_pow,mul_one]
  have phase : b^j%3=1 ∨ b^j%3=2 := by
    clear eq
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,Nat.mul_mod,bm]; rcases ih with h|h <;> rw [h] <;> decide
  have h := congrArg (fun n : ℕ => (n:ZMod 13)) eq
  push_cast at h
  rw [per (b^(j+1)),per (b^j),pow_succ,Nat.mul_mod,bm] at h
  rcases phase with z|z
  · rw [z] at h
    revert h
    generalize (C:ZMod 13)=x
    decide +revert
  · rw [z] at h
    revert h
    generalize (C:ZMod 13)=x
    decide +revert

/-- A new prime of a squarefree layer has exact order twice the incoming prime power. -/
lemma fresh_order {b j q : ℕ} (bp : b.Prime) (qp : q.Prime) (q2 : q≠2)
    (hit : q∣16^(b^(j+1))+1) (fresh : ¬q∣16^(b^j)+1) :
    orderOf (16:ZMod q)=2*b^(j+1) := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := 16
  have non : (1:ZMod q)≠ -1 := by
    intro same
    have zero : (2:ZMod q)=0 := by linear_combination same
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using zero)))
  have neg : x^(b^(j+1))= -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at z
    dsimp [x]
    linear_combination z
  have div : orderOf x∣2*b^(j+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,neg]
    norm_num
  have nd : ¬ orderOf x∣b^(j+1) := fun dv => non ((orderOf_dvd_iff_pow_eq_one.mp dv).symm.trans neg)
  have even : 2∣orderOf x := by
    by_contra d
    exact nd ((Nat.prime_two.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left div)
  obtain ⟨a,ha⟩ := even
  rw [ha] at div
  have av := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div)
  obtain ⟨k,kl,ak⟩ := (Nat.dvd_prime_pow bp).mp av
  by_contra neq
  have small : k ≤ j := by
    by_contra! big
    have same : k=j+1 := by omega
    exact neq (by change orderOf x=_; rw [ha,ak,same])
  have dvd : orderOf x ∣ 2*b^j := by rw [ha,ak]; exact Nat.mul_dvd_mul_left _ (pow_dvd_pow b small)
  have root := orderOf_dvd_iff_pow_eq_one.mp dvd
  rw [mul_comm,pow_mul] at root
  rcases sq_eq_one_iff.mp root with pos|minus
  · have bad := neg
    rw [pow_succ,pow_mul,pos,one_pow] at bad
    exact non bad
  · apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change x^(b^j)+1=0
    rw [minus,neg_add_cancel]

/-- At minus one the alternating geometric quotient of odd length b equals b. -/
lemma layer_seventeen {X b C : ℕ} (ob : Odd b) (minus : (X:ZMod 17)= -1)
    (eq : X^b+1=(X+1)*C) : (C:ZMod 17)=(b:ZMod 17) := by
  have geom := geom_sum_mul_neg (-(X:ℤ)) b
  rw [ob.neg_pow] at geom
  have a : ((X:ℤ)+1)*(C:ℤ)=(X:ℤ)^b+1 := by exact_mod_cast eq.symm
  have e : (C:ℤ) = ∑ i∈range b, (-(X:ℤ))^i := by
    apply mul_left_cancel₀ (show (X:ℤ)+1 ≠ 0 by positivity)
    rw [a]
    linear_combination -geom
  have cast := congrArg (fun z : ℤ => (z:ZMod 17)) e
  push_cast at cast
  simpa only [minus,neg_neg,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using cast

/-- Every tagged divisor of a squarefree prime-power layer has the full layer order. -/
lemma labelled_layer {m b j : ℕ} (om : Odd m) (bp : b.Prime) (powdiv : b^(j+1)∣m)
    (square : ∀ q : ℕ,q.Prime → ¬q*q∣16^m+1) :
    ∃ C : ℕ, 0<C ∧ C∣16^m+1 ∧ C%3=1 ∧ (C:ZMod 17)=(b:ZMod 17) ∧
      (b%3=2 → (C:ZMod 13)^4≠1) ∧ (C:ZMod (17^(padicValNat 17 (b-1)+1)))^1≠1 ∧
      ∀ q, q.Prime → q∣C → q≠17 ∧ orderOf (16:ZMod q)=2*b^(j+1) := by
  have ob : Odd b := om.of_dvd_nat ((dvd_pow_self b (Nat.succ_ne_zero j)).trans powdiv)
  let X := 16^(b^j)
  obtain ⟨C,eq⟩ := ob.nat_add_dvd_pow_add_pow X 1
  rw [one_pow] at eq
  have eq' : 16^(b^(j+1))+1=(X+1)*C := by simpa only [pow_succ b j,pow_mul] using eq
  have total := plus_dvd om powdiv
  have csub : C∣16^m+1 := (show C∣16^(b^(j+1))+1 by rw [eq']; exact dvd_mul_left ..).trans total
  have xc : (X:ZMod 17)= -1 := by
    dsimp [X]
    push_cast
    rw [show (16:ZMod 17)= -1 by decide,(show Odd (b^j) from ob.pow).neg_one_pow]
  have x17 : 17∣X+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [xc,neg_add_cancel]
  have cm : C%3=1 := by
    have e := congrArg (fun n : ℕ => (n:ZMod 3)) eq'
    dsimp only [X] at e
    push_cast at e
    rw [show (16:ZMod 3)=1 by decide,one_pow,one_pow] at e
    have cf : (C:ZMod 3)=1 := by
      revert e
      generalize (C:ZMod 3)=z
      decide +revert
    exact (ZMod.natCast_eq_natCast_iff C 1 3).mp (by simpa using cf)
  have xgt : 1<X := one_lt_pow₀ (by decide : 1<(16:ℕ)) (pow_pos bp.pos j).ne'
  obtain ⟨cgt,depth⟩ := layer_depth xgt bp.one_lt ob x17 eq
  refine ⟨C,by omega,csub,cm,layer_seventeen ob xc eq,fun bm => layer_character bm eq',high_character cgt depth,?_⟩
  intro q qp qc
  have new : ¬q∣X+1 := fun old => square q qp ((show q*q∣16^(b^(j+1))+1 by rw [eq']; exact Nat.mul_dvd_mul old qc).trans total)
  have q2 : q≠2 := by
    rintro rfl
    have z := qc.trans csub
    have a := (ZMod.natCast_eq_zero_iff _ _).mpr z
    push_cast at a
    rw [show (16:ZMod 2)=0 by decide,zero_pow (by obtain ⟨k,eq⟩ := om; omega),zero_add] at a
    exact one_ne_zero a
  exact ⟨fun e => new (e ▸ x17),fresh_order bp qp q2 (qc.trans (by rw [eq']; exact dvd_mul_left ..)) new⟩

lemma ternary_slots {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2) (h3 : 3∉P)
    {a : ℕ} (balance : (2^a+1)*(1+3^7)* ∏ p∈P,(p+1)=2^(a+1)*3^7*∏ p∈P,p)
    (fixed : ({5,17,23,137}:Finset ℕ)⊆P) :
    ((P \ {5,17,23,137}).filter (fun z => z%3=2)).card≤2 := by
  let K : Finset ℕ := {5,17,23,137}
  let D := (P \ K).filter (fun z => z%3=2)
  have total := sum_v3_le_seven pr h3 balance
  have partition := sum_sdiff fixed (f:=fun z => (z+1).factorization 3)
  have cost : 5 ≤ ∑ z∈K,(z+1).factorization 3 := by
    have a := Nat.prime_three.factorization_pos_of_dvd (by decide : 6≠0) (by decide)
    have b := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 18≠0)).mp (by decide : 3^2∣18)
    have c := Nat.prime_three.factorization_pos_of_dvd (by decide : 24≠0) (by decide)
    have d := Nat.prime_three.factorization_pos_of_dvd (by decide : 138≠0) (by decide)
    simp only [K,sum_insert (by decide : 5∉({17,23,137}:Finset ℕ)),sum_insert (by decide : 17∉({23,137}:Finset ℕ)),
      sum_insert (by decide : 23∉({137}:Finset ℕ)),sum_singleton]
    change 5 ≤ (6:ℕ).factorization 3+((18:ℕ).factorization 3+((24:ℕ).factorization 3+(138:ℕ).factorization 3))
    omega
  have units : D.card ≤ ∑ z∈D,(z+1).factorization 3 := by
    have s := card_nsmul_le_sum D (fun z => (z+1).factorization 3) 1 (fun z hz => by
      have m := (mem_filter.mp hz).2
      exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega))
    simpa using s
  have sub : (∑ z∈D,(z+1).factorization 3)≤ ∑ z∈P\K,(z+1).factorization 3 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; exact Nat.zero_le _)
  change (∑ z∈P\K,(z+1).factorization 3)+(∑ z∈K,(z+1).factorization 3)=_ at partition
  change D.card≤2
  omega

lemma kernel_data {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (ex : n.factorization 3=7)
    (res : padicValNat 2 n%8=4) (five : 5∣n) (power : padicValNat 2 n=4*m) (om : Odd m) :
    (∀ q : ℕ,q.Prime → ¬q*q∣16^m+1) ∧
    ∀ q s : ℕ,q.Prime → s.Prime → q≠s → q≠17 → s≠17 →
      q∣16^m+1 → s∣16^m+1 → q%3=2 → s%3=2 →
      ∀ z : ℕ,z.Prime → z≠2 → z∣n → z%3=2 → z∈({5,17,23,137,q,s}:Finset ℕ) := by
  classical
  have nz := hn.2.ne'
  have simple : ∀ r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2≤n.factorization r := fun high => r3 ((rep r).mp ⟨rp,r2,(rp.pow_dvd_iff_le_factorization nz).mpr high⟩)
    omega
  have tr : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by rw [ex]; decide),nz⟩
  obtain ⟨pr,E⟩ := kernel_balance_one hn tr (by decide) simple
  rw [ex,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have mem (z : ℕ) (zp : z.Prime) (z2 : z≠2) (z3 : z≠3) : z∈P ↔ z∣n := by
    simp [P,mem_erase,Nat.mem_primeFactors,zp,z2,z3,nz]
  have h3 : 3∉P := by simp [P]
  have key : 2^padicValNat 2 n+1=16^m+1 := by rw [power,pow_mul]; norm_num
  obtain ⟨close,root,_,alone,square,_,core,_⟩ := facts pr hK37 E
  have excl {z : ℕ} (zd : z∣16^m+1) : z≠2 ∧ z≠3 ∧ z≠5 := by
    have pos : m≠0 := by obtain ⟨k,e⟩ := om; omega
    refine ⟨?_,?_,?_⟩ <;> rintro rfl
    · have h := (ZMod.natCast_eq_zero_iff _ _).mpr zd
      push_cast at h
      rw [show (16:ZMod 2)=0 by decide,zero_pow pos,zero_add] at h
      exact one_ne_zero h
    · have h := (ZMod.natCast_eq_zero_iff _ _).mpr zd
      push_cast at h
      rw [show (16:ZMod 3)=1 by decide,one_pow] at h
      exact (by decide : (1:ZMod 3)+1≠0) h
    · have h := (ZMod.natCast_eq_zero_iff _ _).mpr zd
      push_cast at h
      rw [show (16:ZMod 5)=1 by decide,one_pow] at h
      exact (by decide : (1:ZMod 5)+1≠0) h
  constructor
  · intro q qp qq
    have ⟨q2,q3,_⟩ := excl ((dvd_mul_right q q).trans qq)
    exact square q qp q2 (by simpa using q3) (key ▸ qq)
  have f5 : 5∈P := (mem 5 (by decide) (by decide) (by decide)).mpr five
  have f17 : 17∈P := root 17 (by decide) (by decide) (by decide) (seventeen_dvd res)
  have f547 : 547∈P := core 547 (by norm_num) (by decide) (by decide) (by decide)
  have f137 : 137∈P := close 137 (by decide) (by decide) (by decide) 547 f547 (by decide)
  have f23 : 23∈P := close 23 (by decide) (by decide) (by decide) 137 f137 (by decide)
  have fixed : ({5,17,23,137}:Finset ℕ)⊆P := by simp [insert_subset_iff,f5,f17,f23,f137]
  let D := (P\{5,17,23,137}).filter (fun z => z%3=2)
  have cap : D.card≤2 := ternary_slots pr h3 E fixed
  have take {z : ℕ} (zp : z.Prime) (zd : z∣16^m+1) (z17 : z≠17) (zm : z%3=2) : z∈D := by
    obtain ⟨z2,z3,z5⟩ := excl zd
    have away := alone z zp z2 (by simpa using z3) (key ▸ zd)
    have z23 : z≠23 := fun h => away 137 f137 (h ▸ by decide)
    have z137 : z≠137 := fun h => away 547 f547 (h ▸ by decide)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨root z zp z2 (by simpa using z3) (key ▸ zd),by simp [z5,z17,z23,z137]⟩,zm⟩
  intro q s qp sp qs q17 s17 qd sd qm sm z zp z2 zn zm
  by_contra out
  have z3 : z≠3 := by omega
  have hout : z∉({5,17,23,137}:Finset ℕ) ∧ z≠q ∧ z≠s := by simpa [not_or,and_assoc] using out
  have zD : z∈D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem z zp z2 z3).mpr zn,hout.1⟩,zm⟩
  have sub : ({z,q,s}:Finset ℕ)⊆D := by simp [insert_subset_iff,zD,take qp qd q17 qm,take sp sd s17 sm]
  have card := card_le_card sub
  simp [hout.2.1,hout.2.2,qs] at card
  omega

lemma first_character {x : ZMod 17} (nz : x≠0) (one : x≠1) :
    ∃ k∈({1,2,4,8}:Finset ℕ), x^k≠1 ∧ x^(2*k)=1 := by
  fin_cases x <;> first | contradiction | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩ | exact ⟨4,by decide,by decide,by decide⟩ | exact ⟨8,by decide,by decide,by decide⟩

lemma twin_in_layer {C q : ℕ} (cp : 0<C) (cm : C%3=1) (qd : q∣C)
    (qm : q%3=2) (square : ¬q*q∣C) :
    ∃ s∈C.primeFactors,s≠q ∧ s%3=2 := by
  obtain ⟨R,eq⟩ := qd
  have rm : R%3=2 := by rw [eq,Nat.mul_mod,qm] at cm; omega
  have bad : (R:ZMod 3)^1≠1 := by
    rw [pow_one]
    intro same
    have e : R%3=1 := (ZMod.natCast_eq_natCast_iff R 1 3).mp (by simpa using same)
    omega
  obtain ⟨s,hs,ne⟩ := product_character (by omega : R≠0) bad
  have sr := Nat.dvd_of_mem_primeFactors hs
  have sc : s∣C := eq ▸ sr.mul_left q
  have sm1 : s%3≠1 := by
    intro h
    apply ne
    rw [pow_one]
    exact (ZMod.natCast_eq_natCast_iff s 1 3).mpr h
  have sm0 : s%3≠0 := fun h => (show ¬3∣R by omega) ((Nat.dvd_of_mod_eq_zero h).trans sr)
  exact ⟨s,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hs,sc,cp.ne'⟩,
    fun h => square (by rw [eq]; exact Nat.mul_dvd_mul_left q (h ▸ sr)),by omega⟩

lemma reconstruct {m B : ℕ} (mp : 0 < m)
    (bounded : ∀ b∈m.primeFactors,b^m.factorization b≤B) :
    m≤(max 1 B)^(B+1) := by
  let P := m.primeFactors
  have sub : P ⊆ range (B+1) := by
    intro b hb
    have pos := (Nat.prime_of_mem_primeFactors hb).factorization_pos_of_dvd mp.ne' (Nat.dvd_of_mem_primeFactors hb)
    have low : b ≤ b^(m.factorization b) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hb).pos (show 1 ≤ m.factorization b from pos)
    exact mem_range.mpr (Nat.lt_succ_of_le (low.trans (bounded b hb)))
  have card : P.card ≤ B+1 := by simpa using card_le_card sub
  calc
    m = ∏ b∈P,b^m.factorization b := Nat.prod_primeFactors_pow_factorization mp.ne'
    _ ≤ ∏ _b∈P,max 1 B := prod_le_prod' (fun b hb => (bounded b hb).trans (le_max_right ..))
    _ = (max 1 B)^P.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) card

/-- Bound the order of a seed prime detected at the first nontrivial 17-adic precision for b equal to one modulo 51. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    12 ≤ padicValNat 2 n →
    ∀ m : ℕ, padicValNat 2 n=4*m → Odd m →
    ∀ b j q : ℕ, b.Prime → 0<j → b%3=1 → b%17=1 → q∈(16^m+1).primeFactors → q≠17 → orderOf (16:ZMod q)=2*b^j → (q:ZMod (17^(padicValNat 17 (b-1)+1)))≠1 → orderOf (16:ZMod q)≤B

/-- Bound binary orders marked by a character test modulo seventeen at the order of the exponent prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    12 ≤ padicValNat 2 n →
    ∀ m : ℕ, padicValNat 2 n=4*m → Odd m →
    ∀ b j k q : ℕ, b.Prime → 0<j → k∈({1,2,4,8}:Finset ℕ) →
    (b:ZMod 17)^k≠1 → (b:ZMod 17)^(2*k)=1 →
    q∈(16^m+1).primeFactors → q≠17 → orderOf (16:ZMod q)=2*b^j →
    (q:ZMod 17)^k≠1 → orderOf (16:ZMod q)≤B

/-- Bound binary orders marked by a cubic character modulo thirteen, with the exceptional ternary pair specified. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    12 ≤ padicValNat 2 n →
    ∀ m : ℕ, padicValNat 2 n=4*m → Odd m →
    ∀ b j q : ℕ, b.Prime → 0<j → b%17=1 → b%3=2 →
    q∈(16^m+1).primeFactors → q≠17 → orderOf (16:ZMod q)=2*b^j → (q:ZMod 13)^4≠1 →
    (q%3=1 ∨ (q%3=2 ∧ ∃ s∈(16^m+1).primeFactors, s≠q ∧ s≠17 ∧ s%3=2 ∧
      orderOf (16:ZMod s)=orderOf (16:ZMod q) ∧
      ∀ z : ℕ,z.Prime → z≠2 → z∣n → z%3=2 → z∈({5,17,23,137,q,s}:Finset ℕ))) →
    orderOf (16:ZMod q)≤B

lemma seed_order_le {q m : ℕ} (om : Odd m) (qd : q∣16^m+1) : orderOf (16:ZMod q)≤2*m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  push_cast at z
  have neg : (16:ZMod q)^m = -1 := by linear_combination z
  apply orderOf_le_of_pow_eq_one (by obtain ⟨k,h⟩ := om; omega)
  rw [mul_comm,pow_mul,neg]
  norm_num

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,bd⟩ := h
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  · intro n hn rep ex res five seven thirteen high m shape om b j q bp jp b3 b17 qs _ _ tag
    have lim := bd n hn rep ex res five seven thirteen high
    have := seed_order_le om (Nat.dvd_of_mem_primeFactors qs)
    omega
  · intro n hn rep ex res five seven thirteen high m shape om b j k q bp jp kset lo hi qs _ _ tag
    have lim := bd n hn rep ex res five seven thirteen high
    have := seed_order_le om (Nat.dvd_of_mem_primeFactors qs)
    omega
  · intro n hn rep ex res five seven thirteen high m shape om b j q bp jp bm bn qs _ _ tag pair
    have lim := bd n hn rep ex res five seven thirteen high
    have := seed_order_le om (Nat.dvd_of_mem_primeFactors qs)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro ⟨A,one⟩ ⟨B,two⟩ ⟨C,three⟩
  let L := max A (max B C)
  refine ⟨4*(max 1 L)^(L+1),?_⟩
  intro n hn rep ex res five seven thirteen high
  let m := padicValNat 2 n / 4
  have shape : padicValNat 2 n=4*m := by dsimp [m]; omega
  have om : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  obtain ⟨square,budget⟩ := kernel_data hn rep ex res five shape om
  have mp : 0 < m := by omega
  have bound (b : ℕ) (hb : b∈m.primeFactors) : b^m.factorization b≤L := by
    have bp := Nat.prime_of_mem_primeFactors hb
    have pos := bp.factorization_pos_of_dvd mp.ne' (Nat.dvd_of_mem_primeFactors hb)
    have div := Nat.ordProj_dvd m b
    change b^m.factorization b∣m at div
    obtain ⟨j,jh⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [jh] at div ⊢
    obtain ⟨F,fp,fd,fm,f17,f13,lift,tag⟩ := labelled_layer om bp div square
    have inSeed {z : ℕ} (hs : z∈F.primeFactors) : z∈(16^m+1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hs,(Nat.dvd_of_mem_primeFactors hs).trans fd,by positivity⟩
    have witness {z : ℕ} (hs : z∈F.primeFactors) := tag z (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs)
    by_cases b17 : b%17=1
    · by_cases b3 : b%3=2
      · obtain ⟨q,qs,char⟩ := product_character fp.ne' (f13 b3)
        obtain ⟨q17,qo⟩ := witness qs
        have qp := Nat.prime_of_mem_primeFactors qs
        have qd := Nat.dvd_of_mem_primeFactors qs
        have branch : q%3=1 ∨ (q%3=2 ∧ ∃ s∈(16^m+1).primeFactors, s≠q ∧ s≠17 ∧ s%3=2 ∧
            orderOf (16:ZMod s)=orderOf (16:ZMod q) ∧
            ∀ z : ℕ,z.Prime → z≠2 → z∣n → z%3=2 → z∈({5,17,23,137,q,s}:Finset ℕ)) := by
          by_cases yes : q%3=1
          · exact Or.inl yes
          have no : ¬3∣F := by omega
          have nm : q%3≠0 := fun h => no ((Nat.dvd_of_mod_eq_zero h).trans qd)
          have qm : q%3=2 := by omega
          obtain ⟨s,ss,sq,sm⟩ := twin_in_layer fp fm qd qm (fun d => square q qp (d.trans fd))
          obtain ⟨s17,so⟩ := witness ss
          exact Or.inr ⟨qm,s,inSeed ss,sq,s17,sm,so.trans qo.symm,
            budget q s qp (Nat.prime_of_mem_primeFactors ss) sq.symm q17 s17 (qd.trans fd)
              ((Nat.dvd_of_mem_primeFactors ss).trans fd) qm sm⟩
        have small := three n hn rep ex res five seven thirteen high m shape om b (j+1) q bp (by omega) b17 b3 (inSeed qs) q17 qo char branch
        rw [qo] at small
        exact (show b^(j+1)≤C by omega).trans ((le_max_right B C).trans (le_max_right ..))
      · have bn : b%3≠0 := by
          intro zero
          have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three bp).mp (Nat.dvd_of_mod_eq_zero zero)
          omega
        obtain ⟨q,qs,mark⟩ := product_character fp.ne' lift
        obtain ⟨q17,qo⟩ := witness qs
        have small := one n hn rep ex res five seven thirteen high m shape om b (j+1) q bp (by omega) (by omega) b17 (inSeed qs) q17 qo (by simpa using mark)
        rw [qo] at small
        exact (show b^(j+1)≤A by omega).trans (le_max_left ..)
    · have bn : (b:ZMod 17)≠0 := by
        intro zero
        have z0 : (F:ZMod 17)=0 := f17.trans zero
        have dv := (ZMod.natCast_eq_zero_iff _ _).mp z0
        exact (tag 17 (by decide) dv).1 rfl
      have b1 : (b:ZMod 17)≠1 := fun h => b17 ((ZMod.natCast_eq_natCast_iff b 1 17).mp (by simpa using h))
      obtain ⟨k,ks,klo,khi⟩ := first_character bn b1
      obtain ⟨q,qs,ch⟩ := product_character fp.ne' (show (F:ZMod 17)^k≠1 by rwa [f17])
      obtain ⟨q17,qo⟩ := witness qs
      have small := two n hn rep ex res five seven thirteen high m shape om b (j+1) k q bp (by omega) ks klo khi (inSeed qs) q17 qo ch
      rw [qo] at small
      exact (show b^(j+1)≤B by omega).trans ((le_max_left B C).trans (le_max_right ..))
  rw [shape]
  exact Nat.mul_le_mul_left 4 (reconstruct mp bound)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2_H1_R2
