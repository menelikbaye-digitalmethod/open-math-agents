import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1
import Mathlib

/-!
In the branch with 37 from Eli Powell’s reduction, canceling the ten fixed
primes leaves the odd factor 1476189 = 3²·11·13·31·37. An integer gap and
a count of Mersenne primes force the largest remaining prime above 48,838,100.

For a last prime below 2^128, division with remainder gives its only possible
value. For a last prime at least 2^128, the relative error at the previous
set is already below 1/(2^128−1). Each odd divisor then gives a finite
interval of exponents to test. Reinserting a prime proves the converse.
Both tests restrict the least prime of the preceding set to seven values.
For this bound we apply Adam Carter’s prime-path estimates from the merged
ancestor, using the four primes 11, 13, 31, 37 and the two factors of 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1

namespace TerminalFactors
open Finset
open scoped Classical

theorem odd_strip {n : ℕ} (h : Odd n) : ordCompl[2] n = n := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).2
  right
  obtain ⟨k,hk⟩ := h
  omega

theorem terminal_form {X Y C u : ℕ} (ypos : 0<Y) (odd : Odd (C*X)) :
    ((∃ b : ℕ, Y ∣ 2^b*(C*X)) ∧ 2^u*Y < 3*(C*X) ∧
      2^256*(3*(C*X)) ≤ (2^256+1)*(2^u*Y)) ↔
    ∃ T : ℕ, ordCompl[2] Y*T=C*X ∧ 2^(u+Y.factorization 2)<3*T ∧
      2^256*(3*T)≤(2^256+1)*2^(u+Y.factorization 2) := by
  let D := ordCompl[2] Y
  have dp : 0<D := Nat.ordCompl_pos 2 ypos.ne'
  have dec : 2^(Y.factorization 2)*D=Y := Nat.ordProj_mul_ordCompl_eq_self Y 2
  have scaled : 2^(u+Y.factorization 2)*D=2^u*Y := by rw [pow_add,Nat.mul_assoc,dec]
  constructor
  · rintro ⟨⟨b,bd⟩,low,high⟩
    have dd := Nat.ordCompl_dvd_ordCompl_of_dvd bd 2
    rw [Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,odd_strip odd] at dd
    obtain ⟨T,hT⟩ := dd
    refine ⟨T,hT.symm,?_,?_⟩
    · apply (Nat.mul_lt_mul_right dp).1
      calc
        2^(u+Y.factorization 2)*D = 2^u*Y := by rw [pow_add,Nat.mul_assoc,dec]
        _ < 3*(C*X) := low
        _ = (3*T)*D := by rw [hT]; change 3*(D*T)=_;ring
    · apply (Nat.mul_le_mul_right_iff dp).1
      calc
        2^256*(3*T)*D = 2^256*(3*(C*X)) := by rw [hT];change _=2^256*(3*(D*T));ring
        _ ≤ (2^256+1)*(2^u*Y) := high
        _ = (2^256+1)*2^(u+Y.factorization 2)*D := by rw [mul_assoc,scaled]
  · rintro ⟨T,hT,low,high⟩
    change D*T=C*X at hT
    refine ⟨⟨Y.factorization 2, T, ?_⟩,?_,?_⟩
    · rw [←hT,←Nat.mul_assoc,dec]
    · calc
        2^u*Y = 2^(u+Y.factorization 2)*D := by rw [pow_add,Nat.mul_assoc,dec]
        _ < (3*T)*D := Nat.mul_lt_mul_of_pos_right low dp
        _ = 3*(C*X) := by rw [←hT];ring
    · calc
        2^256*(3*(C*X)) = (2^256*(3*T))*D := by rw [←hT];ring
        _ ≤ ((2^256+1)*2^(u+Y.factorization 2))*D := Nat.mul_le_mul_right _ high
        _ = (2^256+1)*(2^u*Y) := by rw [mul_assoc,scaled]

theorem exponent_floor {h T : ℕ} (lo : 2^h<3*T)
    (hi : 2^256*(3*T)≤(2^256+1)*2^h) : 257≤h := by
  by_contra! hh
  have h256 : h≤256 := by omega
  have lim : 2^h ≤ (2:ℕ)^256 := Nat.pow_le_pow_right (by decide) h256
  have d := Nat.mul_le_mul_left ((2:ℕ)^256) (show 2^h+1≤3*T by omega)
  have eq : 2^h=2^256 := by nlinarith
  have atMost : 3*T≤2^256+1 := by
    rw [eq] at hi
    omega
  rw [eq] at lo
  omega

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem length_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

theorem prod_length {S : Finset ℕ} (ps : ∀p∈S,p.Prime) :
    (∏p∈S,p).primeFactorsList.length=S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S pn ih =>
    have pp := ps p (mem_insert_self ..)
    have rest (r : ℕ) (hr : r∈S) := ps r (mem_insert_of_mem hr)
    have pos : 0<∏r∈S,r := prod_pos (fun r hr => (rest r hr).pos)
    rw [prod_insert pn,card_insert_of_notMem pn,length_mul pp.pos pos,ih rest,Nat.primeFactorsList_prime pp]
    simp [Nat.add_comm]

theorem successor_count (S : Finset ℕ) :
    S.card ≤ (ordCompl[2] (∏r∈S,(r+1))).primeFactorsList.length+
      (S.filter (fun r => ordCompl[2] (r+1)=1)).card := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.factorization_one]
  | @insert p S pn ih =>
    have pos : 0<∏r∈S,(r+1) := prod_pos (fun r _ => by omega)
    have op := Nat.ordCompl_pos 2 (show p+1≠0 by omega)
    rw [prod_insert pn,card_insert_of_notMem pn,Nat.ordCompl_mul,length_mul op (Nat.ordCompl_pos 2 pos.ne')]
    by_cases po : ordCompl[2] (p+1)=1
    · simp [filter_insert,po, show p∉S.filter (fun r => ordCompl[2] (r+1)=1) by simp [pn]]
      omega
    · have ne := (Nat.primeFactorsList_ne_nil (ordCompl[2](p+1))).2 (by omega)
      have lp : 0<(ordCompl[2](p+1)).primeFactorsList.length := List.length_pos_iff.2 ne
      simp [filter_insert,po]
      omega

theorem terminal_rank {S : Finset ℕ} {C T : ℕ} (ps : ∀p∈S,p.Prime)
    (cp : 0<C) (bal : ordCompl[2](∏p∈S,(p+1))*T=C*(∏p∈S,p)) :
    T.primeFactorsList.length ≤ C.primeFactorsList.length+(S.filter (fun r => ordCompl[2](r+1)=1)).card := by
  have xp : 0<∏p∈S,p := prod_pos (fun p hp => (ps p hp).pos)
  have yp : 0<∏p∈S,(p+1) := prod_pos (fun p _ => by omega)
  have tp : 0<T := by
    by_contra! zero
    have pT : T=0 := by omega
    rw [pT,Nat.mul_zero] at bal
    exact (Nat.mul_pos cp xp).ne' bal.symm
  have eq := congrArg (fun z : ℕ => z.primeFactorsList.length) bal
  rw [length_mul (Nat.ordCompl_pos 2 yp.ne') tp,length_mul cp xp,prod_length ps] at eq
  have bound := successor_count S
  omega

theorem small_mersenne {p : ℕ} (pp : p.Prime) (hp : 3<p) (hn7 : p≠7) (hn31 : p≠31)
    (cap : p≤48838100) (pure : ordCompl[2](p+1)=1) : p∈({127,8191,131071,524287} : Finset ℕ) := by
  let j := (p+1).factorization 2
  have pure' : 2^j=p+1 := by
    simpa only [pure,Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have e : j<26 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) h
    omega
  have jp : j.Prime := Nat.Prime.of_mersenne (show (mersenne j).Prime by
    simpa only [mersenne,pure',Nat.add_sub_cancel] using pp)
  have cases : j=2 ∨ j=3 ∨ j=5 ∨ j=7 ∨ j=11 ∨ j=13 ∨ j=17 ∨ j=19 ∨ j=23 := by
    interval_cases j <;> first | decide | norm_num at jp
  rcases cases with a|a|a|a|a|a|a|a|a <;> rw [a] at pure' <;> norm_num at pure' <;> simp only [mem_insert,mem_singleton] <;> first | omega | skip
  · have eq : p=2047 := by omega
    have bad : ¬Nat.Prime 2047 := by norm_num
    exact (bad (eq ▸ pp)).elim
  · have eq : p=8388607 := by omega
    have witness := pp.eq_one_or_self_of_dvd 47 (by rw [eq];decide)
    omega

theorem large_support {S : Finset ℕ} {T h : ℕ} (ps : ∀p∈S,p.Prime ∧ 3<p ∧ p≠7 ∧ p≠31)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (low : 2^h<3*T) (high : 2^256*(3*T)≤(2^256+1)*2^h) : ∃p∈S, 48838100<p := by
  by_contra! small
  have rank := terminal_rank (S:=S) (C:=1476189) (T:=T) (fun p hp => (ps p hp).1) (by decide) bal
  have clen : (1476189:ℕ).primeFactorsList.length=6 := by decide +kernel
  have sub : S.filter (fun r=>ordCompl[2](r+1)=1)⊆({127,8191,131071,524287} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem,pure⟩ := mem_filter.mp hp
    obtain ⟨pp,hp,n7,n31⟩ := ps p mem
    exact small_mersenne pp hp n7 n31 (small p mem) pure
  have cc := card_le_card sub
  have count : ({127,8191,131071,524287}:Finset ℕ).card=4 := by decide
  have limited : T.primeFactorsList.length≤10 := by omega
  have bound (q : ℕ) (hq : q∈T.primeFactorsList) : q≤48838100 := by
    have qp := Nat.prime_of_mem_primeFactorsList hq
    have dv : q∣1476189*(∏p∈S,p) := bal ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactorsList hq) _
    rcases qp.dvd_mul.mp dv with some | term
    · exact (Nat.le_of_dvd (by decide : 0<1476189) some).trans (by decide)
    · obtain ⟨p,mem,qpD⟩ := (qp.prime.dvd_finsetProd_iff _).1 term
      exact (Nat.le_of_dvd (ps p mem).1.pos qpD).trans (small p mem)
  have tp : 0<T := by omega
  have prod := List.prod_le_pow_card T.primeFactorsList 48838100 bound
  rw [Nat.prod_primeFactorsList tp.ne'] at prod
  have large := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (exponent_floor low high)
  have pow := Nat.pow_le_pow_right (show 0<(48838100:ℕ) by decide) limited
  have num : 3*(48838100:ℕ)^10 < 2^257 := by decide
  omega

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem core_cancel (X Y : ℕ) :
    ((∃ a : ℕ, 355946704404480*Y ∣ 2^a*3^6*(343692063715*X)) ∧
      2188*(355946704404480*Y)<4374*(187999558852105*X) ∧
      2^256*4374*(187999558852105*X)≤(2^256+1)*2188*(355946704404480*Y)) ↔
    ((∃ a : ℕ, Y ∣ 2^a*(1476189*X)) ∧ 2^22*Y<3*(1476189*X) ∧
      2^256*(3*(1476189*X))≤(2^256+1)*(2^22*Y)) := by
  have shift (a : ℕ) : 2^a*3^6*(343692063715*X) = 169728615*(2^a*(1476189*X)) := by ring
  have fact : 355946704404480*Y=169728615*(2^21*Y) := by ring
  constructor
  · rintro ⟨⟨a,div⟩,lo,hi⟩
    rw [shift,fact] at div
    exact ⟨⟨a, (dvd_mul_left Y (2^21)).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<169728615) div)⟩,by omega,by omega⟩
  · rintro ⟨⟨a,t,div⟩,lo,hi⟩
    refine ⟨⟨a+21,t,?_⟩,by omega,by omega⟩
    rw [shift,pow_add,fact]
    calc
      169728615*(2^a*2^21*(1476189*X)) = 169728615*(2^21*(2^a*(1476189*X))) := by ring
      _ = 169728615*(2^21*Y)*t := by rw [div];ring

theorem original_iff (P : Finset ℕ) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (core : ({5,7,11,13,19,23,31,37,137,547}:Finset ℕ)⊆P) :
    let S := P\({5,7,11,13,19,23,31,37,137,547}:Finset ℕ)
    let Y := ∏p∈S,(p+1)
    let X := ∏p∈S,p
    ((∃ a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) ∧
      2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
      2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) ↔
    ∃ T : ℕ, ordCompl[2] Y*T=1476189*X ∧ 2^(22+Y.factorization 2)<3*T ∧
      2^256*(3*T)≤(2^256+1)*2^(22+Y.factorization 2) := by
  intro S Y X
  let K : Finset ℕ := {5,7,11,13,19,23,31,37,137,547}
  have ss : K⊆P := core
  have k1 : (∏p∈K,p)=187999558852105 := by decide +kernel
  have k2 : (∏p∈K,(p+1))=355946704404480 := by decide +kernel
  have p547 := core (show 547∈({5,7,11,13,19,23,31,37,137,547}:Finset ℕ) by decide)
  have px : (∏p∈P,p)=187999558852105*X := by rw [←prod_sdiff (f:=fun p:ℕ=>p) ss,k1];exact Nat.mul_comm ..
  have py : (∏p∈P,(p+1))=355946704404480*Y := by rw [←prod_sdiff (f:=fun p:ℕ=>p+1) ss,k2];exact Nat.mul_comm ..
  have er : (∏p∈P.erase 547,p)=343692063715*X := by
    have eras := mul_prod_erase P (fun p : ℕ=>p) p547
    rw [px] at eras
    omega
  have oddX : Odd X := by
    by_contra! hn
    have dv : 2∣X := (Nat.dvd_iff_mod_eq_zero).2 (by rw [Nat.odd_iff] at hn; omega)
    obtain ⟨p,hp,fac⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 dv
    have prop := pr p (sdiff_subset hp)
    rcases prop.1.eq_one_or_self_of_dvd 2 fac with he|he <;> omega
  have odd : Odd (1476189*X) := (show Odd (1476189:ℕ) by decide).mul oddX
  have yp : 0<Y := prod_pos (fun p _=>Nat.succ_pos p)
  rw [px,py,er]
  exact (core_cancel X Y).trans (terminal_form (u:=22) yp odd)

theorem largest_is_terminal {S : Finset ℕ} {T q C : ℕ} (pr : ∀p∈S,p.Prime ∧ 3<p)
    (qm : q∈S) (top : ∀p∈S,p≤q) (bal : ordCompl[2](∏p∈S,(p+1))*T=C*(∏p∈S,p)) :
    q∣T ∧ ¬q∣(∏p∈S,(p+1)) := by
  obtain ⟨qp,hq⟩ := pr q qm
  have nq : ¬q∣∏p∈S,(p+1) := by
    intro dv
    obtain ⟨p,pm,k,eq⟩ := (qp.prime.dvd_finsetProd_iff _).1 dv
    have le := top p pm
    obtain ⟨pp,pl⟩ := pr p pm
    have po := pp.odd_of_ne_two (by omega)
    have qo := qp.odd_of_ne_two (by omega)
    obtain ⟨m,hm⟩ := po
    obtain ⟨n,hn⟩ := qo
    have kp : 0<k := Nat.pos_of_ne_zero (fun hk => by simp [hk] at eq)
    have kup : k<2 := by
      by_contra! h
      have z := Nat.mul_le_mul_left q h
      omega
    have ko : k=1 := by omega
    rw [ko,Nat.mul_one] at eq
    omega
  have d0 : q∣∏p∈S,p := dvd_prod_of_mem (fun r:ℕ=>r) qm
  have db : q∣ordCompl[2](∏p∈S,(p+1))*T := bal ▸ dvd_mul_of_dvd_right d0 _
  exact ⟨(qp.dvd_mul.mp db).resolve_left (fun h => nq (h.trans (Nat.ordCompl_dvd ..))),nq⟩

theorem original_terminal (P : Finset ℕ) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (core : ({5,7,11,13,19,23,31,37,137,547}:Finset ℕ)⊆P)
    (ledger : ∃a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p)
    (lo : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (hi : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) :
    let S := P\({5,7,11,13,19,23,31,37,137,547}:Finset ℕ)
    let Y := ∏p∈S,(p+1)
    ∃T q : ℕ, ordCompl[2] Y*T=1476189*(∏p∈S,p) ∧ q∈S ∧ (∀r∈S,r≤q) ∧
      48838100<q ∧ q∣T ∧ ¬q∣Y ∧ 257≤22+Y.factorization 2 ∧
      2^(22+Y.factorization 2)<3*T ∧ 2^256*(3*T)≤(2^256+1)*2^(22+Y.factorization 2) := by
  intro S Y
  obtain ⟨T,bal,low,high⟩ := (original_iff P pr core).1 ⟨ledger,lo,hi⟩
  have ps (p : ℕ) (hp : p∈S) : p.Prime ∧ 3<p ∧ p≠7 ∧ p≠31 := by
    have pm := mem_sdiff.mp hp
    have pp := pr p pm.1
    refine ⟨pp.1,pp.2,?_,?_⟩ <;> rintro rfl <;> exact pm.2 (by decide)
  obtain ⟨p,pm,lb⟩ := large_support ps bal low high
  let q := S.max' ⟨p,pm⟩
  have qm : q∈S := max'_mem ..
  have top (r : ℕ) (rm : r∈S) : r≤q := le_max' _ _ rm
  have terminal := largest_is_terminal (S:=S) (fun r hr=> pr r (sdiff_subset hr)) qm top bal
  exact ⟨T,q,bal,qm,top,lb.trans_le (top p pm),terminal.1,terminal.2,exponent_floor low high,low,high⟩

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem interval_error {L R A : ℕ} (lr : L≤R) : A*R≤(A+1)*L ↔ A*(R-L)≤L := by
  have add := Nat.sub_add_cancel lr
  have m := congrArg (fun n : ℕ=>A*n) add
  constructor <;> intro h <;> nlinarith only [h,m]

theorem last_window {B O q A : ℕ} :
    (B*(q+1)<O*q ∧ A*(O*q)≤(A+1)*(B*(q+1))) ↔
    B<q*(O-B) ∧ A*(q*(O-B)-B)≤B*(q+1) := by
  by_cases bo : B≤O
  · have os : O*q=B*q+q*(O-B) := by
      have k := congrArg (fun z : ℕ => q*z) (Nat.sub_add_cancel bo)
      nlinarith only [k]
    have bs : B*(q+1)=B*q+B := by ring
    have dif : O*q-B*(q+1)=q*(O-B)-B := by omega
    constructor
    · rintro ⟨lo,hi⟩
      exact ⟨by omega,dif ▸ (interval_error lo.le).1 hi⟩
    · rintro ⟨lo,hi⟩
      have raw : B*(q+1)<O*q := by omega
      exact ⟨raw,(interval_error raw.le).2 (dif ▸ hi)⟩
  · have worse : O*q≤B*q := Nat.mul_le_mul_right _ (by omega)
    have right : B*q≤B*(q+1) := Nat.mul_le_mul_left _ (by omega)
    have zero : O-B=0 := by omega
    simp [zero,not_lt_of_ge (worse.trans right)]

theorem last_candidate {B q d A : ℕ} (lo : B<q*d) (hi : A*(q*d-B)≤B*(q+1))
    (small : q*(q+1)≤A) : q=B/d+1 := by
  have dp : 0<d := Nat.pos_of_ne_zero (fun hz=>by simp [hz] at lo)
  have rem : q*d-B<d := by
    by_contra! big
    have l := Nat.mul_le_mul_left A big
    have u := Nat.mul_lt_mul_of_pos_right lo (Nat.succ_pos q)
    have w := Nat.mul_le_mul_right d small
    nlinarith only [l,u,w,hi]
  have less : B/d<q := (Nat.div_lt_iff_lt_mul dp).2 lo
  have ge : q-1≤B/d := (Nat.le_div_iff_mul_le dp).2 (by
    cases q with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.succ_mul] at *; omega)
  omega

theorem cutoff_under_sqrt {q : ℕ} (small : q<2^128) : q*(q+1)≤(2:ℕ)^256 := by
  have hq : q≤(2:ℕ)^128 := small.le
  have hq1 : q+1≤(2:ℕ)^128 := by omega
  calc
    q*(q+1) ≤ 2^128*2^128 := Nat.mul_le_mul hq hq1
    _ = (2:ℕ)^256 := by decide

theorem last_upper_mul {A B d q : ℕ} (lo : B<q*d) (hi : A*(q*d-B)≤B*(q+1))
    (prev : B≤A*d) : q*(A*d-B)≤(A+1)*B := by
  have e := congrArg (fun z :ℕ=>A*z) (Nat.sub_add_cancel lo.le)
  have f := congrArg (fun z :ℕ=>q*z) (Nat.sub_add_cancel prev)
  nlinarith only [hi,e,f]

theorem last_upper {A B d q : ℕ} (lo : B<q*d) (hi : A*(q*d-B)≤B*(q+1))
    (prev : B<A*d) : q≤(A+1)*B/(A*d-B) :=
  (Nat.le_div_iff_mul_le (by omega)).2 (last_upper_mul lo hi prev.le)

theorem large_last_prefix {B d q : ℕ} (lo : B<q*d) (hi : 2^256*(q*d-B)≤B*(q+1))
    (prev : B<2^256*d) (large : 2^128≤q) :
    2^256*2^128*d ≤ (2^256+2^128+1)*B ∧ (2^128-1)*d<B := by
  have upper := last_upper_mul lo hi prev.le
  have comp := Nat.mul_le_mul_right (2^256*d-B) large
  have m := congrArg (fun z :ℕ=>2^128*z) (Nat.sub_add_cancel prev.le)
  have first : 2^256*2^128*d ≤ (2^256+2^128+1)*B := by omega
  exact ⟨first,by omega⟩

theorem terminal_step {B V α q j : ℕ} (αp : 0<α) (shift : 2^j*α=q+1) :
    (B*2^j<3*(q*V) ∧ 2^256*(3*(q*V))≤(2^256+1)*(B*2^j)) ↔
    B<q*(3*(α*V)-B) ∧ 2^256*(q*(3*(α*V)-B)-B)≤B*(q+1) := by
  rw [←last_window]
  have lowL : B*2^j*α=B*(q+1) := by rw [mul_assoc,shift]
  have lowR : 3*(q*V)*α=(3*(α*V))*q := by ring
  constructor
  · rintro ⟨l,h⟩
    have m := Nat.mul_lt_mul_of_pos_right l αp
    have n := Nat.mul_le_mul_right α h
    rw [lowL,lowR] at m
    rw [mul_assoc (2^256),lowR,mul_assoc (2^256+1),lowL] at n
    exact ⟨m,n⟩
  · rintro ⟨l,h⟩
    apply And.intro
    · apply (Nat.mul_lt_mul_right αp).1
      rwa [lowL,lowR]
    · apply (Nat.mul_le_mul_right_iff αp).1
      rwa [mul_assoc (2^256),lowR,mul_assoc (2^256+1),lowL]

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem terminal_insert {S : Finset ℕ} {q : ℕ} (qn : q∉S) (qp : 0<q) :
    let Y := ∏s∈S,(s+1)
    let X := ∏s∈S,s
    let B := 2^(22+Y.factorization 2)
    let Y' := ∏s∈insert q S,(s+1)
    let X' := ∏s∈insert q S,s
    (∃T:ℕ, ordCompl[2] Y'*T=1476189*X' ∧ q∣T ∧
      2^(22+Y'.factorization 2)<3*T ∧ 2^256*(3*T)≤(2^256+1)*2^(22+Y'.factorization 2)) ↔
    (∃D:ℕ, ordCompl[2] Y*D=1476189*X ∧ ordCompl[2](q+1)∣D ∧ 0<D ∧
      B<q*(3*D-B) ∧ 2^256*(q*(3*D-B)-B)≤B*(q+1)) := by
  intro Y X B Z W
  let α := ordCompl[2](q+1)
  let j := (q+1).factorization 2
  have αp : 0<α := Nat.ordCompl_pos 2 (by omega)
  have sh : 2^j*α=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have yp : 0<Y := prod_pos (fun s _ => Nat.succ_pos s)
  have Zval : Z=(q+1)*Y := prod_insert qn
  have Wval : W=q*X := prod_insert qn
  have strip : ordCompl[2] Z=α*ordCompl[2] Y := by rw [Zval,Nat.ordCompl_mul]
  have levels : Z.factorization 2=j+Y.factorization 2 := by
    rw [Zval,Nat.factorization_mul (Nat.succ_ne_zero _) yp.ne']; rfl
  have dya : 2^(22+Z.factorization 2)=B*2^j := by
    rw [levels, show 22+(j+Y.factorization 2)=(22+Y.factorization 2)+j by omega,pow_add]
  have balance (V : ℕ) : ordCompl[2] Z*(q*V)=1476189*W ↔ ordCompl[2] Y*(α*V)=1476189*X := by
    rw [strip,Wval]
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left qp
      calc
        q*(ordCompl[2] Y*(α*V)) = (α*ordCompl[2] Y)*(q*V) := by ring
        _ = 1476189*(q*X) := h
        _ = q*(1476189*X) := by ring
    · intro h
      calc
        (α*ordCompl[2] Y)*(q*V) = q*(ordCompl[2] Y*(α*V)) := by ring
        _ = 1476189*(q*X) := by rw [h];ring
  constructor
  · rintro ⟨T,bal,⟨V,rfl⟩,lo,hi⟩
    rw [dya] at lo hi
    obtain ⟨lo',hi'⟩ := (terminal_step (B:=B) (V:=V) αp sh).1 ⟨lo,hi⟩
    have vp : 0<V := by
      by_contra! he
      have zero : V=0 := by omega
      simp [zero] at lo
    exact ⟨α*V,(balance V).1 bal,dvd_mul_right ..,Nat.mul_pos αp vp,lo',hi'⟩
  · rintro ⟨D,bal,⟨V,rfl⟩,_,lo,hi⟩
    obtain ⟨lo',hi'⟩ := (terminal_step (B:=B) (V:=V) αp sh).2 ⟨lo,hi⟩
    rw [dya]
    exact ⟨q*V,(balance V).2 bal,dvd_mul_right ..,lo',hi'⟩

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem mersenne_to_31 {p : ℕ} (pp : p.Prime) (p3 : 3<p) (n7 : p≠7) (n31 : p≠31)
    (cap : p≤2147483647) (pure : ordCompl[2](p+1)=1) :
    p∈({127,8191,131071,524287}:Finset ℕ) ∨ p=2147483647 := by
  by_cases h : p≤48838100
  · exact Or.inl (small_mersenne pp p3 n7 n31 h pure)
  let j := (p+1).factorization 2
  have jp : 2^j=p+1 := by
    simpa only [pure,Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have lo : 26≤j := by
    by_contra! x
    have b:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j≤25 by omega)
    omega
  have hi : j≤31 := by
    by_contra! x
    have b:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤j by omega)
    omega
  have prime := Nat.Prime.of_mersenne (show (mersenne j).Prime by simpa [mersenne,jp] using pp)
  have opt : j=29 ∨ j=31 := by interval_cases j <;> first | decide | norm_num at prime
  rcases opt with a|a
  · rw [a] at jp
    have val : p=536870911 := by omega
    have bad := pp.eq_one_or_self_of_dvd 233 (by rw [val];decide)
    omega
  · right
    rw [a] at jp
    omega

theorem rank_to_31 {S : Finset ℕ} {T q : ℕ}
    (ps : ∀p∈S,p.Prime ∧ 3<p ∧ p≠7 ∧ p≠31)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (top : ∀p∈S,p≤q) (cap : q≤2147483647) :
    T.primeFactorsList.length ≤ if q<2147483647 then 10 else 11 := by
  let A:=S.filter (fun p=>ordCompl[2](p+1)=1)
  let B : Finset ℕ:={127,8191,131071,524287}
  have ar (p:ℕ) (hp:p∈A) : p∈B ∨ p=2147483647 := by
    obtain ⟨pm,h⟩:=mem_filter.mp hp
    obtain ⟨pp,p3,n7,n31⟩:=ps p pm
    exact mersenne_to_31 pp p3 n7 n31 ((top p pm).trans cap) h
  have rank:=terminal_rank (C:=1476189) (fun p hp=>(ps p hp).1) (by decide) bal
  change T.primeFactorsList.length≤(1476189:ℕ).primeFactorsList.length+A.card at rank
  have nc : (1476189:ℕ).primeFactorsList.length=6 := by decide +kernel
  split
  · rename_i h
    have sub : A⊆B := fun p hp=>(ar p hp).resolve_right (by have b:=top p (mem_filter.mp hp).1;omega)
    have bound := card_le_card sub
    have nb : B.card=4 := by decide
    omega
  · have sub : A⊆insert 2147483647 B := by
      intro p hp
      rcases ar p hp with g|g
      · exact mem_insert_of_mem g
      · exact mem_insert.mpr (Or.inl g)
    have bound:=card_le_card sub
    have nb : (insert 2147483647 B).card=5 := by decide
    omega

theorem bounded_quotient {S : Finset ℕ} {T L d v : ℕ}
    (ps : ∀p∈S,p.Prime) (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (top : ∀p∈S,p≤L) (large : 1476189≤L) (tp : 0<T) (dv : d∣T)
    (rank : T.primeFactorsList.length ≤ d.primeFactorsList.length+v) : T≤d*L^v := by
  obtain ⟨w,eq⟩:=dv
  have wp := Nat.pos_of_mul_pos_left (eq ▸ tp : 0<d*w)
  have dp := Nat.pos_of_mul_pos_right (eq ▸ tp : 0<d*w)
  have wT : w∣T := by rw [eq];exact dvd_mul_left ..
  have wc : w.primeFactorsList.length≤v := by rw [eq,length_mul dp wp] at rank;omega
  have bound (r : ℕ) (hr : r∈w.primeFactorsList) : r≤L := by
    have rp:=Nat.prime_of_mem_primeFactorsList hr
    have sup : r∣1476189*(∏p∈S,p) := by
      rw [←bal]
      exact dvd_mul_of_dvd_right ((Nat.dvd_of_mem_primeFactorsList hr).trans wT) _
    rcases rp.dvd_mul.mp sup with prime | product
    · exact (Nat.le_of_dvd (by decide : 0<1476189) prime).trans large
    · obtain ⟨p,pm,rm⟩:=(rp.prime.dvd_finsetProd_iff _).1 product
      exact (Nat.le_of_dvd (ps p pm).pos rm).trans (top p pm)
  have estimate:=List.prod_le_pow_card w.primeFactorsList L bound
  rw [Nat.prod_primeFactorsList wp.ne'] at estimate
  rw [eq]
  exact Nat.mul_le_mul_left _ (estimate.trans (Nat.pow_le_pow_right (by omega) wc))

theorem redistributed {S : Finset ℕ} {T h q : ℕ} (ps : ∀p∈S,p.Prime ∧ 3<p ∧ p≠7 ∧ p≠31)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (low : 2^h<3*T) (high : 2^256*(3*T)≤(2^256+1)*2^h) (top : ∀p∈S,p≤q) :
    (3∣T → 309066418<q) ∧ (9∣T → 2147483646<q) := by
  have highPower:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (exponent_floor low high)
  have tp : 0<T := by omega
  have ps' : ∀p∈S,p.Prime := fun p hp=>(ps p hp).1
  constructor
  · intro div
    by_contra! cap
    have rr := rank_to_31 ps bal top (show q≤2147483647 by omega)
    rw [if_pos (by omega)] at rr
    have r3 : (3:ℕ).primeFactorsList.length=1 := by decide +kernel
    have term := bounded_quotient (L:=309066418) (d:=3) (v:=9) ps' bal
      (fun p hp=>(top p hp).trans cap) (by decide) tp div (by omega)
    omega
  · intro div
    by_contra! cap
    have rr := rank_to_31 ps bal top (show q≤2147483647 by omega)
    rw [if_pos (by omega)] at rr
    have r9 : (9:ℕ).primeFactorsList.length=2 := by decide +kernel
    have term := bounded_quotient (L:=2147483646) (d:=9) (v:=8) ps' bal
      (fun p hp=>(top p hp).trans cap) (by decide) tp div (by omega)
    omega

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem m31_gap {T h : ℕ} (div : 2147483647∣T) (lo : 2^h<3*T) :
    1073741823≤3*T-2^h := by
  let e:=3*T-2^h
  have es : 2^h+e=3*T := Nat.add_sub_of_le lo.le
  have modOne : (2:ℕ)^31 ≡ 1 [MOD 2147483647] := by decide
  have expo : (2:ℕ)^h ≡ 2^(h%31) [MOD 2147483647] := calc
    (2:ℕ)^h = 2^(h%31)*(2^31)^(h/31) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(h%31)*1^(h/31) [MOD 2147483647] := (modOne.pow _).mul_left _
    _ = _ := by simp
  have zero : 3*T ≡ 0 [MOD 2147483647] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _)
  have d : 2147483647 ∣ 2^(h%31)+e := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (expo.symm.add_right e).trans (by rwa [es])
  have ge := Nat.le_of_dvd (show 0<2^(h%31)+e by positivity) d
  have hm:=Nat.mod_lt h (by decide : 0<31)
  have small := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_of_lt_succ hm)
  have bound : 2147483647≤1073741824+e := ge.trans (Nat.add_le_add_right small _)
  exact Nat.le_of_add_le_add_left (show 1073741824+1073741823≤1073741824+e from bound)

theorem redistributed_strict {S : Finset ℕ} {T h q : ℕ} (ps : ∀p∈S,p.Prime ∧ 3<p ∧ p≠7 ∧ p≠31)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (low : 2^h<3*T) (high : 2^256*(3*T)≤(2^256+1)*2^h) (top : ∀p∈S,p≤q) (qT : q∣T) :
    (3∣T → 309066418<q) ∧ (9∣T → 2147483647<q) := by
  have old := redistributed ps bal low high top
  refine ⟨old.1,?_⟩
  intro nine
  by_contra! cap
  have gt := old.2 nine
  have eq : q=2147483647 := by omega
  subst q
  have r := rank_to_31 ps bal top (by decide : 2147483647≤2147483647)
  rw [if_neg (by decide)] at r
  have n9 : (9:ℕ).primeFactorsList.length=2 := by decide +kernel
  have rank : T.primeFactorsList.length≤(9:ℕ).primeFactorsList.length+9 := by rw [n9];exact r
  have tp : 0<T := Nat.pos_of_mul_pos_left ((Nat.two_pow_pos h).trans low)
  have upper := bounded_quotient (L:=2147483647) (d:=9) (v:=9) (fun p hp=>(ps p hp).1)
    bal top (by decide) tp nine rank
  have lower := Nat.mul_le_mul_left (2^256) (m31_gap qT low)
  have inc := (lower.trans ((interval_error low.le).1 high)).trans_lt low
  have bad := inc.trans_le (Nat.mul_le_mul_left 3 upper)
  exact (by decide : ¬((2:ℕ)^256*1073741823<3*(9*2147483647^9))) bad

end TerminalFactors

namespace TerminalFactors
open Finset
open scoped Classical

theorem recover_cofactor {S : Finset ℕ} {q T D : ℕ} (qn : q ∉ S)
    (full : ordCompl[2] (∏ p ∈ insert q S, (p+1)) * T = 1476189 * (∏ p ∈ insert q S, p))
    (prior : ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p))
    (div : ordCompl[2] (q+1) ∣ D) : T = q * (D / ordCompl[2] (q+1)) := by
  let Y := ∏ p ∈ S, (p+1)
  let X := ∏ p ∈ S, p
  let α := ordCompl[2] (q+1)
  let Z := ordCompl[2] Y
  have az : 0 < α := Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
  have y : 0 < Y := prod_pos fun p _ => Nat.succ_pos p
  have zp : 0 < Z := Nat.ordCompl_pos 2 y.ne'
  rw [prod_insert qn,prod_insert qn,Nat.ordCompl_mul] at full
  change (α*Z)*T = 1476189*(q*X) at full
  change Z*D = 1476189*X at prior
  obtain ⟨V,hV⟩ := div
  change D=α*V at hV
  change T=q*(D/α)
  rw [hV,Nat.mul_div_cancel_left V az]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos az zp)
  calc
    (α*Z)*T = 1476189*(q*X) := full
    _ = q*(1476189*X) := by ring
    _ = q*(Z*D) := by rw [prior]
    _ = (α*Z)*(q*V) := by rw [hV]; ring

end TerminalFactors

namespace PrimePathBounds
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound B_step B_anti one_add_le_B exists_child two_mul_le two_pow_of_no_odd_prime)

theorem mersenne_tail {H : ℕ} (hH : 4 ≤ H) (T M : Finset ℕ) (β w : ℕ→ℚ)
    (hβ : ∀p∈T,0≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (hw : ∀p∈M,1≤w p) (known : ∀p∈T,p∈M → β p≤w p)
    (cut : ∀p∈T,p∉M → H≤p) (shape : ∀p∈T,∃k:ℕ,p+1=2^k) :
    (∏p∈T,β p) ≤ (∏p∈M,w p)*(((H:ℚ)+1)/((H:ℚ)-3)) := by
  let S:=T.filter (fun p => p∈M)
  let R:=T.filter (fun p => p∉M)
  have ss : S⊆T := filter_subset _ _
  have rr : R⊆T := filter_subset _ _
  have sm : S⊆M := fun _ h=>(mem_filter.mp h).2
  have first : (∏p∈S,β p)≤∏p∈M,w p :=
    (prod_le_prod (fun p hp=>(hβ p (ss hp)).1) (fun p hp=>known p (ss hp) (sm hp))).trans
      (prod_le_prod_of_subset_of_one_le sm (fun p hp=>(zero_le_one.trans (hw p (sm hp)))) (fun p hp _=>hw p hp))
  have tail := tail_bound R.card R H rfl hH (fun p hp=>cut p (rr hp) (mem_filter.mp hp).2)
  have steps : ∀p∈R,∀q∈R, p<q → 2*(p+1)≤q+1 := by
    intro p pm q qm lt
    obtain ⟨k,kp⟩:=shape p (rr pm)
    obtain ⟨l,lq⟩:=shape q (rr qm)
    have kl : k<l := by
      by_contra! neg
      have := Nat.pow_le_pow_right (by decide : 0<2) neg
      omega
    have le:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l from kl)
    rw [pow_succ,←kp,←lq] at le
    omega
  have last : (∏p∈R,β p) ≤ ((H:ℚ)+1)/((H:ℚ)-3) :=
    (prod_le_prod (fun p hp=>(hβ p (rr hp)).1) (fun p hp=>(hβ p (rr hp)).2)).trans
      (tail (fun p hp q hq lt=>by have := steps p hp q hq lt; omega))
  have de : (∏p∈S,β p)*(∏p∈R,β p)=∏p∈T,β p := prod_filter_mul_prod_filter_not T (fun p=>p∈M) β
  rw [←de]
  exact mul_le_mul first last (prod_nonneg (fun p hp=>(hβ p (rr hp)).1)) (prod_nonneg (fun p hp=>zero_le_one.trans (hw p hp)))

/-- The charged endpoint factor is an explicit parameter, so per-unit
bounds or an exact two-unit knapsack can both be used. -/
theorem path_ceiling {H : ℕ} (hH : 4≤H) (T F M : Finset ℕ) (β η w : ℕ→ℚ) (C : ℚ)
    (prime : ∀p∈T,p.Prime ∧ 3<p)
    (closed : ∀p∈T, ∀q:ℕ, q.Prime → 3<q → q∣p+1 → q∈T ∨ q∈F)
    (unique : ∀p∈T,∀r∈T,∀q:ℕ, q.Prime → 3<q → q∣p+1 → q∣r+1 → p=r)
    (band : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (edge : ∀p∈T,∀q∈T,q∣p+1 → (∀t:ℕ,t.Prime → 3<t → t∣p+1 → q≤t) →
      (1+1/(q:ℚ))*β p≤β q)
    (ports : ∀q∈F,1≤η q)
    (bd : ∀p∈T,∀q∈F, q.Prime → 3<q → q∣p+1 → (∀t:ℕ,t.Prime → 3<t → t∣p+1 → q≤t) → β p≤η q)
    (ch : ∀ A : Finset ℕ, A⊆T → (∀p∈A,3∣p+1 ∧ ∀q:ℕ,q.Prime → 3<q → ¬q∣p+1) → (∏p∈A,β p)≤C)
    (hw : ∀p∈M,1≤w p)
    (ms : ∀p∈T, (∃k:ℕ,p+1=2^k) → p∈M → β p≤w p)
    (mh : ∀p∈T, (∃k:ℕ,p+1=2^k) → p∉M → H≤p) :
    (∏p∈T,(1+1/(p:ℚ))) ≤
      (∏q∈F,η q)*C*((∏u∈M,w u)*(((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  obtain ⟨g,G⟩:=exists_child ({3}:Finset ℕ)
  have spec (p:ℕ) (h : g p≠1) : (g p).Prime ∧ 3<g p := by
    obtain ⟨h1,h2,h3⟩:=(G p).2.2.1 h
    simp only [mem_singleton] at h3
    exact ⟨h1,by have:=h1.two_le;omega⟩
  have eligible (p:ℕ) (q:ℕ) (qp:q.Prime) (q3:3<q) (dv:q∣p+1) : g p≤q :=
    (G p).2.2.2 q qp (by omega) (by simp only [mem_singleton];omega) dv
  have g1 (p:ℕ) (pm:p∈T) : p≠1 := by have:=(prime p pm).2;omega
  have inner (p:ℕ) (pm:p∈T) (gm:g p∈T) : g p<p := by
    have q:=prime _ gm
    have r:=prime p pm
    have le:=two_mul_le q.1 (by omega) r.1 (by omega) (G p).1
    omega
  have inj (p:ℕ) (pm:p∈T) (r:ℕ) (rm:r∈T) (ne:g p≠1) (eq:g p=g r) : p=r :=
    unique p pm r rm (g p) (spec p ne).1 (spec p ne).2 (G p).1 (eq ▸ (G r).1)
  have βpos (p:ℕ) (pm:p∈T) : 0≤β p := (by positivity : 0≤1+1/(p:ℚ)).trans (band p pm).1
  let L:=T.filter (fun p=>g p∉T)
  let U:=L.filter (fun p=>g p≠1)
  let V:=L.filter (fun p=>¬g p≠1)
  let A:=V.filter (fun p=>3∣p+1)
  let B:=V.filter (fun p=>¬3∣p+1)
  have ls : L⊆T := filter_subset _ _
  have us : U⊆T := (filter_subset _ _).trans ls
  have vs : V⊆T := (filter_subset _ _).trans ls
  have ats : A⊆T := (filter_subset _ _).trans vs
  have bts : B⊆T := (filter_subset _ _).trans vs
  have uf (p:ℕ) (pm:p∈U) : g p∈F := by
    have ns:=(mem_filter.mp pm).2
    exact (closed p (us pm) (g p) (spec p ns).1 (spec p ns).2 (G p).1).resolve_left
      (mem_filter.mp (mem_filter.mp pm).1).2
  have injU : Set.InjOn g U := fun p pm r rm eq=>inj p (us pm) r (us rm) (mem_filter.mp pm).2 eq
  have v1 (p:ℕ) (pm:p∈V) : g p=1 := not_ne_iff.mp (mem_filter.mp pm).2
  have noOrd (p:ℕ) (pm:p∈V) (q:ℕ) (qp:q.Prime) (q3:3<q) : ¬q∣p+1 := by
    intro dv
    have only:=(G p).2.1 (v1 p pm) q qp (by omega) dv
    rw [mem_singleton] at only
    omega
  have cells : (∏p∈U,β p)≤∏q∈F,η q := calc
    _ ≤ ∏p∈U,η (g p) := prod_le_prod (fun p hp=>βpos p (us hp)) (fun p hp=>
      bd p (us hp) (g p) (uf p hp) (spec p (mem_filter.mp hp).2).1 (spec p (mem_filter.mp hp).2).2 (G p).1 (eligible p))
    _ = ∏q∈U.image g,η q := (prod_image injU).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le
      (fun q h=>by obtain ⟨p,pm,rfl⟩:=mem_image.mp h;exact uf p pm)
      (fun q qm=>by obtain ⟨p,pm,rfl⟩:=mem_image.mp qm;exact zero_le_one.trans (ports _ (uf p pm))) (fun q qm _=>ports q qm)
  have charges := ch A ats (fun p hp=>⟨(mem_filter.mp hp).2,noOrd p (mem_filter.mp hp).1⟩)
  have powers (p:ℕ) (pm:p∈B) : ∃k:ℕ,p+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro q qp q2 dv
    have d3:=(G p).2.1 (v1 p (mem_filter.mp pm).1) q qp q2 dv
    rw [mem_singleton] at d3
    exact (mem_filter.mp pm).2 (d3 ▸ dv)
  have mers:=mersenne_tail hH B M β w (fun p hp=>⟨βpos p (bts hp),(band p (bts hp)).2⟩) hw
    (fun p hp=>ms p (bts hp) (powers p hp)) (fun p hp=>mh p (bts hp) (powers p hp)) powers
  have un1 : (∏p∈U,β p)*(∏p∈V,β p)=∏p∈L,β p := prod_filter_mul_prod_filter_not L (fun p=>g p≠1) β
  have un2 : (∏p∈A,β p)*(∏p∈B,β p)=∏p∈V,β p := prod_filter_mul_prod_filter_not V (fun p=>3∣p+1) β
  have path := path_bound g β T.card T rfl (fun p pm=>(prime p pm).1.pos) inner
    (fun p pm r rm gm eq=>inj p pm r rm (g1 (g p) gm) eq) (fun p pm=>(band p pm).1)
    (fun p pm gm=>edge p pm (g p) gm (G p).1 (eligible p))
  apply path.trans
  change (∏p∈L,β p)≤_
  rw [←un1,←un2,←mul_assoc]
  have b0 : (0:ℚ)≤∏p∈B,β p := prod_nonneg (fun p hp=>βpos p (bts hp))
  have a0 : (0:ℚ)≤∏p∈A,β p := prod_nonneg (fun p hp=>βpos p (ats hp))
  have p0 : (0:ℚ)≤∏q∈F,η q := prod_nonneg (fun q h=>zero_le_one.trans (ports q h))
  exact mul_le_mul (mul_le_mul cells charges a0 p0) mers b0 (mul_nonneg p0 (a0.trans charges))

theorem charge_count {T A : Finset ℕ} {β : ℕ→ℚ} {b : ℕ} {x : ℚ}
    (sub : A⊆T) (div : ∀p∈A, 3∣p+1) (mass : (T.filter (fun p=>3∣p+1)).card≤b)
    (nonneg : ∀p∈A,0≤β p) (floor : ∀p∈A,β p≤x) (unit : 1≤x) :
    (∏p∈A,β p)≤x^b := by
  have cc := card_le_card (show A⊆T.filter (fun p=>3∣p+1) from fun p pm=>mem_filter.mpr ⟨sub pm,div p pm⟩)
  calc
    _ ≤ ∏_p∈A,x := prod_le_prod nonneg floor
    _ = x^A.card := by simp
    _ ≤ x^b := pow_le_pow_right₀ unit (cc.trans mass)

end PrimePathBounds

namespace MinimumPrime
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step B_anti one_add_le_B two_mul_le)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem free_factor (S : Finset ℕ) (pp : ∀p∈S,p.Prime) (q : ℕ) :
    (∏p∈S,p).factorization q=if q∈S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hn ih =>
    have hp := pp p (mem_insert_self ..)
    have rest : ∀r∈S,r.Prime := fun r hr=>pp r (mem_insert_of_mem hr)
    rw [prod_insert hn,Nat.factorization_mul hp.ne_zero (prod_pos (fun r hr=>(rest r hr).pos)).ne',
      Finsupp.add_apply,ih rest]
    by_cases eq : p=q
    · subst q
      simp [hn,hp.factorization_self]
    · simp [hp.factorization,Ne.symm eq]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem bounded_ports {p q : ℕ} (pr : p.Prime) (hp : 128≤p)
    (mem : q∈({11,13,31,37}:Finset ℕ)) (dv : q∣p+1)
    (least : ∀t:ℕ,t.Prime → 3<t → t∣p+1 → q≤t) :
    (if q=11 then 131 else if q=13 then 233 else if q=31 then 557 else 443)≤p := by
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · change 131≤p
    by_contra! small
    have checked : ∀ (i : Fin 131), 11∣i.val+1 → (128:ℕ) ≤ (i:ℕ) → ¬ i.val.Prime := by decide
    exact checked ⟨p,small⟩ dv hp pr
  · change 233≤p
    by_contra! small
    have checked : ∀ (i : Fin 233), 13∣i.val+1 → (128:ℕ) ≤ (i:ℕ) → i.val.Prime → 7∣i.val+1 := by decide
    have := least 7 (by decide) (by decide) (checked ⟨p,small⟩ dv hp pr)
    omega
  · change 557≤p
    by_contra! small
    have checked : ∀ (i : Fin 557), 31∣i.val+1 → (128:ℕ) ≤ (i:ℕ) → i.val.Prime → 7∣i.val+1 := by decide
    have := least 7 (by decide) (by decide) (checked ⟨p,small⟩ dv hp pr)
    omega
  · change 443≤p
    by_contra! small
    have checked : ∀ (i : Fin 443), 37∣i.val+1 → (128:ℕ) ≤ (i:ℕ) → ¬ i.val.Prime := by decide
    exact checked ⟨p,small⟩ dv hp pr

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem charged_floor {p : ℕ} (pp : p.Prime) (hp : 128≤p) (dv : 3∣p+1)
    (no : ∀q:ℕ,q.Prime → 3<q → ¬q∣p+1) : 191≤p := by
  by_contra! small
  have table : ∀ (i : Fin 191), (128:ℕ) ≤ (i:ℕ) → i.val.Prime → 3∣i.val+1 →
      5∣i.val+1 ∨ 7∣i.val+1 ∨ 11∣i.val+1 ∨ 23∣i.val+1 ∨ 29∣i.val+1 := by decide
  rcases table ⟨p,small⟩ hp pp dv with h|h|h|h|h
  all_goals first | exact no 5 (by decide) (by decide) h | exact no 7 (by decide) (by decide) h |
    exact no 11 (by decide) (by decide) h | exact no 23 (by decide) (by decide) h |
    exact no 29 (by decide) (by decide) h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem pure_floor {p : ℕ} (pp : p.Prime) (hp : 128≤p)
    (pure : ∃k:ℕ,p+1=2^k) : 8191≤p := by
  by_contra! small
  obtain ⟨k,hk⟩ := pure
  have kl : k<13 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num only [Nat.reducePow] at this
    omega
  have eq : p=2^k-1 := by omega
  have kp : k.Prime := (Nat.prime_of_pow_sub_one_prime (a:=2)
    (fun h=>by rw [h,pow_one] at hk;omega) (eq ▸ pp)).2
  have table : ∀ i : Fin 13, i.val.Prime → i.val∈({2,3,5,7,11}:Finset ℕ) := by decide
  have poss : k∈({2,3,5,7,11}:Finset ℕ) := table ⟨k,kl⟩ kp
  simp only [mem_insert,mem_singleton] at poss
  rcases poss with rfl|rfl|rfl|rfl|rfl
  all_goals norm_num at eq
  all_goals try omega
  subst p
  have dv : 23∣(2047:ℕ) := by decide
  have choices := (Nat.dvd_prime pp).mp dv
  omega


set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem bound_forest {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ 3<p)
    (cl : ∀p∈S,∀q:ℕ,q.Prime → 3<q → q∣p+1 → q∈S ∨ q∈({11,13,31,37}:Finset ℕ))
    (single : ∀p∈S,∀r∈S,∀q:ℕ,q.Prime → 3<q → q∣p+1 → q∣r+1 → p=r)
    (n3 : (S.filter (fun p=>3∣p+1)).card≤2) (large : ∀p∈S,128≤p) :
    (∏p∈S,(1+1/(p:ℚ))) < 1055/1000 := by
  let w (t : ℕ) : ℚ := ((t:ℚ)+1)/((t:ℚ)-1)
  let f (q : ℕ) := if q=11 then 131 else if q=13 then 233 else if q=31 then 557 else 443
  let F : Finset ℕ := {11,13,31,37}
  have number : (∏q∈F,w (f q))*(w 191)^2*(1*((8191:ℚ)+1)/((8191:ℚ)-3)) <1055/1000 := by
    norm_num [F,f,w,Finset.prod_insert,Finset.prod_singleton]
  have wb := PrimePathBounds.path_ceiling (H:=8191) (by decide) S F ∅ w (fun q=>w (f q)) (fun _=>1) ((w 191)^2) pr cl single
  have last := wb (fun p hp=>⟨one_add_le_B (by have := pr p hp;omega),le_rfl⟩)
    (fun p hp q hq dv _=>B_step (by have := pr q hq;omega)
      (two_mul_le (pr q hq).1 (by have := pr q hq;omega) (pr p hp).1 (by have := pr p hp;omega) dv))
    (fun q hq=> by
      change q∈({11,13,31,37}:Finset ℕ) at hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> norm_num [f,w])
    (fun p hp q hq _ _ dv le=> B_anti (by simp only [f]; split <;> (first | decide | split <;> (first|decide|split <;> decide)))
       (bounded_ports (pr p hp).1 (large p hp) hq dv le))
    (fun A sub hs=>PrimePathBounds.charge_count sub (fun p hp=>(hs p hp).1) n3
      (fun p hp=> (show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (one_add_le_B (by have := pr p (sub hp);omega)))
      (fun p hp=>B_anti (by decide) (charged_floor (pr p (sub hp)).1 (large p (sub hp)) (hs p hp).1 (hs p hp).2))
      (by norm_num [w]))
    (by simp) (by simp) (fun p hp pure _=>pure_floor (pr p hp).1 (large p hp) pure)
  apply last.trans_lt
  norm_num [F,f,w,Finset.prod_insert,Finset.prod_singleton]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem ledger_facts {S : Finset ℕ} {T : ℕ}
    (pp : ∀p∈S,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,19,23,31,37,137,547}:Finset ℕ) ∧ p≠17)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p)) :
    (∀p∈S,∀q:ℕ,q.Prime → 3<q → q∣p+1 → q∈S ∨ q∈({11,13,31,37}:Finset ℕ)) ∧
    (∀p∈S,∀r∈S,∀q:ℕ,q.Prime → 3<q → q∣p+1 → q∣r+1 → p=r) ∧
    (S.filter (fun p=>3∣p+1)).card≤2 := by
  let X:=∏p∈S,p
  let Y:=∏p∈S,(p+1)
  let F : Finset ℕ := {11,13,31,37}
  have x : 0<X := prod_pos fun p hp=>(pp p hp).1.pos
  have y : 0<Y := prod_pos fun p _=>Nat.succ_pos p
  have original : Y∣2^(Y.factorization 2)*(1476189*X) := by
    refine ⟨T,?_⟩
    rw [←bal,←Nat.mul_assoc,Nat.ordProj_mul_ordCompl_eq_self]
  have count {q : ℕ} (odd : q≠2) : ∑p∈S,(p+1).factorization q ≤
      (1476189:ℕ).factorization q+(if q∈S then 1 else 0) := by
    have w := (Nat.factorization_le_iff_dvd y.ne' (by positivity : 2^(Y.factorization 2)*(1476189*X)≠0)).mpr original q
    change _≤_ at w
    dsimp only [Y,X] at w
    rw [Nat.factorization_prod (fun p (_:p∈S)=>Nat.succ_ne_zero p),Finsupp.finsetSum_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by decide) x.ne',Finsupp.add_apply,Nat.prime_two.factorization_pow,
      free_factor S (fun p hp=>(pp p hp).1)] at w
    simpa [Finsupp.single_apply,eq_comm,odd] using w
  have disj {q:ℕ} (qf:q∈F) : q∉S := by
    intro qs
    apply (pp q qs).2.2.1
    change q∈({11,13,31,37}:Finset ℕ) at qf
    simp only [mem_insert,mem_singleton] at qf
    rcases qf with rfl|rfl|rfl|rfl <;> decide
  have num : (1476189:ℕ)=3^2*(∏p∈F,p) := by decide
  have fp : ∀p∈F,p.Prime := by decide
  have cv (q:ℕ) : (1476189:ℕ).factorization q=(if q=3 then 2 else 0)+(if q∈F then 1 else 0) := by
    rw [num,Nat.factorization_mul (by decide) ((prod_pos (fun r hr=>(fp r hr).pos)).ne'),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,free_factor F fp]
    simp [Finsupp.single_apply,eq_comm]
  have entry {q:ℕ} (h3:3<q) (hf:q∉F) : (1476189:ℕ).factorization q=0 := by
    rw [cv,if_neg (by omega : q≠3),if_neg hf]
  have one {q:ℕ} (h3:3<q) : ∑p∈S,(p+1).factorization q≤1 := by
    have v:=count (q:=q) (by omega)
    rw [cv,if_neg (by omega : q≠3)] at v
    by_cases hf:q∈F
    · simpa [hf,disj hf] using v
    · simp only [if_neg hf,Nat.zero_add] at v
      split at v <;> omega
  refine ⟨?_,?_,?_⟩
  · intro p hp q qp h3 dv
    by_cases hf:q∈F
    · exact Or.inr hf
    left
    by_contra no
    have v:=count (q:=q) (by omega)
    rw [entry h3 hf,if_neg no] at v
    have px : 0<(p+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    have le := single_le_sum (f:=fun p:ℕ=>(p+1).factorization q) (fun p _=>Nat.zero_le _) hp
    omega
  · intro p hp r hr q qp h3 dv du
    by_contra hn
    have v:=one h3
    have a : 0<(p+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    have b : 0<(r+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) du
    rw [←sum_erase_add _ _ hr] at v
    have le:=single_le_sum (f:=fun p:ℕ=>(p+1).factorization q) (fun p _=>Nat.zero_le _)
      (mem_erase.mpr ⟨hn,hp⟩ : p∈S.erase r)
    omega
  · have z : 3∉S := fun h=>(Nat.lt_irrefl _ (pp 3 h).2.1)
    have v:=count (q:=3) (by decide)
    have val : (1476189:ℕ).factorization 3=2 := by rw [cv];decide
    rw [val,if_neg z] at v
    let A := S.filter (fun p=>3∣p+1)
    have w : A.card≤∑p∈A,(p+1).factorization 3 := by
      simpa using sum_le_sum (s:=A) (f:=fun _=>1) (g:=fun p:ℕ=>(p+1).factorization 3)
        (fun p hp=>Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp hp).2)
    exact w.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)).trans v)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem least_charge {S : Finset ℕ} {T p : ℕ} (hp : p∈S) (low : ∀r∈S,p≤r)
    (pr : ∀r∈S,r.Prime ∧ 3<r) (bal : ordCompl[2](∏r∈S,(r+1))*T=1476189*(∏r∈S,r)) :
    ordCompl[2](p+1)∣1476189 := by
  let d:=ordCompl[2](p+1)
  have dp : 0<d := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have ev : 2∣p+1 := by
    have hh := (pr p hp).1.odd_of_ne_two (by have := (pr p hp).2;omega)
    obtain ⟨k,hk⟩:=hh
    omega
  have positive := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) ev
  have tw := Nat.pow_le_pow_right (by decide : 0<2) positive
  have dec := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have dl : d<p := by
    change 2^((p+1).factorization 2)*d=p+1 at dec
    have := (pr p hp).2
    change 2^1≤_ at tw
    nlinarith
  have cop : d.Coprime (∏r∈S,r) := Nat.Coprime.prod_right (fun r hr=>((pr r hr).1.coprime_iff_not_dvd.mpr
    (fun dv=>(dl.trans_le (low r hr)).not_ge (Nat.le_of_dvd dp dv))).symm)
  have di := Nat.ordCompl_dvd_ordCompl_of_dvd (dvd_prod_of_mem (fun r:ℕ=>r+1) hp) 2
  exact cop.dvd_of_dvd_mul_right (bal ▸ dvd_mul_of_dvd_left di T)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem seven_starts {S : Finset ℕ} {T : ℕ}
    (pp : ∀p∈S,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,19,23,31,37,137,547}:Finset ℕ) ∧ p≠17)
    (bal : ordCompl[2](∏p∈S,(p+1))*T=1476189*(∏p∈S,p))
    (hi : 2^256*(3*T)≤(2^256+1)*2^(22+(∏p∈S,(p+1)).factorization 2)) :
    ∃ p∈S,(∀r∈S,p≤r) ∧ p∈({43,47,61,71,73,103,127}:Finset ℕ) := by
  let X:=∏p∈S,p
  let Y:=∏p∈S,(p+1)
  have x : 0<X := prod_pos fun p hp=>(pp p hp).1.pos
  have dy : 2^(22+Y.factorization 2)*ordCompl[2]Y=2^22*Y := by
    rw [pow_add,mul_assoc,Nat.ordProj_mul_ordCompl_eq_self]
  have high := Nat.mul_le_mul_right (ordCompl[2]Y) hi
  change 2^256*(3*T)*ordCompl[2]Y ≤ (2^256+1)*2^(22+Y.factorization 2)*ordCompl[2]Y at high
  have l : 2^256*(3*T)*ordCompl[2]Y=2^256*(4428567*X) := by
    calc
      _ = 2^256*(3*(ordCompl[2]Y*T)) := by ring
      _ = _ := by change 2^256*(3*(ordCompl[2](∏p∈S,(p+1))*T)) = _; rw [bal];dsimp [X];ring
  rw [l,mul_assoc (2^256+1) _ _,dy] at high
  have rat : (1055:ℚ)/1000 < (Y:ℚ)/X := by
    apply (lt_div_iff₀ (by exact_mod_cast x : (0:ℚ)<X)).2
    have hh : (2:ℚ)^256*(4428567*(X:ℚ))≤(2^256+1)*(2^22*(Y:ℚ)) := by exact_mod_cast high
    have xp : (0:ℚ)<X := by exact_mod_cast x
    norm_num at hh
    linarith
  have eq : (∏p∈S,(1+1/(p:ℚ)))= (Y:ℚ)/X := by
    have one (p : ℕ) (hp : p∈S) : (1+1/(p:ℚ))=((p:ℚ)+1)/p := by
      have pp0 : 0<(p:ℚ) := by exact_mod_cast (pp p hp).1.pos
      field_simp
    rw [prod_congr rfl one,prod_div_distrib]
    simp [X,Y]
  obtain ⟨cl,single,n3⟩:=ledger_facts pp bal
  have pr (r:ℕ) (hr:r∈S) : r.Prime ∧ 3<r := ⟨(pp r hr).1,(pp r hr).2.1⟩
  obtain ⟨r,hr,lk⟩ : ∃r∈S,r<128 := by
    by_contra! small
    have := bound_forest pr cl single n3 small
    rw [eq] at this
    linarith
  let p:=S.min' ⟨r,hr⟩
  have pm : p∈S := min'_mem _ _
  have least (t:ℕ)(ht:t∈S) : p≤t := min'_le _ _ ht
  have bound := lt_of_le_of_lt (least _ hr) lk
  have divis:=least_charge pm least pr bal
  have dec := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have dvPow : 2^((p+1).factorization 2)∣p+1 := Nat.ordProj_dvd _ _
  have pl := Nat.le_of_dvd (Nat.succ_pos _) dvPow
  have vl : (p+1).factorization 2≤7 := by
    by_contra! sup
    have higher := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤(p+1).factorization 2 by omega)
    norm_num only [Nat.reducePow] at higher
    omega
  have dd : p+1∣128*1476189 := by
    rw [←dec]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 vl) divis
  have finalTest : ∀ (i : Fin 128), i.val+1∣128*1476189 → (i:ℕ).Prime → (3:ℕ) < (i:ℕ) →
      i.val∉({5,7,11,13,19,23,31,37,137,547}:Finset ℕ) → i.val≠17 →
      i.val∈({43,47,61,71,73,103,127}:Finset ℕ) := by decide
  exact ⟨p,pm,least,finalTest ⟨p,bound⟩ dd (pp p pm).1 (pp p pm).2.1 (pp p pm).2.2.1 (pp p pm).2.2.2⟩

end MinimumPrime

open Finset
open scoped Classical BigOperators

/-- Below 2^128 only one prime can finish the set. The remainder measures its error. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({43,47,61,71,73,103,127} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let q := B/d + 1
    B < 2^256*d → 48838100 < q → q < 2^128 → (∀ r ∈ S, r < q) →
    q.Prime → ordCompl[2] (q+1) ∣ D →
    (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) →
    (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) →
    B*(q+1) < 2^256*(d - B%d)

/-- At or above 2^128 each odd divisor gives finitely many exponents to test for primality. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ),
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) →
    (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({43,47,61,71,73,103,127} : Finset ℕ)) →
    ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p) →
    let B := 2 ^ (22 + (∏ p ∈ S, (p+1)).factorization 2)
    let d := 3*D - B
    let U := ((2^256+1)*B) / (2^256*d - B)
    B < 2^256*d → 2^256*2^128*d ≤ (2^256+2^128+1)*B → (2^128-1)*d < B →
    ∀ t ∈ D.divisors, Odd t → ∀ j ∈ Finset.Icc 1 (Nat.log2 (U+1)),
      let q := 2^j*t - 1
      2^128 ≤ q → B/d < q → q ≤ U → (∀ r ∈ S, r < q) →
      (2^256*d < 2*B ∨ ((q+1)/2-1)*d ≤ B) → ¬ q.Prime

open Finset
open scoped Classical BigOperators

set_option maxRecDepth 6000 in
theorem balance_pos {S : Finset ℕ} {D : ℕ} (good : (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17)) (b : (ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p))) : 0<D := by
  have pos := prod_pos (fun p (hp : p∈S) => (good p hp).1.pos)
  by_contra! h
  have : D=0 := by omega
  rw [this,mul_zero] at b
  omega

set_option maxRecDepth 6000 in
private theorem forbidden_insert (solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H3)
    {S : Finset ℕ} {D q : ℕ} (good : (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17)) (b : (ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p)))
    (qp : q.Prime) (big : 547<q) (top : ∀r∈S,r<q)
    (avail : ordCompl[2](q+1)∣D) (lo : (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ) < q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)))
    (hi : 2^256*(q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)) - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)) ≤ (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)*(q+1)) : False := by
  have qn : q∉S := fun h => (Nat.lt_irrefl q) (top q h)
  obtain ⟨T,v,_,low,high⟩ := (TerminalFactors.terminal_insert qn qp.pos).2
    ⟨D,b,avail,balance_pos good b,lo,hi⟩
  let R := insert q S
  let P := ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∪ R
  have core_prop : ∀ x∈({5,7,11,13,19,23,31,37,137,547} : Finset ℕ),x.Prime ∧ 3<x ∧ x≤547 ∧ x≠17 := by decide +kernel
  have rg : (∀ p ∈ R, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) := by
    intro x hx
    rcases mem_insert.mp hx with eq|hin
    · subst x
      exact ⟨qp,by omega,fun hc => (not_le_of_gt big) (core_prop q hc).2.2.1,by omega⟩
    · exact good x hin
  have core_sub : ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)⊆P := subset_union_left
  have pr (x : ℕ) (hx : x∈P) : x.Prime ∧ 3<x := by
    rcases mem_union.mp hx with hc|hr
    · exact ⟨(core_prop x hc).1,(core_prop x hc).2.1⟩
    · exact ⟨(rg x hr).1,(rg x hr).2.1⟩
  have without : P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)=R := by
    ext x
    constructor
    · intro hx
      obtain ⟨xm,out⟩ := mem_sdiff.mp hx
      exact (mem_union.mp xm).resolve_left out
    · intro hx
      exact mem_sdiff.mpr ⟨mem_union_right _ hx,(rg x hx).2.2.1⟩
  have iff := TerminalFactors.original_iff P pr core_sub
  change _ ↔ ∃ T : ℕ, ordCompl[2]((∏ p ∈ (P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1)))*T=1476189*(∏p∈P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ),p) ∧
    (2^(22+((∏ p ∈ (P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1))).factorization 2) : ℕ)<3*T ∧ 2^256*(3*T)≤(2^256+1)*(2^(22+((∏ p ∈ (P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1))).factorization 2) : ℕ) at iff
  rw [without] at iff
  obtain ⟨ledger,strict,close⟩ := iff.2 ⟨T,v,low,high⟩
  apply solution P pr core_sub ledger strict close
  intro h
  rcases mem_union.mp h with hc|hr
  · exact (core_prop 17 hc).2.2.2 rfl
  · exact (rg 17 hr).2.2.2 rfl

set_option maxRecDepth 6000 in
theorem remainder_error {B d : ℕ} (dpos : 0<d) :
    (B/d+1)*d-B=d-B%d := by
  have ident := Nat.mod_add_div B d
  have small := Nat.mod_lt B dpos
  rw [Nat.add_mul,one_mul,Nat.mul_comm (B/d) d]
  omega

set_option maxRecDepth 6000 in
theorem window_of_upper {K B d q : ℕ} (prev : B<K*d) (lower : B<q*d)
    (upper : q≤(K+1)*B/(K*d-B)) : K*(q*d-B)≤B*(q+1) := by
  have bound := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt prev)).1 upper
  have d1 := congrArg (fun n : ℕ => q*n) (Nat.sub_add_cancel prev.le)
  have d2 := congrArg (fun n : ℕ => K*n) (Nat.sub_add_cancel lower.le)
  nlinarith only [bound,d1,d2]

/- A failed arithmetic test reconstructs a prime set contradicting the original step. -/
set_option maxRecDepth 6000 in
theorem necessary (solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro S D good _ b
    let B := (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)
    let d := 3*D-B
    let q := B/d+1
    change B<2^256*d → 48838100<q → q<2^128 → (∀r∈S,r<q) →
      q.Prime → ordCompl[2](q+1)∣D → (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q) → (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q) → B*(q+1)<2^256*(d-B%d)
    intro prev big _ top prime avail _ _
    have dp : 0<d := by
      by_contra! h
      have : d=0 := by omega
      simp [this] at prev
    have lower : B<q*d := (Nat.div_lt_iff_lt_mul dp).1 (Nat.lt_succ_self (B/d))
    by_contra! small
    have rwerr : q*d-B=d-B%d := remainder_error dp
    exact forbidden_insert solution good b prime (by omega) top avail lower (rwerr ▸ small)
  · intro S D good _ b
    let B := (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)
    let d := 3*D-B
    let U := ((2^256+1)*B)/(2^256*d-B)
    change B<2^256*d → _ → _ → ∀ t∈D.divisors, Odd t → ∀ j∈Icc 1 (Nat.log2 (U+1)), _
    intro prev _ _ t ht odd j _j
    let q := 2^j*t-1
    change 2^128≤q → B/d<q → q≤U → (∀r∈S,r<q) → _ → ¬q.Prime
    intro big lower upper top _ qp
    have td := (Nat.mem_divisors.mp ht).1
    have tp : 0<t := Odd.pos odd
    have power : 0<2^j*t := Nat.mul_pos (Nat.two_pow_pos _) tp
    have eq : q+1=2^j*t := Nat.sub_add_cancel power
    have avail : ordCompl[2](q+1)∣D := by
      rw [eq,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,TerminalFactors.odd_strip odd]
      exact td
    have dp : 0<d := by
      by_contra! h
      have : d=0 := by omega
      simp [this] at prev
    have lo := (Nat.div_lt_iff_lt_mul dp).1 lower
    exact forbidden_insert solution good b qp (by omega) top avail lo (window_of_upper prev lo upper)


open Finset
open scoped Classical BigOperators

private theorem next_dyadic {A B d q : ℕ} (bp : 0<B) (lo : B<q*d)
    (hi : A*(q*d-B)≤B*(q+1)) (far : 2*B≤A*d) : ((q+1)/2-1)*d≤B := by
  let s := (q+1)/2-1
  have qpos : 0<q := Nat.pos_of_ne_zero (fun h=>by simp [h] at lo)
  have two : 2*s+1≤q := by dsimp [s];omega
  have pos : B<A*d := by omega
  have up := TerminalFactors.last_upper_mul lo hi pos.le
  by_contra! twice
  change B<s*d at twice
  have low : 2*B+d<q*d := by
    have k := Nat.mul_le_mul_right d two
    nlinarith only [k,twice]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le far
  have dif : A*d-B=B+k := by omega
  rw [dif] at up
  have bkd : (A+1)*B*d≤(2*B+d)*(B+k) := by
    have hz := congrArg (fun z :ℕ=>B*z) hk
    have hd := congrArg (fun z :ℕ=>d*z) hk
    nlinarith only [hz,hd,Nat.zero_le (k*(B+d))]
  have lmul := Nat.mul_lt_mul_of_pos_right low (show 0<B+k by omega)
  have umul := Nat.mul_le_mul_right d up
  nlinarith only [lmul,umul,bkd]

private theorem last_split (h1 : H1) (h2 : H2) {S : Finset ℕ} {D q : ℕ}
    (ns : (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17))
    (st : (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({43,47,61,71,73,103,127} : Finset ℕ))) (bal : (ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p))) (dp : 0<D)
    (big : 48838100<q) (after : ∀r∈S, r<q) (qp : q.Prime) (div : ordCompl[2](q+1)∣D)
    (large3 : (3 ∣ D / ordCompl[2] (q+1) → 309066418 < q)) (large9 : (9 ∣ D / ordCompl[2] (q+1) → 2147483647 < q))
    (prev : (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)<2^256*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)))
    (lo : (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)<q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ))) (hi : 2^256*(q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)) - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ))≤ (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)*(q+1)) : False := by
  let B := (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)
  let d := 3*D-B
  change B<2^256*d at prev
  change B<q*d at lo
  change 2^256*(q*d-B)≤B*(q+1) at hi
  have bp : 0<B := Nat.two_pow_pos _
  have pd : 0<d := Nat.pos_of_ne_zero (fun hz=>by simp [hz] at lo)
  by_cases small : q<2^128
  · have qe := TerminalFactors.last_candidate lo hi (TerminalFactors.cutoff_under_sqrt small)
    have ht := h1 S D ns st bal
    change B<2^256*d → 48838100<B/d+1 → B/d+1<2^128 → (∀r∈S,r<B/d+1) →
      (B/d+1).Prime → ordCompl[2](B/d+1+1)∣D → (3 ∣ D / ordCompl[2] ((B/d+1)+1) → 309066418 < (B/d+1)) → (9 ∣ D / ordCompl[2] ((B/d+1)+1) → 2147483647 < (B/d+1)) → B*(B/d+1+1)<2^256*(d-B%d) at ht
    rw [←qe] at ht
    have chop := Nat.mod_add_div B d
    rw [Nat.mul_comm d (B/d)] at chop
    have draw : q*d-B=d-B%d := by rw [qe,Nat.add_mul,one_mul];omega
    rw [draw] at hi
    exact (not_lt_of_ge hi) (ht prev big small after qp div large3 large9)
  · have large : 2^128≤q := by omega
    obtain ⟨g1,g2⟩ := TerminalFactors.large_last_prefix lo hi prev large
    let U := ((2^256+1)*B)/(2^256*d-B)
    have ub : q≤U := TerminalFactors.last_upper lo hi prev
    let j := (q+1).factorization 2
    let t := ordCompl[2](q+1)
    have dec : 2^j*t=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have jpos : 1≤j := by
      apply Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _)
      obtain ⟨k,e⟩ := qp.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    have tOdd : Odd t := Nat.odd_iff.mpr (by
      have ht : ¬2∣t := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
      omega)
    have jl : j≤Nat.log2 (U+1) := by
      apply (Nat.le_log2 (by omega : U+1≠0)).2
      have jq : 2^j≤q+1 := Nat.ordProj_le 2 (Nat.succ_ne_zero q)
      omega
    have quoted := h2 S D ns st bal prev g1 g2 t (Nat.mem_divisors.mpr ⟨div,dp.ne'⟩) tOdd j
      (mem_Icc.mpr ⟨jpos,jl⟩)
    have ret : 2^j*t-1=q := by omega
    change 2^128≤2^j*t-1 → B/d<2^j*t-1 → 2^j*t-1≤U → (∀r∈S,r<2^j*t-1) →
      (2^256*d<2*B ∨ (((2^j*t-1)+1)/2-1)*d≤B) → ¬(2^j*t-1).Prime at quoted
    rw [ret] at quoted
    have either : 2^256*d<2*B ∨ ((q+1)/2-1)*d≤B := by
      by_cases h : 2^256*d<2*B
      · exact Or.inl h
      · exact Or.inr (next_dyadic bp lo hi (by omega))
    exact quoted large ((Nat.div_lt_iff_lt_mul pd).2 lo) ub after either qp

set_option maxHeartbeats 500000 in
theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H3 := by
  intro h1 h2 P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro pr core ledger low high no17
    let F := P\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)
    obtain ⟨T,q,bb,qm,top,big,qT,_,_,lo,hi⟩ := TerminalFactors.original_terminal P pr core ledger low high
    change q∈F at qm
    let S := F.erase q
    have mem : q∈P := sdiff_subset qm
    have qp := (pr q mem).1
    have ne : q∉S := notMem_erase q F
    have full : insert q S=F := insert_erase qm
    have after (r : ℕ) (rm : r∈S) : r<q := lt_of_le_of_ne (top r (mem_of_mem_erase rm)) (ne_of_mem_erase rm)
    have transition :=  TerminalFactors.terminal_insert (S:=S) ne qp.pos
    dsimp only at transition
    rw [full] at transition
    obtain ⟨D,bal,div,dp,miss,window⟩ := transition.1 ⟨T,bb,qT,lo,hi⟩
    change (ordCompl[2] (∏ p ∈ S, (p+1)) * D = 1476189 * (∏ p ∈ S, p)) at bal
    change (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)<q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)) at miss
    change 2^256*(q*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)) - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ))≤ (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)*(q+1) at window
    have ns : (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) := by
      intro p hp
      obtain ⟨pm,ex⟩ := mem_sdiff.mp (mem_of_mem_erase hp)
      have spec := pr p pm
      exact ⟨spec.1,spec.2,ex,fun e=>no17 (e ▸ pm)⟩
    have nf : (∀ p ∈ F, p.Prime ∧ 3 < p ∧ p ∉ ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ) ∧ p ≠ 17) := by
      intro p hp
      obtain ⟨mem, outside⟩ := mem_sdiff.mp hp
      exact ⟨(pr p mem).1, (pr p mem).2, outside, fun eq => no17 (eq ▸ mem)⟩
    obtain ⟨p,pm,least,choices⟩ := MinimumPrime.seven_starts nf bb hi
    have smallp : p ≤ 127 := by
      simp only [mem_insert, mem_singleton] at choices
      omega
    have starts : (∃ p ∈ S, (∀ r ∈ S, p ≤ r) ∧ p ∈ ({43,47,61,71,73,103,127} : Finset ℕ)) :=
      ⟨p, mem_erase.mpr ⟨by omega, pm⟩, fun r hr => least r (mem_of_mem_erase hr), choices⟩
    have factors (p : ℕ) (hp : p ∈ F) : p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ p ≠ 31 := by
      obtain ⟨pp, above, ex, _⟩ := nf p hp
      exact ⟨pp, above, fun eq => ex (by rw [eq]; decide), fun eq => ex (by rw [eq]; decide)⟩
    have remaining := TerminalFactors.redistributed_strict factors bb lo hi top qT
    have joined : ordCompl[2] (∏ p ∈ insert q S, (p+1)) * T =
        1476189 * (∏ p ∈ insert q S, p) := by rw [full]; exact bb
    have tt := TerminalFactors.recover_cofactor ne joined bal div
    have extra3 (h : 3 ∣ D / ordCompl[2] (q+1)) : 309066418 < q :=
      remaining.1 (by rw [tt]; exact dvd_mul_of_dvd_right h q)
    have extra9 (h : 9 ∣ D / ordCompl[2] (q+1)) : 2147483647 < q :=
      remaining.2 (by rw [tt]; exact dvd_mul_of_dvd_right h q)
    by_cases prev : (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)<2^256*(3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ))
    · exact last_split h1 h2 ns starts bal dp big after qp div extra3 extra9 prev miss window
    · have smaller : P.erase q ⊂ P := erase_ssubset mem
      have rpr (p : ℕ) (pm : p∈P.erase q) := pr p (mem_of_mem_erase pm)
      have fixed : ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)⊆P.erase q := by
        intro p pm
        have lim : p≤547 := by
          simp only [mem_insert,mem_singleton] at pm
          omega
        exact mem_erase.mpr ⟨by omega,core pm⟩
      have same : P.erase q\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)=S := by
        ext p
        simp only [S,F,mem_sdiff,mem_erase]
        exact ⟨fun ⟨⟨hne,hm⟩,hbase⟩ => ⟨hne,hm,hbase⟩,
          fun ⟨hne,hm,hbase⟩ => ⟨⟨hne,hm⟩,hbase⟩⟩
      have inv := TerminalFactors.original_iff (P.erase q) rpr fixed
      change ((_ ∧ _ ∧ _) ↔ ∃ T : ℕ, (ordCompl[2] (∏ p ∈ (P.erase q\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1)) * T = 1476189 * (∏ p ∈ (P.erase q\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), p)) ∧
        (2^(22+((∏ p ∈ (P.erase q\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1))).factorization 2) : ℕ)<3*T ∧
        2^256*(3*T)≤(2^256+1)*(2^(22+((∏ p ∈ (P.erase q\({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)), (p+1))).factorization 2) : ℕ)) at inv
      rw [same] at inv
      have bp : 0< (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ) := Nat.two_pow_pos _
      have good : (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)<3*D := by
        by_contra! h
        have zero : 3*D - (2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ)=0 := by omega
        rw [zero,Nat.mul_zero] at miss
        omega
      have close : 2^256*(3*D)≤(2^256+1)*(2^(22+((∏ p ∈ S, (p+1))).factorization 2) : ℕ) := (TerminalFactors.interval_error good.le).2 (by omega)
      obtain ⟨le',lo',hi'⟩ := inv.2 ⟨D,bal,good,close⟩
      exact ih _ smaller rpr fixed le' lo' hi' (fun h=>no17 (mem_of_mem_erase h))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R1
