import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-!
For a feasible level s, let R be the odd prime divisors of 1 + 3^(2^s),
and let T consist of the primes greater than 3 dividing q+1 for q in R.
The integer gap between twice the shifted root product and the power of 3
bounds 2^(s+1) by (2|R|+1) times 2^|R| times the product of T. If every
member of T is at most Y, the primorial bound gives s ≤ 3Y.

The open hypothesis asks for a uniform upper bound on these first-generation
primes in the composite branch. It involves finite sets inside the interval
up to the largest root, with the two free valuation exponents eliminated.
The last theorem proves the converse implication back to that hypothesis.
-/
-- Credit: @romius

open Finset
open scoped Classical
namespace OMA.RootMass1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1 (proth_mod_of_dvd two_mul_gfn gfn_mod_four root_mem no_collide not_sq_dvd_lhs)

/-- Relative error when replacing each factor q by q+1. -/
theorem shift_error (R : Finset ℕ) (M : ℕ) (lower : ∀ q ∈ R, M ≤ q+1) :
    M*(∏ q ∈ R,(q+1)) ≤ M*(∏ q ∈ R,q) + R.card*(∏ q ∈ R,(q+1)) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert q R fresh ih =>
    have old := ih (fun a ha => lower a (mem_insert_of_mem ha))
    have small := lower q (mem_insert_self ..)
    simp only [prod_insert fresh,card_insert_of_notMem fresh]
    nlinarith only [Nat.mul_le_mul_left q old,
      Nat.mul_le_mul_right (∏ a ∈ R,(a+1)) small,
      Nat.zero_le (R.card*(∏ a ∈ R,(a+1)))]

/-- An integer gap after the powers of three have been removed from the shifted product. -/
theorem first_layer_gap {e U V : ℕ} (R : Finset ℕ) (ep : 0 < e)
    (roots : 2*(∏ q ∈ R,q) = 1+3^e)
    (lower : ∀ q ∈ R, 3 ≤ q ∧ 2*e ≤ q)
    (factor : 3^V*U = ∏ q ∈ R,(q+1)) :
    2*e ≤ (2*R.card+1)*U := by
  let Q := ∏ q ∈ R,q
  let S := ∏ q ∈ R,(q+1)
  let k := R.card
  change 2*Q=1+3^e at roots
  change 3^V*U=S at factor
  have monotone : Q ≤ S := prod_le_prod' (fun q _ => Nat.le_succ q)
  have ksize : k ≤ e := by
    have qmin : 3^k ≤ Q := calc
      _ = ∏ _q ∈ R,(3:ℕ) := by simp [k]
      _ ≤ Q := prod_le_prod' (fun q hq => (lower q hq).1)
    have qpos : 0 < Q := Finset.prod_pos (fun q hq => lt_of_lt_of_le (by decide : 0 < 3) (lower q hq).1)
    have qle : Q ≤ 3^e := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (qmin.trans qle)
  have err : (2*e)*S ≤ (2*e)*Q+k*S := shift_error R _ (fun q hq => by have := (lower q hq).2; omega)
  have boundS : S ≤ 2*Q := by
    apply Nat.le_of_mul_le_mul_left _ ep
    nlinarith only [err,Nat.mul_le_mul_right S ksize]
  have epos : 0 < 3^e := by positivity
  have spos : 0 < S := by omega
  have upos : 0 < U := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at factor; omega
  have vsmall : V ≤ e := by
    by_contra! hv
    have pw := Nat.pow_le_pow_right (by decide : 0 < 3) (show e+1 ≤ V by omega)
    rw [pow_succ] at pw
    have small := Nat.le_mul_of_pos_right (3^V) upos
    omega
  have ne : R.Nonempty := by
    by_contra! h
    have Qone : Q=1 := by simp [Q,h]
    have three := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ e by omega)
    norm_num at three
    omega
  obtain ⟨q,hq⟩ := ne
  have bigS : 2*e ≤ S := (lower q hq).2.trans ((Nat.le_of_dvd (by omega : 0 < Q)
    (show q ∣ Q from dvd_prod_of_mem (fun x => x) hq)).trans monotone)
  have gt : 3^e < 2*S := by omega
  have div : 3^V ∣ 2*S-3^e := Nat.dvd_sub ((show 3^V ∣ S from ⟨U,factor.symm⟩).mul_left 2)
    (Nat.pow_dvd_pow _ vsmall)
  have cost := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) div
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^V by positivity)
  · change 3^V*(2*e) ≤ 3^V*((2*k+1)*U)
    calc
      _ ≤ (2*k+1)*S := by
        nlinarith only [Nat.mul_le_mul_left (2*e) cost,err,bigS,
          congrArg (fun x : ℕ => (2*e)*x) (Nat.sub_add_cancel gt.le),
          congrArg (fun x : ℕ => (2*e)*x) roots]
      _ = _ := by rw [←factor]; ring

/-- A dyadic congruence on the 3-part of a shifted root bounds the order of
its remaining factor modulo the root. -/
theorem cofactor_power {s j q a m : ℕ} (hm : 2 ≤ m) (sm : m ≤ s)
    (root : q ∣ 1+3^(2^s)) (rep : q+1=a*3^j) (phase : 2^m ∣ 3^j-1) :
    (a : ZMod q)^(2^(s+3-m))=1 := by
  have period : 2^(s+1) ∣ j*2^(s+3-m) := by
    by_cases hz : j=0
    · simp [hz]
    have four := (Nat.pow_dvd_pow 2 hm).trans phase
    have even : Even j := by
      by_contra h
      obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
      have val : 3^j%4=3 := by
        rw [hk,pow_succ,pow_mul]
        have h9 : 9^k%4=1 := by rw [Nat.pow_mod]; norm_num
        rw [Nat.mul_mod,show 3^2=9 by decide,h9]
      have pos : 0<3^j := by positivity
      norm_num at four
      omega
    have powpos : 1<3^j := Nat.one_lt_pow hz (by decide)
    have val := (padicValNat_dvd_iff_le (by omega : 3^j-1≠0)).1 phase
    have boost := padicValNat.pow_two_sub_one (x:=3) (by decide) (by decide) hz even
    have low : padicValNat 2 (3-1)=1 := by decide +kernel
    have high : padicValNat 2 (3+1)=2 := by decide +kernel
    rw [low,high] at boost
    obtain ⟨w,hw⟩ := (padicValNat_dvd_iff_le hz).2 (show m-2 ≤ padicValNat 2 j by omega)
    refine ⟨w,?_⟩
    rw [hw,show s+1=(m-2)+(s+3-m) by omega,pow_add]
    ring
  have neg : (3:ZMod q)^(2^s) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).2 root
    push_cast at z
    linear_combination z
  have cyc : (3:ZMod q)^(2^(s+1))=1 := by rw [pow_succ,pow_mul,neg]; ring
  obtain ⟨w,hw⟩ := period
  have kill : ((3:ZMod q)^j)^(2^(s+3-m))=1 := by
    rw [←pow_mul,hw,pow_mul,cyc,one_pow]
  have prod1 : (a:ZMod q)*3^j=1 := by
    have cast := congrArg (fun x : ℕ => (x:ZMod q)) rep
    push_cast at cast
    simpa using cast.symm
  have raised := congrArg (fun x : ZMod q => x^(2^(s+3-m))) prod1
  simpa only [mul_pow,kill,mul_one,one_pow] using raised

/-- Each root must have an immediate prime divisor greater than three in its successor. -/
theorem large_factor_of_shift {q s : ℕ} (hs : 8 ≤ s) (hq : q.Prime) (two : q≠2)
    (root : q ∣ 1+3^(2^s)) : ∃r : ℕ,r.Prime ∧ 3<r ∧ r∣q+1 := by
  have md := proth_mod_of_dvd hq two root
  have pw : 256 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (by decide) hs
  rw [pow_succ'] at md
  have qtwo := hq.two_le
  have multiple : 2*(2^s) ∣ q-1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp (by
      change 1%(2*2^s) = q%(2*2^s)
      rw [md,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨v,hv⟩ := multiple
  let b := 2^s*v+1
  have rep : q+1=2*b := by dsimp [b]; nlinarith only [hv,Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have big : 255<q := by
    by_contra! small
    rw [Nat.mod_eq_of_lt (by omega : q<2*2^s)] at md
    omega
  by_contra! no
  have even : 2 ∣ 2^s*v := (dvd_pow_self 2 (by omega : s≠0)).mul_right v
  let j := b.primeFactorsList.length
  have smooth : b=3^j := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (show b≠0 by omega)
    intro r hr rd
    have dl : r ∣ q+1 := rep ▸ rd.mul_left 2
    have small : r ≤ 3 := by by_contra! h; exact no r hr h dl
    have min := hr.two_le
    by_contra! ne
    have two' : r=2 := by omega
    subst r
    dsimp [b] at rd
    omega
  have phase : 2^s ∣ 3^j-1 := by rw [←smooth]; exact ⟨v,rfl⟩
  have ch := cofactor_power (m:=s) (by omega) le_rfl root (rep.trans (by rw [smooth])) phase
  rw [show s+3-s=3 by omega] at ch
  norm_num1 at ch
  have bad : q ∣ 255 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    linear_combination (norm:=ring_nf) ch)
  exact (not_le_of_gt big) (Nat.le_of_dvd (by decide) bad)

theorem root_data {s : ℕ} (hs : 8 ≤ s) (square : Squarefree (1+3^(2^s))) :
    let G := (1+3^(2^s))/2
    let R := G.primeFactors
    2*(∏ q ∈ R,q) = 1+3^(2^s) ∧
    ∀q ∈ R,q.Prime ∧ q∣1+3^(2^s) ∧ 3<q ∧ 2*2^s ≤ q ∧ (q+1).factorization 2=1 := by
  intro G R
  have full : 2*G=1+3^(2^s) := two_mul_gfn s
  have gd : G ∣ 1+3^(2^s) := ⟨2,by rw [←full,mul_comm]⟩
  refine ⟨?_,?_⟩
  · rw [show (∏ q ∈ R,q) = G from Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd gd)]
    exact full
  intro q hq
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
  have rf := qd.trans gd
  have qa := qp.two_le
  have two : q≠2 := by
    rintro rfl
    have fm := gfn_mod_four (s:=s) (by omega)
    omega
  have md := proth_mod_of_dvd qp two rf
  rw [pow_succ'] at md
  have minim : 256 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (by decide) hs
  have large : 2*2^s ≤ q := by
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at md
    omega
  have div := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp
    (show 1 ≡ q [MOD 2*2^s] by change 1%(2*2^s)=q%(2*2^s); rw [md,Nat.mod_eq_of_lt (by omega)])
  have four : 4 ∣ q-1 := (show 2^2 ∣ 2*2^s by
    rw [←pow_succ']; exact Nat.pow_dvd_pow _ (by omega)).trans div
  refine ⟨qp,rf,by omega,large,?_⟩
  have pos : q+1≠0 := by omega
  have lb := (Nat.prime_two.dvd_iff_one_le_factorization pos).mp (by omega : 2 ∣ q+1)
  by_contra! h
  have ub := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr (show 2 ≤ (q+1).factorization 2 by omega)
  norm_num at ub
  omega

/-- Factor the first-generation product. Its prime-to-six part is squarefree,
with precisely the prime divisors greater than three appearing in root successors. -/
theorem first_layer_factors {s u v : ℕ} {R P : Finset ℕ}
    (rp : R ⊆ P) (one : ∀q ∈ R,(q+1).factorization 2=1)
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p)) :
    ∃V C : ℕ, 3^V*(2^R.card*C)=(∏ q ∈ R,(q+1)) ∧ Squarefree C ∧
      ∀r : ℕ,r∈C.primeFactors ↔ r.Prime ∧ 3<r ∧ ∃q∈R,r∣q+1 := by
  let S := ∏ q ∈ R,(q+1)
  have sz : S≠0 := (Finset.prod_pos (fun q _ => Nat.succ_pos q)).ne'
  let B := ordCompl[2] S
  have bz : B≠0 := (Nat.ordCompl_pos 2 sz).ne'
  let V := B.factorization 3
  let C := ordCompl[3] B
  have cz : C≠0 := (Nat.ordCompl_pos 3 bz).ne'
  have dcb : C∣B := Nat.ordCompl_dvd B 3
  have dcs := dcb.trans (Nat.ordCompl_dvd S 2)
  have two : ¬2∣C := fun d => Nat.not_dvd_ordCompl Nat.prime_two sz (d.trans dcb)
  have three : ¬3∣C := Nat.not_dvd_ordCompl Nat.prime_three bz
  have vtwo : S.factorization 2=R.card := calc
    _ = ∑q∈R,(q+1).factorization 2 := Nat.factorization_prod_apply (fun _ _ => by omega)
    _ = ∑_q∈R,(1:ℕ) := sum_congr rfl one
    _ = _ := by simp
  have split : 3^V*(2^R.card*C)=S := calc
    _ = 2^R.card*(3^V*C) := by ring
    _ = 2^(S.factorization 2)*B := by rw [vtwo,Nat.ordProj_mul_ordCompl_eq_self B 3]
    _ = _ := Nat.ordProj_mul_ordCompl_eq_self S 2
  have lift : S ∣ (1+3^(2^s))*(∏ p ∈ P,(p+1)) :=
    (Finset.prod_dvd_prod_of_subset R P (fun q => q+1) rp).mul_left _
  have over3 {r : ℕ} (hr : r.Prime) (d : r ∣ C) : 3<r := by
    have := hr.two_le
    by_contra! low
    rcases (show r=2 ∨ r=3 by omega) with h|h
    · exact two (h ▸ d)
    · exact three (h ▸ d)
  refine ⟨V,C,split,Nat.squarefree_iff_prime_squarefree.mpr ?_,?_⟩
  · intro r hr dsq
    have d := (dvd_mul_right r r).trans dsq
    exact not_sq_dvd_lhs hp div hr (over3 hr d) ((dsq.trans dcs).trans lift)
  intro r
  constructor
  · intro h
    obtain ⟨hr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨hr,over3 hr d,(Prime.dvd_finsetProd_iff hr.prime _).mp (d.trans dcs)⟩
  · rintro ⟨hr,big,q,hq,d⟩
    have dS := d.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hq)
    change r ∣ S at dS
    rw [←split] at dS
    apply Nat.mem_primeFactors.mpr
    refine ⟨hr,?_,cz⟩
    rcases hr.dvd_mul.mp dS with d3|rest
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow d3)
      omega
    rcases hr.dvd_mul.mp rest with d2|good
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d2)
      omega
    exact good

/-- The squarefree first-generation cofactor must grow even if the two exponents
on the right of the original divisibility are unrestricted. -/
theorem first_layer_mass {s u v : ℕ} {P : Finset ℕ} (hs : 8 ≤ s)
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p)) :
    let R := ((1+3^(2^s))/2).primeFactors
    let T := R.biUnion fun q => (q+1).primeFactors.filter (3 < ·)
    2^(s+1) ≤ (2*R.card+1)*2^R.card*(∏ r ∈ T,r) ∧ R.card ≤ T.card := by
  intro R T
  have square := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.squarefree_gfn (by omega : 1 ≤ s) hp div
  obtain ⟨full,info⟩ := root_data hs square
  change 2*(∏ q ∈ R,q)=1+3^(2^s) at full
  have incl : R⊆P := fun q hq => root_mem hp div (info q hq).1 (info q hq).2.2.1 (info q hq).2.1
  obtain ⟨V,C,fac,sq,mem⟩ := first_layer_factors incl (fun q hq => (info q hq).2.2.2.2) hp div
  have setEq : T = C.primeFactors := by
    ext r
    rw [mem]
    change r ∈ R.biUnion (fun q => (q+1).primeFactors.filter (3 < ·)) ↔ _
    simp only [mem_biUnion,mem_filter,Nat.mem_primeFactors]
    constructor
    · rintro ⟨q,hq,⟨hr,rd,_⟩,big⟩
      exact ⟨hr,big,q,hq,rd⟩
    · rintro ⟨hr,big,q,hq,rd⟩
      exact ⟨q,hq,⟨hr,rd,by omega⟩,big⟩
  have gap := first_layer_gap R (by positivity : 0<2^s) full
    (fun q hq => ⟨(info q hq).2.2.1.le,(info q hq).2.2.2.1⟩) fac
  constructor
  · rw [setEq,Nat.prod_primeFactors_of_squarefree sq,pow_succ',mul_assoc]
    exact gap
  classical
  have child : ∀q∈R,∃r : ℕ,r.Prime ∧ 3<r ∧ r∣q+1 := fun q hq =>
    large_factor_of_shift hs (info q hq).1 (by have := (info q hq).2.2.1; omega) (info q hq).2.1
  choose f hf using child
  have pick (q : ℕ) (hq : q∈R) : f q hq ∈ T := setEq ▸ ((mem _).2
    ⟨(hf q hq).1,(hf q hq).2.1,q,hq,(hf q hq).2.2⟩)
  apply Finset.card_le_card_of_injOn (fun q : ℕ => if h : q∈R then f q h else 0)
  · intro q hq
    change q∈R at hq
    change (if h : q∈R then f q h else 0) ∈ T
    rw [dif_pos hq]
    exact pick q hq
  · intro a ha b hb eq
    change a∈R at ha
    change b∈R at hb
    change (if h : a∈R then f a h else 0)=(if h : b∈R then f b h else 0) at eq
    rw [dif_pos ha,dif_pos hb] at eq
    by_contra ne
    exact no_collide hp div (hf a ha).1 (hf a ha).2.1 (incl ha) (incl hb)
      (hf a ha).2.2 (eq.symm ▸ (hf b hb).2.2) ne

/-- A cutoff on the first-generation primes gives a linear cutoff on the level. -/
theorem cutoff_level {s u v Y : ℕ} {P : Finset ℕ} (hs : 8 ≤ s)
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p))
    (cut : ∀q∈((1+3^(2^s))/2).primeFactors,∀ r : ℕ,r.Prime → 3<r → r∣q+1 → r ≤ Y) :
    s ≤ 3*Y := by
  let R := ((1+3^(2^s))/2).primeFactors
  let T := R.biUnion fun q => (q+1).primeFactors.filter (3 < ·)
  obtain ⟨mass,count⟩ := first_layer_mass hs hp div
  change 2^(s+1) ≤ (2*R.card+1)*2^R.card*(∏ r ∈ T,r) at mass
  change R.card ≤ T.card at count
  have facts (r : ℕ) (hr : r∈T) : r.Prime ∧ 3<r ∧ r≤Y := by
    obtain ⟨q,hq,mem⟩ := mem_biUnion.mp hr
    obtain ⟨prime,big⟩ := mem_filter.mp mem
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp prime
    exact ⟨rp,big,cut q hq r rp big rd⟩
  have two : 2*T.card ≤ Y := by
    have card : T.card ≤ (range (Y/2)).card := by
      apply Finset.card_le_card_of_injOn (fun r : ℕ => (r-3)/2)
      · intro r hr
        have f := facts r hr
        apply mem_range.mpr
        change (r-3)/2 < Y/2
        omega
      · intro a ha b hb eq
        have h := facts a ha
        have g := facts b hb
        have oa := Nat.odd_iff.mp (h.1.odd_of_ne_two (by omega))
        have ob := Nat.odd_iff.mp (g.1.odd_of_ne_two (by omega))
        change (a-3)/2=(b-3)/2 at eq
        omega
    rw [card_range] at card
    omega
  have sub : T ⊆ (range (Y+1)).filter Nat.Prime := by
    intro r hr
    have f := facts r hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),f.1⟩
  have product : (∏ r ∈ T,r) ≤ 4^Y := by
    apply le_trans _ (primorial_le_four_pow Y)
    apply Nat.le_of_dvd (Finset.prod_pos ?_) (Finset.prod_dvd_prod_of_subset _ _ (fun r => r) sub)
    exact fun r hr => (mem_filter.mp hr).2.pos
  have coeff (k : ℕ) : 2*k+1 ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ 2 (k+1)]
      have positive : 1<2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
      omega
  have raised : 2^(s+1) ≤ 2^(2*R.card+1+2*Y) := calc
    _ ≤ _ := mass
    _ ≤ 2^(R.card+1)*2^R.card*4^Y := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (coeff _)) product
    _ = _ := by rw [←pow_add,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]; congr 1; omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp raised
  omega

theorem large_child {s u v : ℕ} {P : Finset ℕ} (hs : 8 ≤ s)
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p)) :
    ∃q∈((1+3^(2^s))/2).primeFactors,∃r : ℕ,r.Prime ∧ 3<r ∧ r∣q+1 ∧ s ≤ 3*r := by
  by_contra! absent
  have bound := cutoff_level (Y:=(s-1)/3) hs hp div (fun q hq r hr big rd => by
    have := absent q hq r hr big rd
    omega)
  omega

/-- When there are few first-generation primes, the product estimate gives
an exponential restriction in addition to the linear cutoff. -/
theorem sparse_layer {s u v Y : ℕ} {P : Finset ℕ} (hs : 8 ≤ s)
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p)) :
    let R := ((1+3^(2^s))/2).primeFactors
    let T := R.biUnion fun q => (q+1).primeFactors.filter (3 < ·)
    (∀r∈T,r≤Y) →
    2^(s+1) ≤ (2*R.card+1)*2^R.card*Y^T.card := by
  intro R T bound
  obtain ⟨mass,_⟩ := first_layer_mass hs hp div
  apply mass.trans
  apply Nat.mul_le_mul_left
  calc
    (∏r∈T,r) ≤ ∏_r∈T,Y := prod_le_prod' bound
    _ = _ := by simp

/-- Remove the 2-part and the 3-part of a product. The result gives the exact
certificate for the existence of the two unrestricted exponents. -/
theorem strip_certificate (D N : ℕ) (dz : D≠0) :
    (∃u v : ℕ,D ∣ 2^u*3^v*N) ↔ ordCompl[3] (ordCompl[2] D) ∣ N := by
  let B := ordCompl[2] D
  let C := ordCompl[3] B
  have bz : B≠0 := (Nat.ordCompl_pos 2 dz).ne'
  have dcb : C∣B := Nat.ordCompl_dvd B 3
  have cd := dcb.trans (Nat.ordCompl_dvd D 2)
  have decomp : D=2^(D.factorization 2)*3^(B.factorization 3)*C := by
    calc
      D = 2^(D.factorization 2)*B := (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
      _ = _ := by nth_rw 1 [show B=3^(B.factorization 3)*C from (Nat.ordProj_mul_ordCompl_eq_self B 3).symm]; ring
  change (∃u v : ℕ,D ∣ 2^u*3^v*N) ↔ C ∣ N
  constructor
  · rintro ⟨u,v,h⟩
    have cop2 : C.Coprime 2 := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => Nat.not_dvd_ordCompl Nat.prime_two dz (hd.trans dcb)) |>.symm
    have cop3 : C.Coprime 3 := (Nat.coprime_ordCompl Nat.prime_three bz).symm
    exact ((cop2.pow_right u).mul_right (cop3.pow_right v)).dvd_of_dvd_mul_left (cd.trans h)
  · intro h
    refine ⟨D.factorization 2,B.factorization 3,?_⟩
    calc
      D = _ := decomp
      _ ∣ _ := Nat.mul_dvd_mul_left _ h

/-- Primes above every root can be removed from a feasible supplier configuration.
Only primes in the explicit interval up to the largest root need be considered. -/
theorem trim_to_roots {s u v : ℕ} {P : Finset ℕ}
    (hp : ∀p ∈ P,p.Prime ∧ 3<p)
    (div : (1+3^(2^s))*(∏ p ∈ P,(p+1)) ∣ 2^u*3^v*(∏ p ∈ P,p)) :
    let F := 1+3^(2^s)
    let R := (F/2).primeFactors
    let K := R.sup id
    let A := P.filter (· ≤ K)
    let D := F*(∏p∈A,(p+1))
    ordCompl[3] (ordCompl[2] D) ∣ ∏p∈A,p := by
  intro F R K A D
  let B := ordCompl[2] D
  let C := ordCompl[3] B
  have fp : 0<F := by dsimp [F]; positivity
  have dp : 0<D := Nat.mul_pos fp (Finset.prod_pos (fun p _ => Nat.succ_pos p))
  have bp : 0<B := Nat.ordCompl_pos 2 dp.ne'
  have dcb : C∣B := Nat.ordCompl_dvd B 3
  have cd := dcb.trans (Nat.ordCompl_dvd D 2)
  have sub : A⊆P := filter_subset ..
  have reduced : D ∣ F*(∏ p ∈ P,(p+1)) :=
    Nat.mul_dvd_mul_left F (prod_dvd_prod_of_subset _ _ _ sub)
  have data {r : ℕ} (hr : r.Prime) (d : r∣C) : 3<r := by
    have h2 : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two dp.ne' (d.trans dcb)
    have h3 : r≠3 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_three bp.ne' d
    have := hr.two_le
    omega
  have square : Squarefree C := Nat.squarefree_iff_prime_squarefree.mpr (fun r hr sq =>
    not_sq_dvd_lhs hp div hr (data hr ((dvd_mul_right r r).trans sq)) ((sq.trans cd).trans reduced))
  change C ∣ ∏p∈A,p
  rw [←Nat.prod_primeFactors_of_squarefree square]
  apply prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
  have big := data rp rd
  have dD := rd.trans cd
  have rP := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.mem_of_dvd_lhs hp div rp big (dD.trans reduced)
  apply mem_filter.mpr
  refine ⟨rP,?_⟩
  rcases rp.dvd_mul.mp dD with root|child
  · have half : r∣F/2 := by
      have eqn : 2*(F/2)=F := two_mul_gfn s
      rw [←eqn] at root
      exact (rp.dvd_mul.mp root).resolve_left fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have rh : r∈R := Nat.mem_primeFactors.mpr ⟨rp,half,by
      have eqn : 2*(F/2)=F := two_mul_gfn s
      omega⟩
    exact Finset.le_sup (f:=id) rh
  · obtain ⟨p,pa,rpdiv⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp child
    have k := (mem_filter.mp pa).2
    have hpp := hp p (sub pa)
    have odd := Nat.odd_iff.mp (hpp.1.odd_of_ne_two (by omega))
    have rsmall := Nat.le_of_dvd (Nat.succ_pos p) rpdiv
    have ne : r≠p+1 := by
      rintro rfl
      have odd' := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
      omega
    omega

end OMA.RootMass1052

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R2
open OMA.RootMass1052

/-- Bounding all immediate successor primes up to Y bounds the level by 3Y. -/
def H1 : Prop := ∀s u v Y : ℕ,∀P : Finset ℕ,8 ≤ s →
  (∀p∈P,p.Prime ∧ 3<p) →
  (1+3^(2^s))*(∏ p∈P,(p+1)) ∣ 2^u*3^v*(∏p∈P,p) →
  (∀q∈((1+3^(2^s))/2).primeFactors,∀r : ℕ,r.Prime → 3<r → r∣q+1 → r≤Y) → s≤3*Y

/-- The remaining bound concerns only the first generation, for configurations
inside a finite interval. Both unrestricted exponents have been eliminated. -/
def H2 : Prop := ∃Y : ℕ,∀s : ℕ,12 ≤ s →
  let F := 1+3^(2^s)
  let R := (F/2).primeFactors
  ¬(F/2).Prime → ∀A : Finset ℕ,
  (∀p∈A,p.Prime ∧ 3<p ∧ p≤R.sup id) →
  (let D := F*(∏p∈A,(p+1))
   ordCompl[3] (ordCompl[2] D) ∣ ∏p∈A,p) →
  ∀q∈R,∀r : ℕ,r.Prime → 3<r → r∣q+1 → r≤Y

theorem cutoff_proved : H1 := fun _ _ _ _ _ hs hp div cut => cutoff_level hs hp div cut

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  rintro bound ⟨Y,cap⟩
  refine ⟨3*Y,?_⟩
  intro s u v P hs _ composite _ _ hp div
  let R := ((1+3^(2^s))/2).primeFactors
  let A := P.filter (· ≤ R.sup id)
  apply bound s u v Y P (by omega) hp div
  apply cap s hs composite A
  · intro p ha
    obtain ⟨hP,small⟩ := mem_filter.mp ha
    exact ⟨(hp p hP).1,(hp p hP).2,small⟩
  · exact trim_to_roots hp div

/-- A uniform level bound in the parent also bounds these first-generation
primes, including the finitely many levels skipped in the parent. -/
theorem child_bound_of_parent (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2) : H2 := by
  obtain ⟨B,bound⟩ := parent
  let K := max B 61
  refine ⟨2+3^(2^K),?_⟩
  intro s hs F R composite A info cert q hq r hr big rd
  let D := F*(∏p∈A,(p+1))
  have dz : D≠0 := (Nat.mul_pos (show 0<F by dsimp [F]; positivity)
    (Finset.prod_pos (fun q _ => Nat.succ_pos q))).ne'
  obtain ⟨u,v,div⟩ := (strip_certificate D (∏p∈A,p) dz).2 cert
  have hp (p : ℕ) (h : p∈A) := And.intro (info p h).1 (info p h).2.1
  have sk : s ≤ K := by
    by_cases exclude : s ∈ ({13,15,19,21,26,29,31,32,34,36,38,39,44,45,49,51,54,56,60,61}:Finset ℕ)
    · have back : s≤61 := by simp only [mem_insert,mem_singleton] at exclude; omega
      exact back.trans (le_max_right ..)
    exact (bound s u v A hs exclude composite (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.squarefree_gfn (by omega) hp div)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.two_proth_roots hs composite hp div) hp div).trans (le_max_left ..)
  have qd := Nat.mem_primeFactors.mp hq
  have qle := Nat.le_of_dvd (Nat.pos_of_ne_zero qd.2.2) qd.2.1
  have rle := Nat.le_of_dvd (Nat.succ_pos q) rd
  have size := Nat.pow_le_pow_right (by decide : 0<3) (Nat.pow_le_pow_right (by decide : 0<2) sk)
  change q≤(1+3^(2^s))/2 at qle
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R2
