import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3

/-! For a support of exactly three repeated odd primes, four valuation classes
require two distinct large residue-two prime divisors. Their abundance is too
small. The remaining classes have a named repeated prime r, a confined third
prime y, and a lower bound on the multiplicity of r.
Prime certificates and the single-component propagation lemmas follow the
parent by @Pixelstorm44. The cardinality cap also appears in @perturbedmuffin's
desk note. -/

namespace EightSupport
open Finset

theorem one_plus_sum (S : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈S,0 ≤ f x) :
    1+∑ x∈S,f x  ≤  ∏ x∈S,(1+f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have an:=nn a (mem_insert_self ..)
    have rest : ∀ x∈S,0 ≤ f x := fun x m => nn x (mem_insert_of_mem m)
    have h:=ih rest
    have sn : 0 ≤ ∑ x∈S,f x := sum_nonneg rest
    rw [sum_insert fresh,prod_insert fresh]
    nlinarith [mul_nonneg an sn,mul_nonneg an (sub_nonneg.mpr h)]

theorem reciprocal_sum (S : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈S,0 ≤ f x) :
    (1-∑ x∈S,f x)*(∏ x∈S,(1+f x)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have an:=nn a (mem_insert_self ..)
    have rest : ∀ x∈S,0 ≤ f x := fun x m => nn x (mem_insert_of_mem m)
    have h:=ih rest
    let s := ∑ x∈S,f x
    let P := ∏ x∈S,(1+f x)
    have sn : 0 ≤ s := sum_nonneg rest
    have pn : 0 ≤ P := prod_nonneg (fun x m => by linarith [rest x m])
    have step : (1-(f a+s))*(1+f a) ≤ 1-s := by nlinarith [mul_nonneg an sn,sq_nonneg (f a)]
    rw [sum_insert fresh,prod_insert fresh]
    change (1-(f a+s))*((1+f a)*P) ≤ 1
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right step pn).trans h

theorem size {S : Finset ℕ} (safe : ∀ z∈S,S.card+3 ≤ z)
    (upper : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (high : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ))) :
    S.card ≤ 44 := by
  let f := fun z : ℕ => (5:ℚ)/z
  have fn (z : ℕ) (_ : z∈S) : 0 ≤ f z := by dsimp [f]; positivity
  have low : (1/5001:ℚ)<∑ z∈S,f z := by
    have h:=reciprocal_sum S f fn
    change (5001/5000:ℚ)<∏ z∈S,(1+f z) at high
    by_contra! no
    have coefficient : (5000/5001:ℚ) ≤ 1-∑ z∈S,f z := by linarith
    have pp : 0 ≤ ∏ z∈S,(1+f z) := by linarith
    have bad := mul_le_mul_of_nonneg_right coefficient pp
    linarith
  let c : ℚ := (S.card+3:ℚ)/5
  have cp : 0<c := by dsimp [c]; positivity
  have bound : 1 + c*(∑ z∈S,f z)  ≤  2101/2097 := by
    rw [mul_sum]
    refine (one_plus_sum S (fun z => c*f z) (fun z m => mul_nonneg cp.le (fn z m))).trans ?_
    refine (prod_le_prod (fun z m => by have := mul_nonneg cp.le (fn z m); linarith) ?_).trans upper
    intro z zm
    have size : (S.card:ℚ)+3 ≤ z := by exact_mod_cast safe z zm
    have den : 0<(z:ℚ)-2-S.card := by linarith
    have cz : (0:ℚ) ≤ S.card := by positivity
    have zp : 0 < (z:ℚ) := by linarith
    change 1+((S.card:ℚ)+3)/5*(5/z)  ≤  ((z:ℚ)+1)/(z-2-S.card)
    field_simp [den.ne',zp.ne']
    nlinarith [sq_nonneg (S.card:ℚ)]
  have strictly := mul_lt_mul_of_pos_left low cp
  dsimp [c] at strictly bound
  by_contra! large
  have big : (45:ℚ) ≤ S.card := by exact_mod_cast large
  linarith
end EightSupport

namespace EightPair
open Finset

theorem residue_prime {n : ℕ} (h : n%3=2) : ∃ p : ℕ,p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at h
    have c : a%3=2 ∨ b%3=2 := by
      by_contra! neither
      have ca : a%3=0 ∨ a%3=1 := by omega
      have cb : b%3=0 ∨ b%3=1 := by omega
      rcases ca with ca|ca <;> rcases cb with cb|cb <;> rw [ca,cb] at h <;> omega
    rcases c with c|c
    · obtain ⟨p,hp,da,r⟩ := ha c
      exact ⟨p,hp,da.trans (dvd_mul_right a b),r⟩
    · obtain ⟨p,hp,db,r⟩ := hb c
      exact ⟨p,hp,db.trans (dvd_mul_left b a),r⟩

theorem paired {N p : ℕ} (rN : N%3=1) (rp : p%3=2) (d : p∣N) (sq : ¬p^2∣N) :
    ∃ s : ℕ,s.Prime ∧ s∣N ∧ s%3=2 ∧ s≠p := by
  obtain ⟨v,hv⟩ := d
  have rv : v%3=2 := by
    rw [hv,Nat.mul_mod,rp] at rN
    omega
  obtain ⟨s,sp,sv,sr⟩ := residue_prime rv
  refine ⟨s,sp,sv.trans (hv ▸ dvd_mul_left _ _),sr,?_⟩
  rintro rfl
  apply sq
  rw [hv,pow_two]
  exact Nat.mul_dvd_mul_left _ sv

theorem no_small {k s : ℕ} (pr : s.Prime) (odd : s≠2) (res : s%3=2)
    (div : s∣65537^(2^k)+1) (ok : (List.range (94465/2^(k+1)+1)).all (fun i => let q:=1+2^(k+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^k)+1))=true) :
    94465<s := by
  by_contra! small
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pr odd div
  have positive : 0<u := by
    by_contra! z
    have zero : u=0 := by omega
    rw [zero, zero_mul, zero_add] at hu
    exact pr.ne_one hu
  let i:=u-1
  have eqn : 1+2^(k+1)*(i+1)=s := by
    have iu : i+1=u := by dsimp [i]; omega
    rw [iu,Nat.mul_comm,Nat.add_comm]; exact hu.symm
  have bound : i<94465/2^(k+1)+1 := by
    have ht : u*2^(k+1)≤94465 := by omega
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ht
    dsimp [i];omega
  have pass:=List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  simp only [eqn,decide_eq_true_eq] at pass
  rcases pass with impossible|no|bad
  · omega
  · exact no res
  · exact bad div

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem table4 : (List.range (94465/2^(4+1)+1)).all (fun i => let q:=1+2^(4+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^4)+1))=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem table8 : (List.range (94465/2^(8+1)+1)).all (fun i => let q:=1+2^(8+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^8)+1))=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem table11 : (List.range (94465/2^(11+1)+1)).all (fun i => let q:=1+2^(11+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^11)+1))=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem table12 : (List.range (94465/2^(12+1)+1)).all (fun i => let q:=1+2^(12+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^12)+1))=true := by decide +kernel
end EightPair

namespace EightEnvelope
open Finset

theorem at_most_three {S : Finset ℕ} {p s : ℕ}
    (w : 65537 ∈ S) (a : p ∈ S) (b : s ∈ S) (np : p ≠ s)
    (hp : 94465 < p) (hs : 94465 < s)
    (mass : (5001/5000 : ℚ) < ∏ z∈S,(1+5/(z:ℚ))) : 4 ≤ S.card := by
  classical
  by_contra! small
  have wp : (65537:ℕ) ≠ p := by omega
  have ws : (65537:ℕ) ≠ s := by omega
  have sub : ({65537,p,s}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact w
    · exact a
    · exact b
  have pc : ({65537,p,s}:Finset ℕ).card = 3 := by simp [wp,ws,np]
  have same : ({65537,p,s}:Finset ℕ) = S :=
    eq_of_subset_of_card_le sub (by omega)
  rw [←same,prod_insert (by simp [wp,ws]),prod_pair np] at mass
  have up {x : ℕ} (hx : 94465 < x) : 1+5/(x:ℚ) ≤ 1+5/(94465:ℚ) := by
    have hx' : (94465:ℚ) ≤ x := by exact_mod_cast hx.le
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num) hx']
  have lo : 0 ≤ 1+5/(s:ℚ) := by positivity
  have upper := mul_le_mul (up hp) (up hs) lo (by norm_num)
  have final := mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℚ) ≤ 1+5/65537)
  norm_num at final mass
  linarith

theorem third {S : Finset ℕ} {p : ℕ} (w : 65537 ∈ S) (a : p ∈ S)
    (big : 65537 < p) (card : S.card = 3) :
    ∃ s : ℕ, s ≠ 65537 ∧ s ≠ p ∧ S={65537,p,s} := by
  classical
  let R := (S.erase 65537).erase p
  have pe : p ∈ S.erase 65537 := mem_erase.mpr ⟨ne_of_gt big,a⟩
  have cR : R.card=1 := by
    simp [R,card_erase_of_mem pe,card_erase_of_mem w,card]
  obtain ⟨s,rs⟩ := card_eq_one.mp cR
  have sm : s∈R := by simp [rs]
  obtain ⟨sp,sw,sm'⟩ := (show s ≠ p ∧ s ≠ 65537 ∧ s ∈ S by simpa [R] using sm)
  refine ⟨s,sw,sp,?_⟩
  have sub : ({65537,p,s}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact w
    · exact a
    · exact sm'
  have c : ({65537,p,s}:Finset ℕ).card=3 := by simp [ne_of_lt big,Ne.symm sw,Ne.symm sp]
  exact (eq_of_subset_of_card_le sub (by omega)).symm

end EightEnvelope

namespace EightBridge
open Finset EightPair

theorem four_from_pair {S : Finset ℕ} {k p : ℕ}
    (w : 65537 ∈ S)
    (mass : (5001/5000:ℚ) < ∏ z∈S,(1+5/(z:ℚ)))
    (forced : ∀ q : ℕ, q.Prime → q ≠ 2 → q%3=2 →
      q ∣ 65537^(2^k)+1 → 94465 < q → q∈S)
    (pr : p.Prime) (pb : 94465 < p) (rp : p%3=2)
    (rN : ((65537^(2^k)+1)/2)%3=1)
    (even : 2 ∣ 65537^(2^k)+1)
    (odd : Odd ((65537^(2^k)+1)/2))
    (pd : p ∣ (65537^(2^k)+1)/2) (ps : ¬p^2 ∣ (65537^(2^k)+1)/2)
    (table : (List.range (94465/2^(k+1)+1)).all (fun i => let q:=1+2^(k+1)*(i+1); decide (94465<q ∨ q%3≠2 ∨ ¬q∣65537^(2^k)+1))=true) :
    4 ≤ S.card := by
  have half : (65537^(2^k)+1)/2 ∣ 65537^(2^k)+1 := Nat.div_dvd_of_dvd even
  obtain ⟨s,sp,sd,sr,sn⟩ := paired rN rp pd ps
  have s2 : s ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat sd
  have sb := no_small sp s2 sr (sd.trans half) table
  exact EightEnvelope.at_most_three w (forced p pr (by omega) rp (pd.trans half) pb)
    (forced s sp s2 sr (sd.trans half) sb) (Ne.symm sn) pb sb mass
end EightBridge

namespace EightEvenComponent

/-- An odd prime of residue two that is the only such odd prime divisor
of an even-exponent component occurs at least twice in that component. -/
theorem square_required {z w j : ℕ} (zw : z%6=1 ∨ z%6=5) (je : Even j)
    (wp : w.Prime) (w2 : w≠2) (wr : w%3=2) (wd : w∣z^j+1)
    (unique : ∀ q : ℕ, q.Prime → q≠2 → q%3=2 → q∣z^j+1 → q=w) :
    w^2 ∣ z^j+1 := by
  obtain ⟨h,hh⟩ := je
  have zz : z^2 % 12=1 := by
    rw [pow_two,Nat.mul_mod]
    have options : z%12=1 ∨ z%12=5 ∨ z%12=7 ∨ z%12=11 := by omega
    rcases options with eq|eq|eq|eq <;> rw [eq] <;> decide
  have rem : z^j % 12=1 := by
    have exp : j=2*h := by omega
    rw [exp,pow_mul,Nat.pow_mod,(show z^2%12=1 from zz),one_pow]
    decide
  let v := (z^j+1)/2
  have split : z^j+1=2*v := by dsimp [v]; omega
  have dv : v∣z^j+1 := ⟨2,by rw [split,Nat.mul_comm]⟩
  have hv : w∣v := (wp.dvd_mul.mp (split ▸ wd)).resolve_left (fun d =>
    w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp d))
  have r : v%3=1 := by dsimp [v];omega
  by_contra no
  obtain ⟨q,qp,qd,qr,qn⟩ := EightPair.paired r wr hv (fun d => no (d.trans dv))
  have q2 : q≠2 := by rintro rfl; dsimp [v] at qd; omega
  exact qn (unique q qp q2 qr (qd.trans dv))

end EightEvenComponent

namespace EightClasses
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2478250459649-1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^52728733184 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^10283196928 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^5799424 ≠ 1
    reduce_mod_char
    decide

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 341114881-1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^170557440 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^113704960 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^68222976 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^983040 ≠ 1
    reduce_mod_char
    decide

private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 730882049-1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^365441024 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^56221696 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^106496 ≠ 1
    reduce_mod_char
    decide

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd




private theorem lift_twice {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (hm : e%(2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · exfalso
    apply hm
    rw [hu,show k*(2*u+1) = k+2*k*u by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 2400000 in
theorem classify {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (fm : 65537 ∈ S) (card : S.card = 3)
    (mass : (5001/5000:ℚ) < ∏ z∈S,(1+5/(z:ℚ)))
    (hlo : ¬8192 ∣ n.factorization 65537)
    (ban : ∀ q : ℕ,q.Prime → q<2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q∣n)
    (sat3 : ∀ p : ℕ,p.Prime → p∣n → p≠5 → ¬3∣p^n.factorization p+1)
    (sat5 : ¬5∣65537^n.factorization 65537+1) : ((n.factorization 65537%256=128 ∧ 14379237889∈S) ∨ (n.factorization 65537%1024=512 ∧ 70657∈S) ∨
  (n.factorization 65537%2048=1024 ∧ (341114881∈S ∨ 170557441∈S))) := by
  classical
  let e := n.factorization 65537
  have f2 := ((hS _).mp fm).2.2
  have fd : 65537∣n := (dvd_pow_self 65537 (by decide : 2≠0)).trans f2
  have fc := comp hn (by norm_num : Nat.Prime 65537) fd
  have get {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (he : e%(2*k)=k) (dr : q∣65537^k+1) : q∣n :=
    liftPrime pr h2 ((seed he dr).trans fc)
  have once {q : ℕ} (pr : q.Prime) (h2 : q≠2) (qd : q∣n) (absent : q∉S) : n.factorization q=1 :=
    simple hn pr qd (fun d => absent ((hS _).mpr ⟨pr,h2,d⟩))
  have next {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : p∣n) (pa : p∉S)
      (qp : q.Prime) (q2 : q≠2) (edge : q∣p+1) : q∣n := by
    have d := comp hn pp pd
    rw [once pp p2 pd pa,pow_one] at d
    exact liftPrime qp q2 (edge.trans d)
  have forced {k : ℕ} (he : e%(2*2^k)=2^k) (q : ℕ) (pr : q.Prime) (h2 : q≠2)
      (r : q%3=2) (d : q∣65537^(2^k)+1) (b : 94465 < q) : q∈S := by
    by_contra no
    have qd := get pr h2 he d
    have c := sat3 q pr qd (by omega)
    rw [once pr h2 qd no,pow_one] at c
    apply c
    omega
  by_contra no
  change ¬((e%256=128 ∧ 14379237889∈S) ∨ (e%1024=512 ∧ 70657∈S) ∨
  (e%2048=1024 ∧ (341114881∈S ∨ 170557441∈S))) at no
  have h0 : e%2 ≠ 1 := by
    intro he
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) (get (by norm_num : Nat.Prime 11) (by decide) (k:=1) he (by decide +kernel))
  have h1 : e%4 ≠ 2 := by
    intro he
    exact sat5 (seed (k:=2) he (by decide))
  have h2 : e%8 ≠ 4 := by
    intro he
    exact ban 17 (by norm_num : Nat.Prime 17) (by decide) (by decide) (get (by norm_num : Nat.Prime 17) (by decide) (k:=4) he (by decide +kernel))
  have h3 : e%16 ≠ 8 := by
    intro he
    exact ban 257 (by norm_num : Nat.Prime 257) (by decide) (by decide) (get (by norm_num : Nat.Prime 257) (by decide) (k:=8) he (by decide +kernel))
  have h4 : e%32 ≠ 16 := by
    intro he
    have four := EightBridge.four_from_pair (k:=4) (p:=4365089) fm mass (forced he) (by norm_num : Nat.Prime 4365089)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table4
    omega
  have h5 : e%64 ≠ 32 := by
    intro he
    exact ban 1409 (by norm_num : Nat.Prime 1409) (by decide) (by decide) (get (by norm_num : Nat.Prime 1409) (by decide) (k:=32) he (by decide +kernel))
  have h6 : e%128 ≠ 64 := by
    intro he
    exact ban 641 (by norm_num : Nat.Prime 641) (by decide) (by decide) (get (by norm_num : Nat.Prime 641) (by decide) (k:=64) he (by decide +kernel))
  have h7 : e%256 ≠ 128 := by
    intro he
    have pd := get prime_14379237889 (by decide) (k:=128) he (by decide +kernel)
    have pm : 14379237889∈S := by
      by_contra absent
      exact ban 83 (by norm_num : Nat.Prime 83) (by decide) (by decide)
        (next prime_14379237889 (by decide) pd absent (by norm_num : Nat.Prime 83) (by decide) (by decide))
    exact no (Or.inl ⟨he,pm⟩)
  have h8 : e%512 ≠ 256 := by
    intro he
    have four := EightBridge.four_from_pair (k:=8) (p:=2478250459649) fm mass (forced he) prime_2478250459649
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table8
    omega
  have h9 : e%1024 ≠ 512 := by
    intro he
    have pd := get (by norm_num : Nat.Prime 70657) (by decide) (k:=512) he (by decide +kernel)
    have pm : 70657∈S := by
      by_contra absent
      exact ban 103 (by norm_num : Nat.Prime 103) (by decide) (by decide)
        (next (by norm_num : Nat.Prime 70657) (by decide) pd absent (by norm_num : Nat.Prime 103) (by decide) (by decide))
    exact no (Or.inr (Or.inl ⟨he,pm⟩))
  have h10 : e%2048 ≠ 1024 := by
    intro he
    have pd := get prime_341114881 (by decide) (k:=1024) he (by decide +kernel)
    by_cases pm : 341114881∈S
    · exact no (Or.inr (Or.inr ⟨he,Or.inl pm⟩))
    have qd := next prime_341114881 (by decide) pd pm prime_170557441 (by decide) (by decide)
    by_cases qm : 170557441∈S
    · exact no (Or.inr (Or.inr ⟨he,Or.inr qm⟩))
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide)
      (next prime_170557441 (by decide) qd qm (by norm_num : Nat.Prime 11) (by decide) (by decide))
  have h11 : e%4096 ≠ 2048 := by
    intro he
    have four := EightBridge.four_from_pair (k:=11) (p:=730882049) fm mass (forced he) prime_730882049
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table11
    omega
  have h12 : e%8192 ≠ 4096 := by
    intro he
    have four := EightBridge.four_from_pair (k:=12) (p:=4513793) fm mass (forced he) (by norm_num : Nat.Prime 4513793)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table12
    omega
  have d1 : 1 ∣ e := one_dvd _
  have d2 : 2 ∣ e := lift_twice (by decide) d1 h0
  have d4 : 4 ∣ e := lift_twice (by decide) d2 h1
  have d8 : 8 ∣ e := lift_twice (by decide) d4 h2
  have d16 : 16 ∣ e := lift_twice (by decide) d8 h3
  have d32 : 32 ∣ e := lift_twice (by decide) d16 h4
  have d64 : 64 ∣ e := lift_twice (by decide) d32 h5
  have d128 : 128 ∣ e := lift_twice (by decide) d64 h6
  have d256 : 256 ∣ e := lift_twice (by decide) d128 h7
  have d512 : 512 ∣ e := lift_twice (by decide) d256 h8
  have d1024 : 1024 ∣ e := lift_twice (by decide) d512 h9
  have d2048 : 2048 ∣ e := lift_twice (by decide) d1024 h10
  have d4096 : 4096 ∣ e := lift_twice (by decide) d2048 h11
  have d8192 : 8192 ∣ e := lift_twice (by decide) d4096 h12
  exact hlo d8192
end EightClasses

namespace EightIntervals
open Finset

theorem interval {S : Finset ℕ} {p y l u : ℕ}
    (py : p≠y) (wp : (65537:ℕ)≠p) (wy : (65537:ℕ)≠y) (s : S={65537,p,y})
    (yp : 5 < y) (pp : 5 < p) (lp : 5 < l) (up : 0 < u)
    (upper : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (lower : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ)))
    (loFail : (2101/2097:ℚ) < (65538/65532)*(((p:ℚ)+1)/(p-5))*
      (((l:ℚ)+1)/(l-5)))
    (hiFail : (1+5/(65537:ℚ))*(1+5/(p:ℚ))*(1+5/(u:ℚ)) ≤ 5001/5000) :
    l < y ∧ y < u := by
  have card : S.card = 3 := by rw [s]; simp [wp,wy,py]
  rw [card,s,prod_insert (by simp [wp,wy]),prod_pair py] at upper
  rw [s,prod_insert (by simp [wp,wy]),prod_pair py] at lower
  norm_num only [Nat.cast_ofNat] at upper lower
  have yp' : (5:ℚ)<y := by exact_mod_cast yp
  have pp' : (5:ℚ)<p := by exact_mod_cast pp
  have lp' : (5:ℚ)<l := by exact_mod_cast lp
  have up' : (0:ℚ)<u := by exact_mod_cast up
  have mult : 0 ≤ (65538/65532:ℚ)*(((p:ℚ)+1)/(p-5)) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  constructor
  · by_contra! le
    have le' : (y:ℚ)≤l := by exact_mod_cast le
    have mono : ((l:ℚ)+1)/(l-5) ≤ ((y:ℚ)+1)/(y-5) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have bad := mul_le_mul_of_nonneg_left mono mult
    norm_num at upper
    have rew (x : ℚ) : x-2-3=x-5 := by ring
    simp only [rew] at upper
    linarith only [upper,loFail,bad,show (65538/65532:ℚ)*(((p:ℚ)+1)/(p-5))*(((y:ℚ)+1)/(y-5)) =
      (65538/65532:ℚ)*((((p:ℚ)+1)/(p-5))*(((y:ℚ)+1)/(y-5))) by ring]
  · by_contra! le
    have le' : (u:ℚ)≤y := by exact_mod_cast le
    have mono := add_le_add_left (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) up' le') 1
    have bad := mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ (1+5/(65537:ℚ))*(1+5/(p:ℚ)))
    linarith only [lower,hiFail,bad,show (1+5/(65537:ℚ))*(1+5/(p:ℚ))*(1+5/(y:ℚ)) =
      (1+5/(65537:ℚ))*((1+5/(p:ℚ))*(1+5/(y:ℚ))) by ring]
end EightIntervals

namespace EightPowers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {b e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ b^k+1) :
    r ∣ b^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow (b^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd



set_option maxHeartbeats 1200000 in
theorem multiplicity {n r y : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (rm : r∈S) (same : S={65537,r,y}) (bound : y ≤ 94465)
    (ban : ∀ q : ℕ,q.Prime → q<2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q∣n)
    (sat3 : ∀ p : ℕ,p.Prime → p∣n → p≠5 → ¬3∣p^n.factorization p+1)
    (which : r=14379237889 ∨ r=70657 ∨ r=341114881 ∨ r=170557441) :
    16∣n.factorization r ∧ (r=70657 → 32∣n.factorization r) ∧
    (r=170557441 → 64∣n.factorization r) := by
  obtain ⟨rp,r2,rs⟩ := (hS _).mp rm
  have rd := (dvd_pow_self r (by decide : 2≠0)).trans rs
  have rc := comp hn rp rd
  have get {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (he : n.factorization r%(2*k)=k) (d : q∣r^k+1) : q∣n :=
    liftPrime pr h2 ((seed he d).trans rc)
  have kill {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (hq : q<2100) (bad : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))
      (d : q∣r^k+1) : n.factorization r%(2*k)≠k :=
    fun he => ban q pr hq bad (get pr h2 he d)
  have repeatMem {q : ℕ} (pr : q.Prime) (h2 : q≠2) (h5 : q≠5) (res : q%3=2) (div : q∣n) : q∈S := by
    by_contra no
    have sq : ¬q^2∣n := fun d => no ((hS _).mpr ⟨pr,h2,d⟩)
    have hd := sat3 q pr div h5
    rw [simple hn pr div sq,pow_one] at hd
    apply hd
    omega
  rcases which with rfl|rfl|rfl|rfl
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 613) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 103) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 1861) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 := kill (k:=16) (by norm_num : Nat.Prime 577) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 : n.factorization 341114881%2≠1 := by
      intro he
      have dp := get (k:=1) prime_170557441 (by decide) he (by decide)
      have ns : 170557441∉S := by rw [same]; simp only [mem_insert,mem_singleton];omega
      have sq : ¬170557441^2∣n := fun d => ns ((hS _).mpr ⟨prime_170557441,by decide,d⟩)
      have cc := comp hn prime_170557441 dp
      rw [simple hn prime_170557441 dp sq,pow_one] at cc
      exact ban 11 (by decide) (by decide) (by decide) (liftPrime (by decide) (by decide)
        ((by decide : 11∣170557441+1).trans cc))
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 337) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 1889) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 : n.factorization 170557441%4≠2 := by
      intro he
      have pr : Nat.Prime 10168877 := by norm_num
      have m := repeatMem pr (by decide) (by decide) (by decide)
        (get pr (by decide) (k:=2) he (by decide))
      rw [same] at m
      simp only [mem_insert,mem_singleton] at m
      omega
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 73) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 : n.factorization 170557441%32≠16 := by
      intro he
      have pr : Nat.Prime 20129 := by norm_num
      have pm := repeatMem pr (by decide) (by decide) (by decide)
        (get pr (by decide) (k:=16) he (by decide +kernel))
      rw [same] at pm
      simp only [mem_insert,mem_singleton] at pm
      have ye : y=20129 := by omega
      have unique (q : ℕ) (qp : q.Prime) (q2 : q≠2) (qr : q%3=2)
          (qd : q∣170557441^16+1) : q=20129 := by
        have q5 : q≠5 := by rintro rfl; exact (by decide +kernel : ¬5∣170557441^16+1) qd
        have qm := repeatMem qp q2 q5 qr (get qp q2 (k:=16) he qd)
        rw [same,ye] at qm
        simp only [mem_insert,mem_singleton] at qm
        rcases qm with rfl|rfl|eq
        · exact False.elim ((by decide +kernel : ¬65537∣170557441^16+1) qd)
        · norm_num at qr
        · exact eq
      have sq := EightEvenComponent.square_required (z:=170557441) (j:=16) (w:=20129)
        (by decide) (by decide) pr (by decide) (by decide) (by decide +kernel) unique
      exact (by decide +kernel : ¬20129^2∣170557441^16+1) sq
    have h5 := kill (k:=32) (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
end EightPowers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n) →
    4 ≤ S.card → S.card ≤ 44 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n) →
    S.card=3 →
    (∃ r y : ℕ, S={65537,r,y} ∧ y≠65537 ∧ y≠r ∧
      ((n.factorization 65537%256=128 ∧ r=14379237889 ∧ 3310≤y ∧ y≤40421) ∨
       (n.factorization 65537%1024=512 ∧ r=70657 ∧ 3472≤y ∧ y≤94465) ∨
       (n.factorization 65537%2048=1024 ∧ r=341114881 ∧ 3310≤y ∧ y≤40425) ∨
       (n.factorization 65537%2048=1024 ∧ r=170557441 ∧ 3310≤y ∧ y≤40430)) ∧
      16∣n.factorization r ∧ (r=70657 → 32∣n.factorization r) ∧
      (r=170557441 → 64∣n.factorization r)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed
  by_cases big : 4 ≤ S.card
  · have cap := EightSupport.size (fun z m => (hl z m).2) hw hy
    exact (hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed big cap).trans (le_max_left _ _)
  have card : S.card=3 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge big)) hthree
  have fm : 65537∈S := (hS _).mpr ⟨by norm_num,by decide,hF⟩
  have fp : Nat.Prime 65537 := by norm_num
  have fd := (dvd_pow_self 65537 (by decide : 2≠0)).trans hF
  have mem {p : ℕ} (pr : p.Prime) (pd : p∣n) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩
  have small {p : ℕ} (pr : p.Prime) (h2 : p≠2) (lt : p<128) : ¬p^2∣n := by
    intro d
    exact (not_le_of_gt lt) (hl _ ((hS _).mpr ⟨pr,h2,d⟩)).1
  have s3 := small (by decide : Nat.Prime 3) (by decide) (by decide)
  have s5 := small (by decide : Nat.Prime 5) (by decide) (by decide)
  have e5 := simple hn (by decide) h5 s5
  have e19 := simple hn (by decide) h19 (small (by decide) (by decide) (by decide))
  have sat3 (p : ℕ) (pp : p.Prime) (hd : p∣n) (ne : p≠5) : ¬3∣p^n.factorization p+1 :=
    collision hn (mem pp hd) (mem (by decide) h5) ne e5 (by decide) (by decide) s3 (by decide)
  have sat5 := collision hn (mem fp fd) (mem (by decide) h19) (by decide) e19
    (by decide : Nat.Prime 5) (by decide) s5 (by decide)
  have ban (q : ℕ) (qp : q.Prime) (u : q<2100)
      (bad : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) :
      ¬q∣n := fun d => bad (hlist _ qp d u)
  have c := EightClasses.classify hn hS fm card hy hlo ban sat3 sat5
  refine (hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed card ?_).trans (le_max_right A B)
  rcases c with ⟨e,m⟩|⟨e,m⟩|⟨e,m|m⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40422) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40421 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨14379237889,y,eqn,yw,yr,Or.inl (⟨e,rfl,bounds.1,hi⟩),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3471) (u:=94466) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤94465 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨70657,y,eqn,yw,yr,Or.inr (Or.inl (⟨e,rfl,bounds.1,hi⟩)),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40426) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40425 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨341114881,y,eqn,yw,yr,Or.inr (Or.inr (Or.inl (⟨e,rfl,bounds.1,hi⟩))),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40431) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40430 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨170557441,y,eqn,yw,yr,Or.inr (Or.inr (Or.inr (⟨e,rfl,bounds.1,hi⟩))),pows⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2
