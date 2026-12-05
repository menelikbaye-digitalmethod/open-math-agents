import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
This proves the equality case left by @arssshi in reduction #95370.
Its proper-multiple lemma starts above U. At the boundary q=U-1,
the offset from U-2 keeps track of the possible binary terminals.

For U=2^L, track an increasing chain of odd primes in the form (U-2)b+d.
A successor kb,kd-1 keeps 1≤d≤b. A terminal in either binary factor
would have sd=1 or sd=5, where s is the complementary factor.
The first alternative requires a full chain of doublings, while the
second requires a small multiplier with an impossible 2-adic valuation.
-/

namespace MersenneShift
open Finset

private lemma composite {p r : ℕ} (one : 1 < p) (lt : p < r) (dv : p ∣ r) :
    ¬ r.Prime := by
  intro hr
  rcases (Nat.dvd_prime hr).mp dv with h|h <;> omega

private lemma periodic {V L m d t a j : ℕ} (hv : V+2=2^L) (hl : L=d*t+a)
    (period : (2:ZMod m)^d=1) (hit : ((2:ZMod m)^a-2)*2^j+1=0) :
    m ∣ V*2^j+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have eq := congrArg (fun x : ℕ => (x:ZMod m)) hv
  push_cast at eq ⊢
  rw [hl,pow_add,pow_mul,period,one_pow,one_mul] at eq
  have v : (V:ZMod m)=2^a-2 := by linear_combination eq
  rwa [v]

/-- No full doubling chain of this length consists of primes. -/
theorem missing_doubling {L V : ℕ} (hL : 11 ≤ L) (v : V+2=2^L) :
    ¬ ∀ j ≤ L-1, (V*2^j+1).Prime := by
  intro chain
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have big : 2000 ≤ V := by norm_num at hpow; omega
  by_cases h2 : L%2=0
  · have f := periodic (V:=V) (m:=3) (j:=0) v (show L=2*(L/2)+0 by omega) (by decide) (by decide)
    exact composite (by decide : 1<3) (by simp; omega) f (chain 0 (by omega))
  by_cases h3 : L%3=0
  · have f := periodic (V:=V) (m:=7) (j:=0) v (show L=3*(L/3)+0 by omega) (by decide) (by decide)
    exact composite (by decide : 1<7) (by simp; omega) f (chain 0 (by omega))
  by_cases h4 : L%4=3
  · have f := periodic (V:=V) (m:=5) (j:=2) v (show L=4*(L/4)+3 by omega) (by decide) (by decide)
    exact composite (by decide : 1<5) (by norm_num; omega) f (chain 2 (by omega))
  by_cases h12 : L%12=5
  · have f := periodic (V:=V) (m:=13) (j:=4) v (show L=12*(L/12)+5 by omega) (by decide) (by decide)
    exact composite (by decide : 1<13) (by norm_num; omega) f (chain 4 (by omega))
  let d := (L-4)/3
  have len : L=d*3+4 := by dsimp [d]; omega
  let t := 2^d
  have pt : 0<t := by dsimp [t]; positivity
  have ev : V+2=16*t^3 := by rw [v,len,pow_add,pow_mul]; dsimp [t]; ring
  have sq : 2^(2*d)=t^2 := by rw [Nat.mul_comm 2 d,pow_mul]
  have fac : 2*t+1 ∣ V*t^2+1 := by
    have ev' : (V:ℤ)+2=16*(t:ℤ)^3 := by exact_mod_cast ev
    have hf : (2*(t:ℤ)+1) ∣ (V:ℤ)*(t:ℤ)^2+1 := by
      refine ⟨8*(t:ℤ)^4-4*(t:ℤ)^3+2*(t:ℤ)^2-2*(t:ℤ)+1,?_⟩
      linear_combination (t:ℤ)^2*ev'
    exact_mod_cast hf
  have lt : 2*t+1 < V*t^2+1 := by
    have h1 := Nat.mul_lt_mul_of_pos_right (show 2<V by omega) pt
    have h2 := Nat.mul_le_mul_left V (show t ≤ t^2 by nlinarith)
    omega
  have hp := chain (2*d) (by omega)
  rw [sq] at hp
  exact composite (by omega) lt fac hp

private def Trace (V r : ℕ) : Prop :=
  ∃ b d : ℕ, 0<d ∧ d≤b ∧ r=V*b+d ∧
    (b=1 ∨ (2∣b ∧ (4∣b ∨ d+1=b))) ∧
    (d=1 → ∃ j : ℕ, b=2^j ∧ ∀ i≤j, (V*2^i+1).Prime)

private lemma start {V : ℕ} (h : (V+1).Prime) : Trace V (V+1) := by
  refine ⟨1,1,by decide,le_rfl,by simp,Or.inl rfl,?_⟩
  intro _
  refine ⟨0,rfl,?_⟩
  intro i hi
  have e : i=0 := by omega
  simpa [e] using h

private lemma step {V r p k : ℕ} (old : Trace V r) (hp : p.Prime)
    (ke : 2∣k) (k2 : 2≤k) (edge : p+1=k*r) : Trace V p := by
  obtain ⟨b,d,pos,db,er,shape,pure⟩ := old
  have kd : k ≤ k*d := by simpa using Nat.mul_le_mul_left k pos
  have inc : k*d ≤ k*b := Nat.mul_le_mul_left _ db
  have neweq : p=V*(k*b)+(k*d-1) := by
    have h : p+1=V*(k*b)+k*d := by rw [edge,er]; ring
    omega
  refine ⟨k*b,k*d-1,by omega,by omega,neweq,Or.inr ⟨dvd_mul_of_dvd_left ke _,?_⟩,?_⟩
  · rcases shape with h|⟨eb,_⟩
    · right
      obtain rfl : b=1 := h
      obtain rfl : d=1 := by omega
      simp; omega
    · exact Or.inl (show 2*2 ∣ k*b from Nat.mul_dvd_mul ke eb)
  · intro hd
    obtain rfl : k=2 := by omega
    obtain rfl : d=1 := by omega
    obtain ⟨j,hb,hj⟩ := pure rfl
    refine ⟨j+1,by rw [hb,pow_succ,Nat.mul_comm],?_⟩
    intro i hi
    rcases Nat.lt_or_ge i (j+1) with lt|ge
    · exact hj i (by omega)
    · obtain rfl : i=j+1 := by omega
      convert hp using 1
      rw [neweq,hb,pow_succ]
      ring

/-- Taking the quotient and remainder at V identifies both terminal parameters. -/
private lemma quotient {V J c b d r s : ℕ} (pos : 0<V) (jv : J<V) (cv : c<V)
    (db : d≤b) (er : r=V*b+d) (source : V*J+c=r*s) : b*s=J ∧ d*s=c := by
  have hx : V*J+c=V*(b*s)+d*s := by rw [source,er]; ring
  have bs : b*s ≤ J := by
    by_contra! bad
    have h := Nat.mul_le_mul_left V (show J+1 ≤ b*s by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have ds := Nat.mul_le_mul_right s db
  have rem := congrArg (fun n : ℕ => n%V) hx
  have eq : d*s=c := by
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt cv, Nat.mod_eq_of_lt (show d*s<V by omega)] using rem.symm
  refine ⟨Nat.eq_of_mul_eq_mul_left pos ?_,eq⟩
  omega

private lemma exclude_seeds {L V r t : ℕ} (hL : 11≤L) (hv : V+2=2^L)
    (ht : t=2^(L-1)) (vt : V+2=2*t) (tr : Trace V r) :
    ¬r ∣ V*t+1 ∧ ¬r ∣ V*(t+2)+5 := by
  have ht0 := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤L-1 by omega)
  have large : 1000≤t := by norm_num at ht0; omega
  obtain ⟨b,d,dp,db,er,shape,pure⟩ := tr
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨bs,ds⟩ := quotient (by omega : 0<V) (by omega : t<V) (by omega : 1<V) db er hs
    have d1 : d=1 := Nat.dvd_one.mp ⟨s,ds.symm⟩
    have s1 : s=1 := by simpa [d1] using ds
    obtain ⟨j,hj,hp⟩ := pure d1
    have e : 2^j=2^(L-1) := by simpa [s1,hj,ht] using bs
    have e' : j=L-1 := Nat.pow_right_injective (by decide : 2≤2) e
    exact missing_doubling hL hv (e' ▸ hp)
  · rintro ⟨s,hs⟩
    obtain ⟨bs,ds⟩ := quotient (by omega : 0<V) (by omega : t+2<V) (by omega : 5<V) db er hs
    have sd : s∣5 := ⟨d,by rw [←ds]; ring⟩
    have dd : d∣5 := ⟨s,ds.symm⟩
    have hs5 := Nat.le_of_dvd (by decide : 0<5) sd
    have hd5 := Nat.le_of_dvd (by decide : 0<5) dd
    have four : 4∣t := by
      refine ⟨2^(L-3),?_⟩
      rw [ht,show L-1=2+(L-3) by omega,pow_add]
      norm_num
    have nb : ¬4∣b := by
      intro hb
      have := dvd_mul_of_dvd_left hb s
      rw [bs] at this
      omega
    have ble : b ≤ 6 := by rcases shape with h|⟨_,h|h⟩ <;> omega
    have := Nat.mul_le_mul ble hs5
    omega

/-- A maximal reachable prime must divide the external factor K. -/
theorem terminal (L K M : ℕ) (P : Finset ℕ) (hL : 11≤L)
    (primes : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : ((2^L*(2^(L-1)-1)+1)*(2^L*(2^(L-1)+1)+1))*K*
      (∏ p∈P, (p+1)) = M*(∏ p∈P,p))
    (root : 2^L-1 ∈ P) : ∃ r∈P, 2^L-1≤r ∧ r∣K := by
  classical
  let V := 2^L-2
  let t := 2^(L-1)
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hL
  have two : 2 ≤ 2^L := by norm_num at hpow; omega
  have hv : V+2=2^L := Nat.sub_add_cancel two
  have vt : V+2=2*t := by
    rw [hv,show L=(L-1)+1 by omega]
    simp [pow_succ,t,Nat.mul_comm]
  have hr0 : 2^L-1=V+1 := by omega
  have ht : 0<t := pow_pos (by decide) _
  have halves :
      (2^L*(2^(L-1)-1)+1)*(2^L*(2^(L-1)+1)+1) = (V*t+1)*(V*(t+2)+5) := by
    change (2^L*(t-1)+1)*(2^L*(t+1)+1) = _
    congr 1
    · have he : t-1+1=t := Nat.sub_add_cancel ht
      rw [← hv]
      nlinarith only [congrArg (fun a : ℕ => (V+2)*a) he,vt]
    · rw [← hv]
      nlinarith only [vt]
  let S := P.filter fun r => 2^L-1≤r ∧ Trace V r
  have init : 2^L-1 ∈ S := by
    refine mem_filter.mpr ⟨root,le_rfl,?_⟩
    rw [hr0]
    exact start (hr0 ▸ (primes _ root).1)
  let r := S.max' ⟨_,init⟩
  have hr := mem_filter.mp (S.max'_mem ⟨_,init⟩)
  change r∈P ∧ 2^L-1≤r ∧ Trace V r at hr
  obtain ⟨rp,r2⟩ := primes r hr.1
  have src : r ∣ M*(∏ p∈P,p) := (dvd_prod_of_mem (fun p : ℕ => p) hr.1).mul_left _
  rw [←balance,halves] at src
  rcases rp.dvd_mul.mp src with left | shifted
  · rcases rp.dvd_mul.mp left with binary|ext
    · obtain ⟨na,nb⟩ := exclude_seeds hL hv rfl vt hr.2.2
      exact False.elim ((rp.dvd_mul.mp binary).elim na nb)
    · exact ⟨r,hr.1,hr.2.1,ext⟩
  · obtain ⟨p,hp,edge⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp shifted
    obtain ⟨pp,p2⟩ := primes p hp
    have pe : 2∣p+1 := by
      obtain ⟨u,hu⟩ := pp.odd_of_ne_two p2
      exact ⟨u+1,by omega⟩
    obtain ⟨k,hk⟩ := edge
    rw [hk] at pe
    have ke : 2∣k := (Nat.prime_two.dvd_mul.mp pe).resolve_left (fun d =>
      r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp d).symm)
    have k2 : 2≤k := by
      have kn : k≠0 := by intro e; simp [e] at hk
      omega
    have kr : 2*r ≤ k*r := Nat.mul_le_mul_right r k2
    have edge' : p+1=k*r := by rw [hk,Nat.mul_comm]
    have up : r<p := by have := rp.two_le; omega
    have mem : p∈S := mem_filter.mpr ⟨hp,hr.2.1.trans up.le,step hr.2.2 pp ke k2 edge'⟩
    exact False.elim ((not_le_of_gt up) (Finset.le_max' _ _ mem))

end MersenneShift

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := MersenneShift.terminal
