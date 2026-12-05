import OMAReductions.R_mo_94765_R1_H2_R1

namespace FullDecimalCarry
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_block ds_complement ds_small ds_split)

/-- Cancel terminal zeros without changing the fraction represented by a multiplier. -/
lemma trim (k u : ℕ) (pos : 0 < u) (bound : u < 10^k) :
    ∃ w v : ℕ, 0 < v ∧ v < 10^w ∧ w ≤ k ∧ v%10 ≠ 0 ∧ v*10^k=u*10^w := by
  induction k generalizing u with
  | zero => simp at bound;omega
  | succ k ih =>
    by_cases hz : u%10=0
    · have hu : 10*(u/10)=u := by omega
      have hquot : u/10 < 10^k := by rw [pow_succ] at bound;omega
      obtain ⟨w,v,hv,hw,hk,last,e⟩ := ih (u/10) (by omega) hquot
      refine ⟨w,v,hv,hw,by omega,last,?_⟩
      rw [pow_succ,←Nat.mul_assoc,e]
      calc _ = (10*(u/10))*10^w := by ring
           _ = _ := by rw [hu]
    · exact ⟨k+1,u,pos,bound,le_rfl,hz,rfl⟩

lemma nonzero_complements {w x : ℕ} (hx : x < 10^w) (hd : x%10 ≠ 0) :
    digitSum x+digitSum (10^w-x)=9*w+1 := by
  have pos : 0 < x := by omega
  have e := ds_complement w (x-1) (by omega)
  have a := ds_split x
  have b := ds_split (x-1)
  rw [show (x-1)/10=x/10 by omega] at b
  rw [show 10^w-1-(x-1)=10^w-x by omega] at e
  omega

lemma upper {k b h : ℕ} (hk : 0 < k) (hb : 10^k ≤ b) (bl : b < 10^k*10)
    (hh : h ≤ b/10^k) (nc : b%10+b/10^k < 10) :
    digitSum (10^k-1-h)+digitSum (b-10^k+h)+1=digitSum b+9*k := by
  let q := 10^k
  let d := b/q
  let r := b%q
  have qp : 0 < q := by positivity
  have ten : 10 ∣ q := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact dvd_pow_self 10 (Nat.succ_ne_zero _)
  have big : 10 ≤ q := Nat.le_of_dvd qp ten
  have dpos : 0 < d := Nat.div_pos hb qp
  have dl : d < 10 := (Nat.div_lt_iff_lt_mul qp).mpr (by simpa only [Nat.mul_comm] using bl)
  have small : r < q := Nat.mod_lt _ qp
  have eqn : q*d+r=b := Nat.div_add_mod _ _
  have eqn' : q*(d-1)+r=b-q := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero dpos.ne'
    rw [hv,Nat.succ_sub_one]
    rw [hv,Nat.mul_succ] at eqn
    omega
  have hc := ds_complement k h (by change h < q;change h ≤ d at hh;omega)
  rw [ds_small h (by change h ≤ d at hh;omega)] at hc
  have ds1 : digitSum b = d+digitSum r := by
    calc _ = digitSum (q*d+r) := congrArg digitSum eqn.symm
         _ = _ := by rw [ds_block k d r small, ds_small d dl]
  have ds2 : digitSum (b-q) = d-1+digitSum r := by
    calc _ = digitSum (q*(d-1)+r) := congrArg digitSum eqn'.symm
         _ = _ := by rw [ds_block k (d-1) r small,ds_small (d-1) (by omega)]
  have hmod : (b-q)%10=b%10 := by
    obtain ⟨z,hz⟩ := ten
    change q ≤ b at hb
    rw [hz] at hb ⊢
    omega
  have x := ds_split (b-q+h)
  have y := ds_split (b-q)
  change h ≤ d at hh
  change b%10+d < 10 at nc
  rw [show (b-q+h)/10=(b-q)/10 by omega,
      show (b-q+h)%10=(b-q)%10+h by omega] at x
  change digitSum (10^k-1-h)+digitSum (b-q+h)+1=_
  omega

lemma construct {k b : ℕ} (hk : 0 < k) (hb : 10^k ≤ b) (bl : b < 10^k*10)
    (nc : b%10+b/10^k < 10) (cop : b.Coprime 10) :
    ∃ w u v : ℕ, 0 < u ∧ 0 < v ∧ u+v=10^w ∧ 10^w ≤ 10^k ∧
       digitSum (u*b)+digitSum (v*b)=digitSum b+9*(k+w) := by
  let Q := 10^k
  have Qp : 0 < Q := by positivity
  have Q10 : 10 ≤ Q := by exact Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have bp : 0 < b := Qp.trans_le hb
  let m := (Q*Q-1)/b
  have hleft : m*b < Q*Q := by
    have h := Nat.div_mul_le_self (Q*Q-1) b
    have pos : 0 < Q*Q := Nat.mul_pos Qp Qp
    change (Q*Q-1)/b*b < Q*Q
    omega
  have hright : Q*Q ≤ m*b+b := by
    have e := Nat.div_add_mod (Q*Q-1) b
    have r := Nat.mod_lt (Q*Q-1) bp
    change b*m+(Q*Q-1)%b=Q*Q-1 at e
    rw [Nat.mul_comm b m] at e
    omega
  have mp : 0 < m := by
    have le : Q*10 ≤ Q*Q := Nat.mul_le_mul_left Q Q10
    change b < Q*10 at bl
    exact Nat.div_pos (by omega : b ≤ Q*Q-1) bp
  have ml : m < Q := by
    by_contra! hm
    exact hleft.not_ge (Nat.mul_le_mul hm hb)
  obtain ⟨w,u,up,ul,wk,un,scale⟩ := trim k m mp ml
  let W := 10^w
  have wp : 0 < W := by positivity
  have wp' : w ≠ 0 := by intro z;rw [z,pow_zero] at ul;omega
  have ten : 10 ∣ W := dvd_pow_self _ wp'
  let H := m*b/Q
  have Hb : u*b/W=H := by
    change u*Q=m*W at scale
    calc
      u*b/W = ((u*b)*Q)/(W*Q) := (Nat.mul_div_mul_right _ _ Qp).symm
      _ = ((m*b)*W)/(Q*W) := by rw [Nat.mul_comm W Q];congr 1; linear_combination b*scale
      _ = H := Nat.mul_div_mul_right _ _ wp
  have hl : H < Q := (Nat.div_lt_iff_lt_mul Qp).mpr hleft
  have hu : Q ≤ H+1+b/Q := by
    have a := Nat.mod_lt (m*b) Qp
    have c := Nat.mod_lt b Qp
    have d := Nat.div_add_mod (m*b) Q
    have e := Nat.div_add_mod b Q
    change Q*H+_=_ at d
    have lt : Q*Q < Q*(H+1+b/Q+1) := by simp only [Nat.mul_add,Nat.mul_one];omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lt)
  let h := Q-1-H
  have hh : h ≤ b/Q := by dsimp [h];omega
  let r := u*b%W
  have rsmall : r < W := Nat.mod_lt _ wp
  have rd : r%10 ≠ 0 := by
    change (u*b%W)%10 ≠ 0
    rw [Nat.mod_mod_of_dvd _ ten]
    intro er
    exact un (Nat.mod_eq_zero_of_dvd (cop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero er)))
  have rp : 0 < r := Nat.pos_of_ne_zero (fun hr=>rd (by simp [hr]))
  have e1 : W*H+r=u*b := Hb ▸ Nat.div_add_mod (u*b) W
  have Hltb : H < b := hl.trans_le hb
  have e2 : (W-u)*b=W*(b-H-1)+(W-r) := by
    have uW : u ≤ W := ul.le
    have E := Nat.sub_add_cancel uW
    have F := Nat.sub_add_cancel (show H+1 ≤ b by omega)
    have R := Nat.sub_add_cancel rsmall.le
    rw [show b-H-1=b-(H+1) by omega]
    nlinarith only [congrArg (·*b) E,congrArg (W*·) F,e1,R]
  have small2 : W-r < W := by omega
  have top := upper hk hb bl hh nc
  have low := nonzero_complements (w:=w) rsmall rd
  change digitSum (Q-1-h)+digitSum (b-Q+h)+1=_ at top
  have sub_identity (q y : ℕ) (le : y<q) : q-1-(q-1-y)=y := by omega
  have eq1 : Q-1-h=H := sub_identity Q H hl
  have eq2 : b-Q+h=b-H-1 := by
    change b-Q+(Q-1-H)=b-H-1
    change Q ≤ b at hb
    omega
  rw [eq1,eq2] at top
  refine ⟨w,u,W-u,up,by omega,by omega,Nat.pow_le_pow_right (by decide) wk,?_⟩
  rw [←e1,e2,ds_block w H r rsmall,ds_block w (b-H-1) (W-r) small2]
  change digitSum r+digitSum (W-r)=9*w+1 at low
  omega

end FullDecimalCarry

theorem OMA.solution : OMA.R_mo_94765_R1_H2_R1.H1 :=
  fun _ _ hk hb bl _ nc cop => FullDecimalCarry.construct hk hb bl nc cop
