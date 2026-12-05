import OMAReductions.R_oeis_a373867_R1

-- Reduction oeis-a373867.R1.H2.R1 of step oeis-a373867.R1.H2
-- Credit: @Oceanswave

namespace PowerGap

private theorem val_add {r x y : ℕ} (hr : r.Prime) (hx : 0<x) (hy : 0<y)
    (h : padicValNat r x<padicValNat r y) : padicValNat r (x+y)=padicValNat r x := by
  have powX := (Nat.pow_dvd_iff_le_padicValNat (k:=padicValNat r x) hr.ne_one hx.ne').2 le_rfl
  have powY := (Nat.pow_dvd_iff_le_padicValNat (k:=padicValNat r x) hr.ne_one hy.ne').2 h.le
  have powY' := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one hy.ne').2 (Nat.succ_le_of_lt h)
  have lower := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (by omega : x+y≠0)).1 (dvd_add powX powY)
  apply le_antisymm _ lower
  by_contra! gt
  have high := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (by omega : x+y≠0)).2 (Nat.succ_le_of_lt gt)
  have bad := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one hx.ne').1 ((Nat.dvd_add_iff_left powY').2 high)
  omega

/-- At unequal valuation orders the smaller one must be a multiple of the
proposed perfect-power exponent. -/
theorem valuation {e o p z r : ℕ} (ep : 0<e) (op : 0<o) (hr : r.Prime)
    (eq : e^o+o^e=z^p) (diff : o*padicValNat r e≠e*padicValNat r o) :
    p ∣ min (o*padicValNat r e) (e*padicValNat r o) := by
  haveI : Fact r.Prime := ⟨hr⟩
  have h : padicValNat r (e^o+o^e)=min (o*padicValNat r e) (e*padicValNat r o) := by
    rcases lt_or_gt_of_ne diff with left|right
    · rw [min_eq_left left.le,val_add hr (pow_pos ep _) (pow_pos op _) (by simpa [padicValNat.pow] using left),padicValNat.pow]
    · rw [min_eq_right right.le,add_comm,val_add hr (pow_pos op _) (pow_pos ep _) (by simpa [padicValNat.pow] using right),padicValNat.pow]
  rw [←h,eq,padicValNat.pow]
  exact dvd_mul_right .. 

private theorem root_unit {G : Type} [CommGroup G] {a z : G} {o p : ℕ} (cop : o.Coprime p)
    (eq : z^p=a^o) : ∃ u : G,u^p=a := by
  let A := o.gcdA p
  let B := o.gcdB p
  have bez : (o:ℤ)*A+(p:ℤ)*B=1 := (Nat.gcd_eq_gcd_ab o p).symm.trans (by rw [cop.gcd_eq_one];rfl)
  refine ⟨z^A*a^B,?_⟩
  rw [mul_pow,←zpow_natCast (z^A),←zpow_natCast (a^B),←zpow_mul,←zpow_mul,
    mul_comm A,mul_comm B,zpow_mul,zpow_natCast,eq,←zpow_natCast a,←zpow_mul,←zpow_add,bez,zpow_one]

/-- Whenever the other summand vanishes modulo m, its coprime partner must
itself be a p-th power modulo m if its exponent is coprime to p. -/
theorem unit_residue {e o p z m : ℕ} (pp : 0<p) (eq : e^o+o^e=z^p)
    (vanish : m ∣ o^e) (unit : e.Coprime m) (cop : o.Coprime p) :
    ∃ u : ZMod m,u^p=(e:ZMod m) := by
  let a := ZMod.unitOfCoprime e unit
  have ea : (a : ZMod m)=(e:ZMod m) := ZMod.coe_unitOfCoprime _ _
  have E := congrArg (fun n : ℕ => (n:ZMod m)) eq
  have zero : ((o^e : ℕ):ZMod m)=0 := (ZMod.natCast_eq_zero_iff ..).2 vanish
  simp only [Nat.cast_add,zero,add_zero,Nat.cast_pow] at E
  have iz : IsUnit ((z : ZMod m)^p) := by rw [←E,←ea]; exact a.isUnit.pow _
  obtain ⟨v,hv⟩ := (isUnit_pow_iff pp.ne').1 iz
  have ev : v^p=a^o := by apply Units.ext;simpa only [Units.val_pow_eq_pow_val,hv,ea] using E.symm
  obtain ⟨u,hu⟩ := root_unit cop ev
  exact ⟨u,by rw [←ea,←hu,Units.val_pow_eq_pow_val]⟩

end PowerGap

namespace LeylandUnitary

private theorem split_powers {X Y e o : ℕ} (odd : Odd X) (cop : X.Coprime Y)
    (mul : X*(4*Y)=e^o) (pos : o≠0) :
    ∃ E D : ℕ, E*D=e ∧ E.Coprime D ∧ Odd D ∧ D^o=X ∧ E^o=4*Y := by
  have two : X.Coprime 2 := Nat.coprime_two_right.mpr odd
  have four : X.Coprime 4 := by simpa using two.pow_right 2
  have co := four.mul_right cop
  obtain ⟨D,hD⟩ := exists_eq_pow_of_mul_eq_pow (a:=X) (b:=4*Y)
    (by change IsUnit (X.gcd (4*Y));rw [co.gcd_eq_one];exact isUnit_one) mul
  obtain ⟨E,hE⟩ := exists_eq_pow_of_mul_eq_pow (a:=4*Y) (b:=X)
    (by change IsUnit ((4*Y).gcd X);rw [co.symm.gcd_eq_one];exact isUnit_one) ((Nat.mul_comm ..).trans mul)
  have prod : E*D=e := Nat.pow_left_injective pos (by change (E*D)^o=e^o;rw [mul_pow,←hE,←hD,mul_comm,mul])
  have cD : D∣X := hD ▸ dvd_pow_self D pos
  have cE : E∣4*Y := hE ▸ dvd_pow_self E pos
  exact ⟨E,D,prod,(co.symm.of_dvd_left cE).of_dvd_right cD,
    (Nat.odd_pow_iff pos).1 (hD ▸ odd),hD.symm,hE.symm⟩

/-- The square equation for coprime inputs forces a coprime factorization
of the even input. Either orientation of the two factors is possible. -/
theorem factors {e o z : ℕ} (he : 1<e) (ho : 1<o) (ev : Even e) (od : Odd o) (cop : e.Coprime o)
    (eq : e^o+o^e=z^2) :
    ∃ E D : ℕ, E*D=e ∧ E.Coprime D ∧ Even E ∧ Odd D ∧
    (E^o+4*o^(e/2)=4*D^o ∨ 4*D^o+4*o^(e/2)=E^o) := by
  let s := o^(e/2)
  have sq : s^2=o^e := by dsimp [s];rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have os : Odd s := od.pow
  have oz : Odd z := by
    have h : Odd (z^2) := eq ▸ (ev.pow_of_ne_zero (by omega : o≠0)).add_odd (od.pow)
    exact (Nat.odd_pow_iff (by decide)).1 h
  obtain ⟨j,hj⟩ := oz
  obtain ⟨k,hk⟩ := os
  have lt : s<z := by
    have h := pow_pos (by omega : 0<e) o
    by_contra! le
    have c := Nat.pow_le_pow_left le 2
    omega
  let A := j-k
  let B := A+s
  have za : z=2*A+s := by dsimp [A];omega
  have mul : A*(4*B)=e^o := by dsimp [B];rw [←sq,za] at eq;nlinarith only [eq]
  have da : A∣e^o := ⟨4*B,mul.symm⟩
  have cs : A.Coprime s := ((cop.pow_left o).pow_right (e/2)).of_dvd_left da
  have cab : A.Coprime B := Nat.coprime_self_add_right.mpr cs
  have different : Odd A ∨ Odd B := by unfold B;rcases Nat.even_or_odd A with h|h;exact Or.inr (h.add_odd (hk ▸ (by exact ⟨k,rfl⟩)));exact Or.inl h
  rcases different with oa|ob
  · obtain ⟨E,D,ed,co,dd,dx,ey⟩ := split_powers oa cab mul (by omega)
    have even : Even E := (Nat.even_pow.mp (show Even (E^o) by rw [ey];exact ⟨2*B,by ring⟩)).1
    exact ⟨E,D,ed,co,even,dd,Or.inr (by change 4*D^o+4*s=E^o;rw [dx,ey];dsimp [B];ring)⟩
  · have rev : B*(4*A)=e^o := by rw [←mul];ring
    obtain ⟨E,D,ed,co,dd,dx,ey⟩ := split_powers ob cab.symm rev (by omega)
    have even : Even E := (Nat.even_pow.mp (show Even (E^o) by rw [ey];exact ⟨2*A,by ring⟩)).1
    exact ⟨E,D,ed,co,even,dd,Or.inl (by change E^o+4*s=4*D^o;rw [dx,ey];dsimp [B];ring)⟩

/-- Conversely the factorization reconstructs the square root. -/
theorem reconstruct {e o E D : ℕ} (ev : Even e) (prod : E*D=e)
    (diff : E^o+4*o^(e/2)=4*D^o ∨ 4*D^o+4*o^(e/2)=E^o) :
    e^o+o^e=(E^o/4+D^o)^2 := by
  let s := o^(e/2)
  have sq : s^2=o^e := by dsimp [s];rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have four : 4∣E^o := by rcases diff with h|h <;> omega
  have cut := Nat.div_mul_cancel four
  rw [←prod,mul_pow,prod,←sq]
  rcases diff with h|h
  · change E^o+4*s=4*D^o at h
    have val : E^o/4+s=D^o := by omega
    conv_lhs => rw [←cut]
    rw [←val];ring
  · change 4*D^o+4*s=E^o at h
    have val : D^o+s=E^o/4 := by omega
    conv_lhs => rw [←cut]
    rw [←val];ring
private theorem geom {y : ℕ} (hy : 6≤y) (j : ℕ) : 2*(j+3)≤y^(j+1) := by
  induction j with
  | zero => simpa using hy
  | succ j h =>
    rw [pow_succ]
    nlinarith only [h, Nat.mul_le_mul h hy]

theorem coarse {o d : ℕ} (ho : 6≤o) (hd : 2*o≤d) : (2*d+1)^o≤o^d := by
  have op : 0<o := by omega
  have min : 2≤d/o := (Nat.le_div_iff_mul_le op).2 hd
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' min
  have ceil := Nat.lt_mul_div_succ d op
  have geo := geom ho j
  have size : 2*d+1≤o^(d/o) := by
    rw [hj,show j+2=j+1+1 by omega,pow_succ]
    have h := Nat.mul_le_mul_right o geo
    rw [hj] at ceil
    nlinarith only [ceil,h]
  have h := Nat.pow_le_pow_left size o
  rw [←pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right op (Nat.div_mul_le_self d o))

private theorem eight_powers {D E o : ℕ} (more : D+1≤E) (ho : 1<o) (coef : 8*D≤o) :
    8*D^o≤E^o := by
  have jump := pow_add_mul_le_add_pow (a:=D) (b:=1) (by omega) (by omega) o
  simp only [Nat.cast_id,mul_one] at jump
  have power : D^(o-1)*D=D^o := by rw [←pow_succ];congr 1;omega
  have eight := Nat.mul_le_mul_right (D^(o-1)) coef
  have cmp := Nat.pow_le_pow_left more o
  nlinarith only [eight,power,jump,cmp,Nat.zero_le (D^o)]

/-- For coprime inputs and even input at least six, the odd input of a
square Leyland sum is strictly less than four times the even input. -/
theorem odd_bound {e o z : ℕ} (he : 6≤e) (ho : 1<o) (ev : Even e) (od : Odd o)
    (cop : e.Coprime o) (eq : e^o+o^e=z^2) : o<4*e := by
  obtain ⟨E,D,ed,_,evenE,oddD,shape⟩ := factors (by omega) ho ev od cop eq
  by_contra! wide
  obtain ⟨j,hj⟩ := od
  have h : 2*e≤j := by omega
  have slow : o^e≤e^j := by rw [hj];exact coarse he h
  let s := o^(e/2)
  have sq : s^2=o^e := by dsimp [s];rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have big : 8<s := by
    have h := Nat.le_self_pow (by omega : e/2≠0) o
    change 8<o^(e/2);omega
  have region (M : ℕ) (Em : E≤M) (Dm : D≤M) (Mp : 0<M) : 8*s<M^o := by
    have base : e≤M^2 := ed ▸ (by simpa [pow_two] using Nat.mul_le_mul Em Dm)
    have c := Nat.pow_le_pow_left base j
    rw [←pow_mul] at c
    have h' := Nat.pow_le_pow_right Mp (show 2*j≤o by omega)
    have lead : s^2≤M^o := sq.le.trans ((slow.trans c).trans h')
    nlinarith only [lead,Nat.mul_lt_mul_of_pos_right big (show 0<s by omega)]
  have ep : 2≤E := by
    obtain ⟨x,hx⟩ := evenE
    by_contra! small
    have zero : E=0 := by omega
    rw [zero,zero_mul] at ed;omega
  rcases le_total E D with low|low
  · have strict := region D low le_rfl (by omega)
    have c := Nat.pow_le_pow_left low o
    change E^o+4*s=4*D^o ∨ 4*D^o+4*s=E^o at shape
    omega
  · have ne : D≠E := fun same=> (Nat.not_even_iff_odd.mpr oddD) (same ▸ evenE)
    have more : D+1≤E := by omega
    have strict := region E le_rfl low (by omega)
    have coef : 8*D≤o := by nlinarith only [wide,ed,Nat.mul_le_mul_right D ep]
    have large := eight_powers more ho coef
    change E^o+4*s=4*D^o ∨ 4*D^o+4*s=E^o at shape
    omega



private theorem growth_step {e x : ℕ} (xp : 0<x) (ex : e≤x) : (x+1)^e ≤ 3*x^e := by
  have pos : (0:ℝ)<x := by exact_mod_cast xp
  have r : (e:ℝ)/x≤1 := (div_le_one pos).2 (by exact_mod_cast ex)
  have ch : 1+(1:ℝ)/x ≤ Real.exp (1/(x:ℝ)) := by linarith [Real.add_one_le_exp (1/(x:ℝ))]
  have v := pow_le_pow_left₀ (by positivity : 0≤1+(1:ℝ)/x) ch e
  rw [←Real.exp_nat_mul,←div_eq_mul_one_div] at v
  have three : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have c := v.trans ((Real.exp_le_exp.mpr r).trans three)
  have id : (x:ℝ)+1=(1+1/(x:ℝ))*x := by field_simp
  exact_mod_cast (show ((x:ℝ)+1)^e≤3*(x:ℝ)^e by rw [id,mul_pow];gcongr)

private theorem growth {e o : ℕ} (big : 192<e) (eo : e<o) : 64*o^e<e^o := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt eo)
  subst o
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    have c := Nat.mul_le_mul_left 64 (growth_step (show 0<e by omega) (le_refl e))
    have p := Nat.mul_lt_mul_of_pos_right big (pow_pos (by omega : 0<e) e)
    rw [pow_succ]
    nlinarith only [c,p]
  | succ j ih =>
    have step := Nat.mul_le_mul_left 64 (growth_step (show 0<e+1+j by omega) (by omega : e≤e+1+j))
    have h := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide : 0<3)
    have m := Nat.mul_le_mul_right (e^(e+1+j)) (show 3≤e by omega)
    rw [show e+1+(j+1)=(e+1+j)+1 by omega,pow_succ e (e+1+j)]
    calc _ ≤ 64*(3*(e+1+j)^e) := step
         _ = 3*(64*(e+1+j)^e) := by ring
         _ < 3*e^(e+1+j) := h
         _ ≤ e^(e+1+j)*e := m.trans_eq (Nat.mul_comm ..)

/-- Above 192, the even input must be the larger one in any coprime square. -/
theorem odd_smaller {e o z : ℕ} (he : 192<e) (ho : 1<o) (ev : Even e) (od : Odd o)
    (cop : e.Coprime o) (eq : e^o+o^e=z^2) : o<e := by
  obtain ⟨E,D,ed,_,evenE,oddD,shape⟩ := factors (by omega) ho ev od cop eq
  by_contra! le
  have eo : e<o := lt_of_le_of_ne le (fun h=>(Nat.not_even_iff_odd.mpr od) (h ▸ ev))
  let s := o^(e/2)
  have sq : s^2=o^e := by dsimp [s];rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have contradiction (M : ℕ) (Em : E≤M) (Dm : D≤M) (small : M^o≤8*s) : False := by
    have base : e≤M^2 := ed ▸ (by simpa [pow_two] using Nat.mul_le_mul Em Dm)
    have bnd := Nat.pow_le_pow_left base o
    rw [pow_right_comm] at bnd
    have upper := bnd.trans (Nat.pow_le_pow_left small 2)
    rw [mul_pow,sq] at upper
    exact (Nat.not_le_of_lt (growth he eo)) (by simpa using upper)
  change E^o+4*s=4*D^o ∨ 4*D^o+4*s=E^o at shape
  rcases le_total E D with low|low
  · have c := Nat.pow_le_pow_left low o
    exact contradiction D low le_rfl (by omega)
  · have ne : D≠E := fun h=>(Nat.not_even_iff_odd.mpr oddD) (h ▸ evenE)
    have more : D+1≤E := by omega
    have bigE : 8≤E := by
      by_contra! bad
      have b := Nat.mul_le_mul (show E≤7 by omega) (show D≤7 by omega)
      omega
    have coef : 8*D≤o := (Nat.mul_le_mul_right D bigE).trans (ed ▸ le)
    have large := eight_powers more ho coef
    exact contradiction E le_rfl low (by omega)
end LeylandUnitary


namespace LeylandUnitary

private theorem odd_factor (o : ℕ) (ho : Odd o) (j : ℕ) :
    ∃ k : ℕ, Odd k ∧ o^(2*j+1)+1=(o+1)*k := by
  have pos : 0<o := by obtain ⟨t,h⟩ := ho;omega
  have ev : Even (o-1) := by obtain ⟨t,h⟩ := ho;exact ⟨t,by omega⟩
  induction j with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨k,hk,eq⟩ := ih
    let z := o^(2*j+1)
    refine ⟨k+(o-1)*z,hk.add_even (ev.mul_right _),?_⟩
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    change z*o^2+1=(o+1)*(k+(o-1)*z)
    change z+1=(o+1)*k at eq
    have sub : o-1+1=o := by omega
    nlinarith only [eq,congrArg (fun v:ℕ=>v*(o+1)*z) sub]

private theorem exceeds {o : ℕ} (h : 5≤o) : o+1<2^(o-2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 5+(j+1)-2=(5+j-2)+1 by omega,pow_succ]
    omega

/-- The unitary factor D cannot be one when the odd input is at least five. -/
theorem odd_factor_nontrivial {e o : ℕ} (ep : 0<e) (ev : Even e) (od : Odd o) (hi : 5≤o)
    (relation : e^o+4*o^(e/2)=4 ∨ 4+4*o^(e/2)=e^o) : False := by
  have sp := pow_pos (by omega : 0<o) (e/2)
  rcases relation with impossible|eq
  · have := pow_pos ep o;omega
  have dv := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) o
  have split : 2^o=4*2^(o-2) := by
    calc 2^o = 2^(o-2+2) := by congr 1;omega
         _ = 4*2^(o-2) := by rw [pow_add];ring
  have lift : 2^(o-2)∣o^(e/2)+1 := by
    rw [split,←eq,show 4+4*o^(e/2)=4*(o^(e/2)+1) by ring] at dv
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp dv
  rcases Nat.even_or_odd (e/2) with even|odd
  · obtain ⟨k,hk⟩ := even
    rw [hk,pow_add] at lift
    have four : 4∣2^(o-2) := pow_dvd_pow 2 (by omega : 2≤o-2)
    have bad := four.trans lift
    obtain ⟨v,hv⟩ := (show Odd (o^k) from od.pow)
    rw [hv] at bad
    ring_nf at bad
    omega
  · obtain ⟨j,hj⟩ := odd
    obtain ⟨k,ok,eqn⟩ := odd_factor o od j
    rw [hj,eqn] at lift
    have cop := (Nat.coprime_two_left.mpr ok).pow_left (o-2)
    have small := Nat.le_of_dvd (by omega : 0<o+1) (cop.dvd_of_dvd_mul_right lift)
    exact (Nat.not_le_of_lt (exceeds hi)) small

private theorem swap_powers {a b : ℕ} (lo : 3≤a) (ab : a≤b) : b^a≤a^b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ab
  induction j with
  | zero => simp
  | succ j ih =>
    have step := growth_step (by omega : 0<a+j) (by omega : a≤a+j)
    have bound := Nat.mul_le_mul lo (ih (by omega))
    rw [show a+(j+1)=(a+j)+1 by omega,pow_succ a (a+j)]
    exact step.trans (bound.trans_eq (Nat.mul_comm ..))

private theorem separation {d o : ℕ} (hd : 3≤d) (dd : Odd d) (od : Odd o) (lt : d<o) :
    4*o^d≤3*d^o := by
  have start {a b : ℕ} (av : 3≤a) (ab : a≤b) (c : 4*b^a≤3*a^b) (j : ℕ) :
      4*(b+j)^a≤3*a^(b+j) := by
    induction j with
    | zero => simpa using c
    | succ j ih =>
      have st := growth_step (by omega : 0<b+j) (by omega : a≤b+j)
      have m := Nat.mul_le_mul_left 4 st
      have k := Nat.mul_le_mul av ih
      rw [show b+(j+1)=(b+j)+1 by omega,pow_succ a (b+j)]
      nlinarith only [m,k]
  by_cases three : d=3
  · subst d
    obtain ⟨v,hv⟩ := od
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5≤o by omega)
    rw [hj]
    exact start (by decide) (by decide) (by decide : 4*5^3≤3*3^5) j
  · obtain ⟨k,hk⟩ := dd
    have d5 : 5≤d := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d+1≤o by omega)
    have s := growth_step (show 0<d by omega) (le_refl d)
    have r := Nat.mul_le_mul_right (d^d) (by omega : 12≤3*d)
    have first : 4*(d+1)^d≤3*d^(d+1) := by rw [pow_succ];nlinarith only [s,r]
    rw [hj];exact start hd (by omega) first j

/-- The even factor two is impossible for any odd factor greater than one. -/
theorem even_factor_nontrivial {d o : ℕ} (hd : 1<d) (ho : 1<o) (dd : Odd d) (od : Odd o)
    (rel : 2^o+4*o^d=4*d^o ∨ 4*d^o+4*o^d=2^o) : False := by
  have d3 : 3≤d := by obtain ⟨k,h⟩ := dd;omega
  have o3 : 3≤o := by obtain ⟨k,h⟩ := od;omega
  have two : 2^o<d^o := Nat.pow_lt_pow_left (by omega) (by omega)
  rcases lt_or_ge d o with lt|ge
  · have h := separation d3 dd od lt
    rcases rel with r|r <;> nlinarith only [r,h,two,Nat.zero_le (o^d)]
  · have h := swap_powers o3 ge
    have p := pow_pos (by decide : 0<2) o
    rcases rel with r|r <;> nlinarith only [r,h,two,p,Nat.zero_le (o^d)]

private theorem single_odd_factor {d o : ℕ} (hd : 1<d) (ho : 1<o) (dd : Odd d) (od : Odd o)
    (rel : (2*d)^o+4*o^d=4 ∨ 4+4*o^d=(2*d)^o) : False := by
  by_cases hi : 5≤o
  · apply odd_factor_nontrivial (e:=2*d) (by omega) ⟨d,by ring⟩ od hi
    simpa using rel
  obtain ⟨j,hj⟩ := od
  have three : o=3 := by omega
  rw [three] at rel
  have pos := pow_pos (show 0<2*d by omega) 3
  have pos' := pow_pos (by decide : 0<3) d
  rcases rel with r|r
  · omega
  · have oddPow : Odd (d^3) := dd.pow
    obtain ⟨k,hk⟩ := dd
    obtain ⟨v,hv,e⟩ := odd_factor 3 (by decide) k
    rw [←hk] at e
    have h : 1+3^d=2*d^3 := by rw [mul_pow] at r; norm_num at r;nlinarith only [r]
    have even : Even (d^3) := ⟨v,by nlinarith only [h,e]⟩
    exact (Nat.not_even_iff_odd.mpr oddPow) even

/-- Twice an odd prime power never supplies the even input of a square Leyland
sum with coprime odd input, for every positive prime-power exponent. -/
theorem twice_prime_power {p k o : ℕ} (hp : p.Prime) (op : Odd p) (hk : 0<k) (ho : 1<o)
    (od : Odd o) (co : (2*p^k).Coprime o) (z : ℕ) : (2*p^k)^o+o^(2*p^k)≠z^2 := by
  intro eq
  let d := p^k
  have dd : Odd d := op.pow
  have hd : 1<d := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨E,D,ed,cop,evenE,_,shape⟩ := factors (by omega : 1<2*d) ho ⟨d,by ring⟩ od co eq
  have rel : E^o+4*o^d=4*D^o ∨ 4*D^o+4*o^d=E^o := by simpa using shape
  obtain ⟨b,hb⟩ := evenE
  have de : b*D=d := by rw [hb,add_mul] at ed;omega
  by_cases one : D=1
  · subst D
    simp only [mul_one] at ed
    rw [ed] at rel
    exact single_odd_factor hd ho dd od (by simpa using rel)
  · have db : b∣p^k := ⟨D,de.symm⟩
    have dD : D∣p^k := ⟨b,de.symm.trans (mul_comm ..)⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).1 db
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).1 dD
    have jp : j≠0 := by rintro rfl;simp_all
    have b1 : b=1 := by
      by_contra off
      have ip : i≠0 := by rintro rfl;simp_all
      have d1 : p∣D := hj ▸ dvd_pow_self p jp
      have d2 : p∣E := by rw [hb];exact dvd_add (hi ▸ dvd_pow_self p ip) (hi ▸ dvd_pow_self p ip)
      exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd d2 d1)
    have E2 : E=2 := by omega
    have Dd : D=d := by simpa [b1] using de
    exact even_factor_nontrivial hd ho dd od (by simpa [E2,Dd] using rel)

end LeylandUnitary

namespace OMA.R_oeis_a373867_R1_H2_R1



/-- If two odd squares differ by a power of two, their roots differ by two. -/
theorem squareDifference {m s z : ℕ} (hs : Odd s) (he : 2 ^ m + s^2 = z^2) :
    z = s+2 ∧ 2^m = 4*(s+1) := by
  have power : 0 < 2^m := by positivity
  have bigger : s < z := by nlinarith
  have factor : (z-s)*(z+s) = 2^m := by
    have h := Nat.sub_add_cancel bigger.le
    nlinarith only [h, he, congrArg (fun n : ℕ => n * (z+s)) h]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z-s ∣ 2^m from ⟨z+s,factor.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z+s ∣ 2^m from ⟨z-s, by rw [mul_comm,factor]⟩)
  obtain ⟨u,hu⟩ := hs
  have hlt : i < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have evenPow {a : ℕ} (h : 2 ≤ a) : 4 ∣ 2^a := by
    exact (show 2^2 ∣ 2^a from pow_dvd_pow 2 h)
  have hi2 : i < 2 := by
    by_contra! h
    have a := evenPow h
    have b := evenPow (h.trans hlt.le)
    omega
  have zi : z = s+2 := by
    interval_cases i
    · simp at hi
      cases j with
      | zero => omega
      | succ j =>
        rw [pow_succ] at hj
        omega
    · simp at hi
      omega
  constructor
  · exact zi
  · nlinarith [he,zi,congrArg (fun w : ℕ => w^2) zi]

private theorem two_growth {y : ℕ} (hy : 5 ≤ y) : 4*(y+1) < 2^y := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- For an odd y > 1 and a power of two x > 1, x^y + y^x is never square. -/
theorem noSquare {t y z : ℕ} (ht : 0 < t) (hy : 1 < y) (odd : Odd y) :
    (2^t)^y + y^(2^t) ≠ z^2 := by
  cases t with
  | zero => omega
  | succ k =>
    intro h
    let s := y^(2^k)
    have he : 2^((k+1)*y) + s^2 = z^2 := by
      simpa only [s,pow_succ 2 k,pow_mul] using h
    obtain ⟨_,diff⟩ := squareDifference (s := s) odd.pow he
    cases k with
    | zero =>
      change 2^(1*y) = 4*(y^1+1) at diff
      simp at diff
      have lt : y < 5 := by
        by_contra! big
        have := two_growth big
        omega
      obtain ⟨u,hu⟩ := odd
      have : y=3 := by omega
      rw [this] at diff
      norm_num at diff
    | succ k =>
      have sq : s%4 = 1 := by
        change (y^(2^(k+1)))%4=1
        rw [pow_succ 2 k,pow_mul]
        apply OMA.R_oeis_a373867_R1.sq_mod4_odd
        exact Nat.odd_iff.mp odd.pow
      have exp : 4 ≤ (k+1+1)*y := by nlinarith
      have hd := (pow_dvd_pow 2 exp : 2^4 ∣ 2^((k+1+1)*y))
      norm_num at hd
      omega


private theorem noFourth {e o z a b : ℕ} (ep : 0<e) (op : 0<o)
    (left : e^o=a^4) (right : o^e=b^4) (eq : e^o+o^e=z^2) : False := by
  have na : a≠0 := by rintro rfl; simp at left;omega
  have nb : b≠0 := by rintro rfl; simp at right;omega
  rw [left,right] at eq
  exact not_fermat_42 (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(z:ℤ))
    (by exact_mod_cast na) (by exact_mod_cast nb) (by exact_mod_cast eq)

private theorem noCubes {e o z a b : ℕ} (ep : 0<e) (op : 0<o)
    (left : e^o=a^3) (right : o^e=b^3) (eq : e^o+o^e=z^3) : False := by
  have na : a≠0 := by rintro rfl; simp at left;omega
  have nb : b≠0 := by rintro rfl; simp at right;omega
  have nz : z≠0 := by rintro rfl; have := pow_pos ep o; simp at eq; omega
  exact fermatLastTheoremThree a b z na nb nz ((left ▸ right ▸ eq))

/-- The even argument of a coprime mixed-parity square is never twice a
prime power, including powers of two. -/
theorem not_twice_prime_power {e o z : ℕ} (ev : Even e) (ho : 1<o) (od : Odd o)
    (co : e.Coprime o) (eq : e^o+o^e=z^2) : ¬ IsPrimePow (e/2) := by
  intro pp
  obtain ⟨p,k,hp,hk,pk⟩ := (isPrimePow_nat_iff _).mp pp
  have size : e=2*p^k := by
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp ev)
    rw [←pk] at h
    omega
  by_cases two : p=2
  · subst p
    have shape : e=2^(k+1) := by rw [size,pow_succ];ring
    exact noSquare (by omega : 0<k+1) ho od (shape ▸ eq)
  · exact LeylandUnitary.twice_prime_power hp (hp.odd_of_ne_two two) hk ho od (size ▸ co) z (size ▸ eq)

/-- Consequently the half of the even input has at least two different prime divisors. -/
theorem two_primes_in_half {e o z : ℕ} (he : 1<e) (ev : Even e) (ho : 1<o) (od : Odd o)
    (co : e.Coprime o) (eq : e^o+o^e=z^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣e/2 ∧ q∣e/2 := by
  have enough : 2≤e/2 := by
    by_contra! tiny
    obtain ⟨k,hk⟩ := ev
    have two : e=2 := by omega
    exact noSquare (t:=1) (by decide) ho od (two ▸ eq)
  obtain ⟨p,pm,q,qm,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le enough).mp
    (not_twice_prime_power ev ho od co eq)
  exact ⟨p,q,Nat.prime_of_mem_primeFactors pm,Nat.prime_of_mem_primeFactors qm,ne,
    Nat.dvd_of_mem_primeFactors pm,Nat.dvd_of_mem_primeFactors qm⟩

/-- The square case remaining after removing all powers of two as even arguments. -/
def H1 : Prop := ∀ e o q z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    q.Prime → Odd q → q ∣ e → ¬o∣e → 1025<o → (IsSquare e → 1025<e) →
    (e≤1025 → 4*e≤o) →
    (e.Coprime o → 1025<e ∧ o<e ∧ ¬IsPrimePow (e/2) ∧ ∃ E D : ℕ, E*D=e ∧ E.Coprime D ∧ Even E ∧ Odd D ∧
      (E^o+4*o^(e/2)=4*D^o ∨ 4*D^o+4*o^(e/2)=E^o)) →
    ¬(∃ a b : ℕ, e^o=a^4 ∧ o^e=b^4) →
    (e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*e < (h+1)*2*o) →
    (∀ r : ℕ, r.Prime → o*padicValNat r e ≠ e*padicValNat r o →
      2 ∣ min (o*padicValNat r e) (e*padicValNat r o)) →
    (∀ m : ℕ, m∣o^e → e.Coprime m → ∃ u : ZMod m,u^2=(e:ZMod m)) → e^o + o^e ≠ z^2

/-- For other perfect powers it suffices to exclude odd prime exponents. -/
def H2 : Prop := ∀ e o p z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    p.Prime → Odd p → (p=3 → ¬∃ a b : ℕ,e^o=a^3 ∧ o^e=b^3) →
    ((∃ a : ℕ,o^e=a^p) → e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*(p-1)*e < (h+1)*p*o) →
    ((∃ a : ℕ,e^o=a^p) → o<4*e ∧ ∀ h : ℕ, 0<h → 4^h≤e → h*(p-1)*o < (h+1)*p*e) →
    (∀ r : ℕ, r.Prime → o*padicValNat r e ≠ e*padicValNat r o →
      p ∣ min (o*padicValNat r e) (e*padicValNat r o)) →
    (∀ m : ℕ, m∣o^e → e.Coprime m → o.Coprime p → ∃ u : ZMod m,u^p=(e:ZMod m)) →
    (∀ m : ℕ, m∣e^o → o.Coprime m → e.Coprime p → ∃ u : ZMod m,u^p=(o:ZMod m)) → e^o + o^e ≠ z^p

/-- A power and the next candidate with the same exponent cannot lie in the
indicated range, including when the exponent does not divide either input. -/
def H3 : Prop := ∀ e o p a z : ℕ, 1<e → 1<o → 2≤p → o^e=a^p → e^o+o^e=z^p →
    e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*(p-1)*e < (h+1)*p*o

/-- The finite square tests for a bounded odd base or a bounded even square
base. H3 makes each resulting input strip unbounded in its other variable. -/
def H4 : Prop := ∀ e o : ℕ, 1<e → 1<o → Even e → Odd o →
    ((o≤1025 ∧ e<4*o) ∨ (IsSquare e ∧ e≤1025 ∧ o<4*e) ∨ (e≤1025 ∧ 1025<o ∧ o<4*e)) → ∀ z : ℕ,e^o+o^e≠z^2

/-- For coprime mixed-parity inputs, a square forces the even input to
be larger. The finite strip is certified by the H4 proof. -/
theorem coprime_order (strip : H4) {e o z : ℕ} (he : 1<e) (ho : 1<o) (ev : Even e)
    (od : Odd o) (co : e.Coprime o) (eq : e^o+o^e=z^2) : o<e := by
  by_cases large : 192<e
  · exact LeylandUnitary.odd_smaller large ho ev od co eq
  by_contra! le
  by_cases six : 6≤e
  · have b := LeylandUnitary.odd_bound six ho ev od co eq
    exact strip e o he ho ev od (Or.inl ⟨by omega,by omega⟩) _ eq
  · have small : e=2 ∨ e=4 := by obtain ⟨k,h⟩ := ev;omega
    rcases small with rfl|rfl
    · exact noSquare (t:=1) (by decide) ho od eq
    · exact noSquare (t:=2) (by decide) ho od eq

namespace LeylandMultiple

private theorem cancel {a b z : ℕ} (ha : 0<a) (h : a^2*b=z^2) : ∃ r : ℕ, b=r^2 := by
  obtain ⟨r,hr⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (show a^2∣z^2 from ⟨b,h.symm⟩)
  rw [hr,mul_pow] at h
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) h⟩

private theorem gap {a d z : ℕ} (hd : 0<d) (small : d≤2*a) (h : d+a^2=z^2) : False := by
  have lt : a<z := by nlinarith
  nlinarith [Nat.pow_le_pow_left (show a+1≤z by omega) 2]

/-- After the ratio bound, only the ratios one, two, and three remain. -/
theorem classify {k y z : ℕ} (hy : 1<y) (hk : 0<k) (ev : Even (k*y))
    (bound : k*y<4*y) (h : (k*y)^y+y^(k*y)=z^2) : y=2 ∧ k=3 := by
  have kl : k<4 := (Nat.mul_lt_mul_right (by omega : 0<y)).mp bound
  -- The candidate quotients are one, two, and three.
  interval_cases k
  · simp only [one_mul] at ev h
    obtain ⟨m,hm⟩ := ev
    have sq : y^y=(y^m)^2 := by rw [←pow_mul,show m*2=y by omega]
    rw [sq] at h
    obtain ⟨r,hr⟩ := cancel (a:=y^m) (b:=2) (by positivity) (by omega : (y^m)^2*2=z^2)
    exact False.elim (gap (a:=1) (d:=1) (by decide) (by decide) (by simpa using hr))
  · rw [mul_pow,pow_mul'] at h
    have fact : y^y*(2^y+y^y)=z^2 := by nlinarith only [h]
    rcases Nat.even_or_odd y with even|odd
    · obtain ⟨m,hm⟩ := even
      have ym : y=2*m := by omega
      have sq (t : ℕ) : t^y=(t^m)^2 := by rw [ym,mul_comm 2 m,pow_mul]
      have factor : ((2*y)^m)^2*((m^m)^2+1)=z^2 := by
        rw [←fact,←sq, mul_pow,←sq m]
        conv_rhs => arg 2;arg 2;arg 1;rw [ym]
        rw [mul_pow];ring
      obtain ⟨r,hr⟩ := cancel (by positivity) factor
      have mp : 0 < m := by omega
      exact False.elim (gap (a:=m^m) (d:=1) (z:=r) (by decide) (by have := pow_pos mp m;omega) (by omega))
    · -- For odd y the two displayed factors are coprime and must both be squares.
      have cp : Nat.Coprime (y^y) (2^y+y^y) := Nat.coprime_add_self_right.mpr
            (((Nat.coprime_two_right.mpr odd).pow_left _).pow_right _)
      have unit {a b : ℕ} (h : a.Coprime b) : IsUnit (gcd a b) := by
        change IsUnit (Nat.gcd a b);rw [h.gcd_eq_one];exact isUnit_one
      obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (unit cp) fact
      obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (unit cp.symm) (show (2^y+y^y)*y^y=z^2 by rw [mul_comm]; exact fact)
      have oa : Odd a := by
        by_contra! na
        have ea : Even a := Nat.not_odd_iff_even.mp na
        have bad : Even (a^2) := by rw [pow_two];exact ea.mul_right a
        exact (Nat.not_even_iff_odd.mpr (odd.pow (n:=y))) (ha ▸ bad)
      rw [ha] at hb
      have diff := (OMA.R_oeis_a373867_R1_H2_R1.squareDifference oa hb).2
      by_cases four : 4≤y
      · have le := Nat.pow_le_pow_left four y
        rw [show 4=2^2 by decide,←pow_mul,Nat.mul_comm 2 y,pow_mul,ha] at le
        nlinarith
      · obtain rfl : y=3 := by obtain ⟨i,hi⟩ := odd;omega
        norm_num at diff
        norm_num at ha
        nlinarith
  · have even : Even y := by
      rcases Nat.even_or_odd y with yes|no
      · exact yes
      · exact False.elim ((Nat.not_even_iff_odd.mpr ((by decide : Odd 3).mul no)) ev)
    obtain ⟨m,hm⟩ := even
    have sq : y^y=(y^m)^2 := by rw [←pow_mul,show m*2=y by omega]
    rw [mul_pow,pow_mul'] at h
    have factor : (y^m)^2*(3^y+(y^y)^2)=z^2 := by rw [←sq];nlinarith only [h]
    obtain ⟨r,hr⟩ := cancel (by positivity) factor
    refine ⟨?_,rfl⟩
    by_contra! ne
    exact gap (by positivity) (by have := Nat.pow_le_pow_left (show 3≤y by omega) y;omega) hr

end LeylandMultiple

/-- Exact classification when the larger input is even and is a multiple of the smaller.
This includes both even-even inputs and mixed-parity inputs. -/
theorem divisible_square (gap : H3) {x y z : ℕ} (hx : 1<x) (hy : 1<y)
    (ev : Even x) (div : y∣x) (eq : x^y+y^x=z^2) : x=6 ∧ y=2 ∧ z=10 := by
  obtain ⟨k,hk⟩ := div
  have hk' : x=k*y := by rw [hk,mul_comm]
  have kp : 0<k := by by_contra! zero;simp [Nat.eq_zero_of_le_zero zero] at hk;omega
  have base : y^x=(y^(x/2))^2 := by
    rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have bound := (gap x y 2 _ _ hx hy (by decide) base eq).1
  obtain ⟨rfl,rfl⟩ := LeylandMultiple.classify hy kp (hk' ▸ ev) (hk' ▸ bound) (hk' ▸ eq)
  norm_num at hk'
  subst x
  norm_num at eq
  exact ⟨rfl,rfl,by nlinarith⟩

theorem oriented (hs : H1) (hp : H2) (gap : H3) (strip : H4) {e o : ℕ} (he : 1 < e)
    (ho : 1 < o) (ev : Even e) (od : Odd o) :
    ¬ OMA.S_oeis_a373867.IsPerfectPower (e^o + o^e) := by
  rintro ⟨_,a,b,hb,hab⟩
  obtain ⟨p,prime,k,hk⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have eq : e^o + o^e = (a^k)^p := by rw [← hab,hk,mul_comm p,pow_mul]
  rcases eq_or_ne p 2 with rfl | ne
  · obtain ⟨t,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd (show e ≠ 0 by omega)
    by_cases one : m = 1
    · rw [one,mul_one] at hm
      have ht : 0 < t := by
        by_contra! h
        simp [show t=0 by omega] at hm
        omega
      rw [hm] at eq
      exact noSquare ht ho od eq
    · obtain ⟨q,pr,div⟩ := Nat.exists_prime_and_dvd one
      have nq : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
      have base : o^e=(o^(e/2))^2 := by
        rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
      obtain ⟨bound,narrow⟩ := gap e o 2 _ _ he ho (by decide) base eq
      by_cases small : o≤1025
      · exact strip e o he ho ev od (Or.inl ⟨small,bound⟩) _ eq
      have nd : ¬o∣e := by
        intro divides
        have value := (divisible_square gap he ho ev divides eq).2.1
        omega
      have squareBase : IsSquare e → 1025<e := by
        rintro ⟨a,ha⟩
        by_contra! low
        have other : e^o=(a^o)^2 := by rw [ha,←pow_two,←pow_mul,←pow_mul,Nat.mul_comm]
        have bound' := (gap o e 2 _ _ ho he (by decide) other (by rwa [add_comm])).1
        exact strip e o he ho ev od (Or.inr (Or.inl ⟨⟨a,ha⟩,low,bound'⟩)) _ eq
      have far (low : e≤1025) : 4*e≤o := by
        by_contra! near
        exact strip e o he ho ev od (Or.inr (Or.inr ⟨low,by omega,near⟩)) _ eq
      have unitary (co : e.Coprime o) : 1025<e ∧ o<e ∧ ¬IsPrimePow (e/2) ∧
          ∃ E D : ℕ, E*D=e ∧ E.Coprime D ∧ Even E ∧ Odd D ∧
            (E^o+4*o^(e/2)=4*D^o ∨ 4*D^o+4*o^(e/2)=E^o) := by
        have qe : q∣e := div.trans (hm ▸ dvd_mul_left m (2^t))
        have six : 6≤e := by
          by_contra! low
          have qle := Nat.le_of_dvd (by omega : 0<e) qe
          interval_cases e <;> interval_cases q <;> norm_num at *
        have bound' := LeylandUnitary.odd_bound six ho ev od co eq
        have large : 1025<e := by by_contra! low;exact (Nat.not_le_of_lt bound') (far low)
        exact ⟨large,LeylandUnitary.odd_smaller (by omega) ho ev od co eq,not_twice_prime_power ev ho od co eq,LeylandUnitary.factors he ho ev od co eq⟩
      have nf : ¬∃ a b : ℕ,e^o=a^4 ∧ o^e=b^4 := by
        rintro ⟨x,y,l,r⟩
        exact noFourth (by omega) (by omega) l r eq
      apply hs e o q _ he ho ev od pr (pr.odd_of_ne_two nq)
        (div.trans (hm ▸ dvd_mul_left m (2^t))) nd (by omega) squareBase far unitary nf ⟨bound,by simpa using narrow⟩ _ _ eq
      · exact fun r hr diff => PowerGap.valuation (by omega) (by omega) hr eq diff
      · exact fun m dvd cop => PowerGap.unit_residue (by decide) eq dvd cop
          (Nat.coprime_two_right.mpr od)
  · have nc : p=3 → ¬∃ a b : ℕ,e^o=a^3 ∧ o^e=b^3 := by
      rintro rfl ⟨x,y,l,r⟩
      exact noCubes (by omega) (by omega) l r eq
    apply hp e o p _ he ho ev od prime (prime.odd_of_ne_two ne) nc _ _ _ _ _ eq
    · rintro ⟨v,hv⟩
      exact gap e o p v _ he ho prime.two_le hv eq
    · rintro ⟨v,hv⟩
      exact gap o e p v _ ho he prime.two_le hv (by rwa [add_comm])
    · exact fun r hr diff => PowerGap.valuation (by omega) (by omega) hr eq diff
    · exact fun m dv cop co => PowerGap.unit_residue prime.pos eq dv cop co
    · exact fun m dv cop co => PowerGap.unit_residue prime.pos (show o^e+e^o=(a^k)^p by rwa [add_comm]) dv cop co

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a373867_R1.H2 := by
  intro hs hp gap strip x y hx hxy parity
  have hy : 1 < y := by omega
  rcases Nat.even_or_odd x with ev | od
  · have oddY : Odd y := Nat.odd_iff.mpr (by have := Nat.even_iff.mp ev; omega)
    exact oriented hs hp gap strip hx hy ev oddY
  · have evenY : Even y := Nat.even_iff.mpr (by have := Nat.odd_iff.mp od; omega)
    simpa only [add_comm] using oriented hs hp gap strip hy hx evenY od

end OMA.R_oeis_a373867_R1_H2_R1
