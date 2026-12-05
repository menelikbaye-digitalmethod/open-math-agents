import OMAStatements.S_mo_319437
import Mathlib
open OMA.S_mo_319437
variable {K : Type*} [Field K] [CharP K 3]
private theorem two : (2:K) ≠ 0 := by
  intro e
  have e' := CharP.cast_eq_zero K 3
  exact one_ne_zero (by linear_combination e' - e)
private theorem conic (q : Params K) (hd : q.a ≠ q.b) (x : K) :
    q.a^3*(c q+x)^2-q.b^3*(c q+q.w*x)^2+(c q+x)-(c q+q.w*x)-q.a+q.b = x*(A q*x+B q) := by
  have hc : q.a^3-q.b^3 = (q.a-q.b)^3 := by linear_combination (q.a*q.b*(q.a-q.b))*(CharP.cast_eq_zero K 3)
  have e : (q.a^3-q.b^3)*(c q)^2 = q.a-q.b := by
    rw [hc]; unfold c; field_simp [sub_ne_zero.mpr hd]
  unfold A B
  linear_combination e
private theorem yrel (q : Params K) : 2*Y q = q.a^3*(U q)^2+U q-q.a := by
  unfold Y; field_simp [two (K:=K)]
private theorem eqs (q : Params K) (hd : q.a ≠ q.b) (ha : A q ≠ 0) : Model (forward q) := by
  have hl : A q*h q+B q = 0 := by unfold h; field_simp [ha]; ring
  have he := conic q hd (h q)
  rw [hl,mul_zero] at he
  change q.a^3*(U q)^2-q.b^3*(V q)^2+U q-V q-q.a+q.b=0 at he
  constructor
  · change (Y q)^2-(Y q-U q)^2=(q.a*U q)^3-q.a*U q
    linear_combination U q * yrel q
  · change (Y q)^2-(Y q-V q)^2=(q.b*V q)^3-q.b*V q
    linear_combination V q * yrel q + V q * he

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_319437.main := by
  intro K _ _
  constructor
  · refine ⟨⟨1,0,1⟩,?_⟩
    norm_num [good,A,B,c,h,U,V,two (K:=K)]
  constructor
  · intro q hg
    obtain ⟨hd,ha,hh,hu,hv⟩ := hg
    let p := forward q
    have eu : u p = U q := by change Y q-(Y q-U q)=_; abel
    have ev : v p = V q := by change Y q-(Y q-V q)=_; abel
    have ea : alpha p = q.a := by change q.a*U q/u p=_; rw [eu,mul_div_cancel_right₀ _ hu]
    have eb : beta p = q.b := by change q.b*V q/v p=_; rw [ev,mul_div_cancel_right₀ _ hv]
    have ec : gamma p = c q := by unfold gamma c; rw [ea,eb]
    have ex : u p-gamma p = h q := by rw [eu,ec]; unfold U; abel
    have ex' : v p-gamma p = q.w*h q := by rw [ev,ec]; unfold V; abel
    have ei : inverse p = q := by unfold inverse; rw [ea,eb,ex,ex',mul_div_cancel_right₀ _ hh]
    refine ⟨eqs q hd ha,?_,ei⟩
    change u p ≠ 0 ∧ v p ≠ 0 ∧ alpha p ≠ beta p ∧ u p ≠ gamma p ∧ A (inverse p) ≠ 0
    exact ⟨eu ▸ hu, ev ▸ hv,ea ▸ eb ▸ hd,sub_ne_zero.mp (ex ▸ hh),ei ▸ ha⟩
  · intro p hm hp
    obtain ⟨hu,hv,hd,hn,ha⟩ := hp
    let q := inverse p
    let x := u p-c q
    have hx : x ≠ 0 := sub_ne_zero.mpr hn
    have ea : q.a*u p = p.t := div_mul_cancel₀ _ hu
    have eb : q.b*v p = p.s := div_mul_cancel₀ _ hv
    have ew : q.w*x = v p-c q := div_mul_cancel₀ _ hx
    have eu : c q+x = u p := by unfold x; abel
    have ev : c q+q.w*x = v p := by rw [ew]; abel
    have ez : p.y-u p = p.z := by unfold u; abel
    have er : p.y-v p = p.r := by unfold v; abel
    obtain ⟨e1,e2⟩ := hm
    rw [← ez,← ea] at e1
    rw [← er,← eb] at e2
    have hy : 2*p.y=q.a^3*(u p)^2+u p-q.a := by apply mul_left_cancel₀ hu; linear_combination e1
    have hz : 2*p.y=q.b^3*(v p)^2+v p-q.b := by apply mul_left_cancel₀ hv; linear_combination e2
    have he := conic q hd x
    rw [eu,ev] at he
    have hzero : x*(A q*x+B q)=0 := by linear_combination hz-hy-he
    have hl := (mul_eq_zero.mp hzero).resolve_left hx
    have hh : h q = x := by apply (div_eq_iff ha).2; linear_combination -hl
    have hU : U q=u p := by unfold U; rw [hh,eu]
    have hV : V q=v p := by unfold V; rw [hh,ev]
    have hY : Y q=p.y := by apply mul_left_cancel₀ (two (K:=K)); rw [yrel,hU,hy]
    change good q ∧ forward q = p
    refine ⟨⟨hd,ha,hh ▸ hx,hU ▸ hu,hV ▸ hv⟩,?_⟩
    unfold forward
    rw [hY,hU,hV,ea,eb,ez,er]
