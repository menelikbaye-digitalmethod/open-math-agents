import OMAStatements.S_mo_396527
import Mathlib
open OMA.S_mo_396527 Filter Topology
private theorem clean {k w : ℝ} (hk : 0 < k) (hw : 0 < w) (p : Modes) (h : Tendsto (wave k w p) atTop (𝓝 0)) : p.g=0 ∧ p.c=0 ∧ p.s=0 := by
  have aux (u : ℝ) : p.g=0 ∧ p.c*Real.cos u+p.s*Real.sin u=0 := by
    let X := fun n : ℕ => (1/w)*(u+(n:ℝ)*(2*Real.pi))
    have hX : Tendsto X atTop atTop := by
      apply Tendsto.const_mul_atTop (by positivity : 0 < 1/w)
      apply tendsto_atTop_add_const_left
      simpa [mul_comm] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : 0 < 2*Real.pi)
    let D := fun n => Real.exp (-(k*X n))
    have hd : Tendsto D atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hX.const_mul_atTop hk)
    let C := p.c*Real.cos u+p.s*Real.sin u
    have eqn (n : ℕ) : wave k w p (X n)=p.g*Real.exp (k*X n)+p.d*D n+C := by
      have hx : w*X n=u+(n:ℝ)*(2*Real.pi) := by dsimp [X]; field_simp
      simp [wave,hx,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi,D,C]; ring
    have H := (h.comp hX).mul hd
    have H' : Tendsto (fun n => p.g + (p.d*D n+C)*D n) atTop (𝓝 0) := by
      convert H using 1
      · ext n; change _ = wave k w p (X n)*D n
        rw [eqn]; dsimp [D]; rw [Real.exp_neg]; field_simp; ring
      · simp
    have Q := (((hd.const_mul p.d).add_const C).mul hd).const_add p.g
    have hg : p.g=0 := by simpa using tendsto_nhds_unique Q H'
    have V : Tendsto (fun n => p.d*D n+C) atTop (𝓝 0) := by
      simpa only [Function.comp_def,eqn,hg,zero_mul,zero_add] using h.comp hX
    exact ⟨hg,by simpa [C] using tendsto_nhds_unique ((hd.const_mul p.d).add_const C) V⟩
  exact ⟨(aux 0).1,by simpa using (aux 0).2,by simpa using (aux (Real.pi/2)).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_396527.main := by
  intro a b e ha hb he
  let d := Real.sqrt (b^2+4*a*e)
  have hd : d^2=b^2+4*a*e := Real.sq_sqrt (by nlinarith [mul_pos_of_neg_of_neg ha he, sq_nonneg b])
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdb : -b < d := by nlinarith [mul_pos_of_neg_of_neg ha he, sq_nonneg (d+b)]
  let K := (b-d)/(2*a)
  let W := -(b+d)/(2*a)
  have hK : 0<K := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hW : 0<W := div_pos_of_neg_of_neg (by linarith) (by linarith)
  let k := Real.sqrt K
  let w := Real.sqrt W
  have hk : 0<k := Real.sqrt_pos.2 hK
  have hw : 0<w := Real.sqrt_pos.2 hW
  refine ⟨k,w,hk,hw,?_,?_⟩
  · intro z
    rw [show k^2=K from Real.sq_sqrt hK.le,show w^2=W from Real.sq_sqrt hW.le]; dsimp [K,W]; field_simp [ne_of_lt ha]; linear_combination hd
  · intro L R t hL hR h0 h1 _ _ x
    obtain ⟨lg,lc,ls⟩ := clean hk hw L hL
    obtain ⟨rg,rc,rs⟩ := clean hk hw R hR
    simp [wave,lg,lc,ls,rg,rc,rs] at h0
    simp [j1,lg,ls,rg,rs,h0,ne_of_lt ha] at h1
    have hr := h1.resolve_left (ne_of_gt hk)
    simp [wave,lg,lc,ls,rg,rc,rs,h0,hr]
