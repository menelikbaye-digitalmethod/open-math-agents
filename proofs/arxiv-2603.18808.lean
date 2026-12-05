import OMAStatements.S_arxiv_2603_18808

open scoped ContDiff

namespace OMA.S_arxiv_2603_18808

private def a (p : Base) : Form ℝ := ![(1+p 0)^2,0,0,0,0,1]
private def b (_ : Base) : Form ℝ := ![0,1,0,0,-1,0]

private theorem curv (p : Base) (hp : -1 < p 0) :
    closedAt a p ∧ closedAt b p ∧ fatAt (a p) (b p) := by
  constructor
  · simp [show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (0:Fin 4) ≠ 1 by decide, closedAt, partialD, a, Pi.single_apply, Matrix.cons_val]
  constructor
  · simp [show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (0:Fin 4) ≠ 1 by decide, closedAt, partialD, b, Pi.single_apply, Matrix.cons_val]
  · intro h k hnk
    simp [a,b,pf,Matrix.cons_val]
    intro he
    have pp : 0 < (1+p 0)^2 := sq_pos_of_pos (by linarith)
    rcases hnk with hne | hne
    · nlinarith [mul_pos (sq_pos_of_ne_zero hne) pp, sq_nonneg k]
    · nlinarith [mul_nonneg (sq_nonneg h) pp.le, sq_pos_of_ne_zero hne]

private theorem root_near (p : Base) (hp : -1 < p 0) :
    root (a p) (b p) = Complex.I * ((1+p 0 : ℝ) : ℂ) := by
  unfold root
  have ha : pf (a p) = (1+p 0)^2 := by simp [pf,a,Matrix.cons_val]
  have hb : pf (b p) = 1 := by change (0:ℝ)*0-1*(-1)+0*0=1; norm_num
  have hab : pf (a p+b p) = (1+p 0)^2 + 1 := by
    change ((1+p 0)^2+0)*(1+0)-(0+1)*(0+(-1))+(0+0)*(0+0) = _
    ring
  rw [ha,hb,hab]
  simp only [add_sub_cancel_left, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one]
  rw [show 4*(1+p 0)^2 = (2*(1+p 0))^2 by ring, Real.sqrt_sq (by linarith)]
  push_cast; ring

end OMA.S_arxiv_2603_18808

open OMA.S_arxiv_2603_18808 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_18808.main) := by
  intro h
  let U : Set Base := {p | -1 < p 0}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hz : (0 : Base) ∈ U := by norm_num [U]
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_pi.mpr
    intro j; fin_cases j <;> dsimp [a] <;> fun_prop
  have hb : ContDiff ℝ ∞ b := contDiff_const
  obtain ⟨V,_,hv,_,hV⟩ := h U 0 a b ho hz ha.contDiffOn hb.contDiffOn (fun p hp => curv p hp)
  have hbad := (hV 0 hv).2.2.1
  let τ := fun p => root (a p) (b p)
  have dval (i : Fin 4) :
      partialD τ 0 i = Complex.I * (((Pi.single i (1 : ℝ) : Base) (0 : Fin 4) : ℝ) : ℂ) := by
    unfold partialD
    have H : (fun t : ℝ => τ ((0 : Base)+t • Pi.single i 1)) =ᶠ[nhds 0]
        (fun t : ℝ => Complex.I*(1+(t:ℂ)*(((Pi.single i (1:ℝ) : Base) (0 : Fin 4) : ℝ) : ℂ))) := by
      have hc : Continuous (fun t : ℝ => (0 : Base) + t • Pi.single i 1) := by fun_prop
      have e := (ho.preimage hc).mem_nhds (x := (0 : ℝ)) (by simpa using hz)
      filter_upwards [e] with t ht
      rw [show τ ((0:Base)+t • Pi.single i 1) = _ from root_near _ ht]
      push_cast; simp
    rw [H.deriv_eq]
    let c : ℂ := ((Pi.single i (1 : ℝ) : Base) (0 : Fin 4) : ℝ)
    have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hv := ((hc.mul_const c).const_add (1 : ℂ)).const_mul Complex.I
    simpa [c] using hv.deriv
  change partialD τ 0 0 * ((1:ℂ) + τ 0 * 0) - partialD τ 0 2 * ((0:ℂ) + τ 0 * 0) +
    partialD τ 0 3 * ((0:ℂ) + τ 0 * 1) = 0 at hbad
  have h0 : partialD τ 0 0 = Complex.I := by simpa [Pi.single_apply] using dval 0
  have h3 : partialD τ 0 3 = 0 := by
    simpa [Pi.single_apply, show (0:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide] using dval 3
  simpa [h0,h3] using hbad
