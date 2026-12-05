import OMAStatements.S_mo_420260

namespace OMA.SaddleStability

open OMA.S_mo_420260 Set Filter
open scoped Topology

private def f (x : ℝ) := x^3 - 3*x
private def bump (e : ℝ) (p : Plane) := -(e * min |p.1+1| 1)

private lemma peaks : StrictPeak f (-1) ∧ StrictPeak (fun t => -f t) 1 := by
  constructor
  · refine ⟨1,by norm_num,fun x hx hr => ?_⟩
    have he : x+1 ≠ 0 := by simpa using (abs_pos.mp hx)
    have h₂ : 0 < (x+1)^2 := sq_pos_of_ne_zero he
    have hh := (abs_lt.mp hr).2
    dsimp [f]; nlinarith [mul_pos h₂ (show 0<2-x by linarith)]
  · refine ⟨1,by norm_num,fun x hx hr => ?_⟩
    have h₂ : 0 < (x-1)^2 := sq_pos_of_ne_zero (abs_pos.mp hx)
    have hh := (abs_lt.mp hr).1
    dsimp [f]; nlinarith [mul_pos h₂ (show 0<x+2 by linarith)]

private lemma df (x : ℝ) : HasDerivAt f (3*(x-1)*(x+1)) x := by
  unfold f
  have h := (hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)
  rw [show 3*(x-1)*(x+1) = 3*x^2-3 by ring]
  simpa [Pi.sub_def] using h

private lemma no_critical (e x y : ℝ) (he : 0<e) (hx : |x+1|<1/2) :
    ¬ HasFDerivAt (𝕜:=ℝ) (Perturbed f bump e) 0 (x,y) := by
  intro h
  let F := fun t : ℝ => Perturbed f bump e (t,y)
  have dz : HasDerivAt F 0 x := by
    simpa [F,Function.comp_def] using
      (h.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x y)).hasDerivAt
  have small : ∀ᶠ t in 𝓝 x, |t+1|<1 :=
    (show Continuous (fun t : ℝ => |t+1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by linarith)
  have base := (df x).add_const (f y)
  have line := ((hasDerivAt_id x).add_const 1).const_mul e
  have xx := (abs_lt.mp hx).2
  by_cases side : 0 ≤ x+1
  · have edge : HasDerivWithinAt F (3*(x-1)*(x+1)-e) (Ici x) x := by
      apply (show HasDerivAt (fun t => f t+f y-e*(t+1)) (3*(x-1)*(x+1)-e) x by
        simpa [Pi.sub_def] using base.sub line).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (self_mem_Ici)
      filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htx
      change x ≤ t at htx
      change f t+f y+ -(e * min |t+1| 1) = _
      rw [min_eq_left ht.le,abs_of_nonneg (show 0≤t+1 by linarith)]; ring
    have d := (dz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
      (edge.derivWithin (uniqueDiffWithinAt_Ici x))
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x-1≤0 by linarith) side]
  · have edge : HasDerivWithinAt F (3*(x-1)*(x+1)+e) (Iic x) x := by
      apply (show HasDerivAt (fun t => f t+f y+e*(t+1)) (3*(x-1)*(x+1)+e) x by
        simpa [Pi.add_def] using base.add line).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (self_mem_Iic)
      filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htx
      change t ≤ x at htx
      change f t+f y+ -(e * min |t+1| 1) = _
      rw [min_eq_left ht.le,abs_of_nonpos (show t+1≤0 by linarith)]; ring
    have d := (dz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (edge.derivWithin (uniqueDiffWithinAt_Iic x))
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x-1≤0 by linarith) (le_of_not_ge side)]

/-- A sufficient condition for persistence. A first-order-flat perturbation which is
constant along the two coordinate lines through the saddle preserves the saddle. -/
theorem saddle_of_axes {f : ℝ → ℝ} {a b : ℝ} {h : Plane → ℝ}
    (ha : StrictPeak f a) (hb : StrictPeak (fun t => -f t) b)
    (da : HasDerivAt f 0 a) (db : HasDerivAt f 0 b) (dh : HasFDerivAt (𝕜:=ℝ) h 0 (a,b))
    (ax : ∀ t, h (t,b) = h (a,b)) (ay : ∀ t, h (a,t) = h (a,b)) :
    Saddle (fun p : Plane => f p.1+f p.2+h p) (a,b) := by
  have d₁ : HasFDerivAt (𝕜:=ℝ) (fun p : Plane => f p.1) 0 (a,b) := by
    simpa [Function.comp_def] using da.hasFDerivAt.comp (a,b) (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(a,b)))
  have d₂ : HasFDerivAt (𝕜:=ℝ) (fun p : Plane => f p.2) 0 (a,b) := by
    simpa [Function.comp_def] using db.hasFDerivAt.comp (a,b) (hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(a,b)))
  refine ⟨by simpa [Pi.add_def] using (d₁.add d₂).add dh,?_,?_⟩
  · intro hm
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hm
    obtain ⟨s,hs,hmin⟩ := hb
    let t := min r s / 2
    have tp : 0<t := by dsimp [t]; positivity
    have tr : t<r := by dsimp [t]; linarith [min_le_left r s]
    have ts : t<s := by dsimp [t]; linarith [min_le_right r s]
    have inside : (a,b+t) ∈ Metric.ball (a,b) r := by
      simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos tp,tr,hr]
    have hv := hball inside
    change f a+f (b+t)+h (a,b+t) ≤ f a+f b+h (a,b) at hv
    rw [ay (b+t)] at hv
    have small := hmin (b+t) (by simpa [abs_of_pos tp] using tp) (by simpa [abs_of_pos tp] using ts)
    linarith
  · intro hm
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hm
    obtain ⟨s,hs,hmax⟩ := ha
    let t := min r s / 2
    have tp : 0<t := by dsimp [t]; positivity
    have tr : t<r := by dsimp [t]; linarith [min_le_left r s]
    have ts : t<s := by dsimp [t]; linarith [min_le_right r s]
    have inside : (a+t,b) ∈ Metric.ball (a,b) r := by
      simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos tp,tr,hr]
    have hv := hball inside
    change f a+f b+h (a,b) ≤ f (a+t)+f b+h (a+t,b) at hv
    rw [ax (a+t)] at hv
    have small := hmax (a+t) (by simpa [abs_of_pos tp] using tp) (by simpa [abs_of_pos tp] using ts)
    linarith

/-- The smooth unperturbed example really does have the asserted saddle. -/
private theorem original_saddle : Saddle (fun p : Plane => f p.1+f p.2) (-1,1) := by
  simpa using saddle_of_axes (h:=fun _ => 0) peaks.1 peaks.2 (by simpa using df (-1))
    (by simpa using df 1) (by simpa using hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) ((-1,1):Plane))
    (fun _ => rfl) (fun _ => rfl)

open OMA.S_mo_420260 in
theorem reject : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro claim
  have hsmall : ∀ d > 0, ∃ η > 0, ∀ e : ℝ, 0 < |e| → |e| < η → ∀ p, |bump e p| < d := by
    intro d hd
    refine ⟨d,hd,fun e _ he p => ?_⟩
    have nn : 0 ≤ min |p.1+1| 1 := le_min (abs_nonneg _) (by norm_num)
    simpa [bump,abs_mul,abs_of_nonneg nn] using
      (calc |e| * min |p.1+1| 1 ≤ |e| * 1 := by gcongr; exact min_le_right _ _
            _ < d := by simpa using he)
  obtain ⟨η,hη,all⟩ := claim f (-1) 1 bump (by unfold f; fun_prop) peaks.1 peaks.2
    (by intro e; unfold bump; fun_prop) hsmall (1/2) (by norm_num)
  let e := η/2
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨⟨x,y⟩,hd,hs⟩ := all e (abs_pos.mpr he.ne') (by rw [abs_of_pos he]; dsimp [e]; linarith)
  have hh : |x+1| < 1/2 := by
    have hdist := (le_max_left (dist x (-1)) (dist y 1)).trans_lt hd
    simpa [Real.dist_eq] using hdist
  exact no_critical e x y he hh hs.1

end OMA.SaddleStability

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := OMA.SaddleStability.reject
