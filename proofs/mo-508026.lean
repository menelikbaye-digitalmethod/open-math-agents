import OMAStatements.S_mo_508026

open OMA.S_mo_508026 Set Topology Filter
open scoped OnePoint

theorem OMA.solution : type_of% @OMA.S_mo_508026.main := by
  classical
  let toRad (z : LogShell) : Radius := ⟨Real.exp (2*z.val.1.re),
    Real.exp_pos _, by linarith [z.property, Real.exp_pos (2*z.val.2.re)]⟩
  let chart : LogShell ≃ₜ G := {
    toFun := fun z => (toRad z,z.val.1.im,z.val.2.im)
    invFun := fun x => ⟨(⟨Real.log (x.1:ℝ)/2,x.2.1⟩,⟨Real.log (1-(x.1:ℝ))/2,x.2.2⟩), by
      change Real.exp (2*(Real.log (x.1:ℝ)/2)) +
        Real.exp (2*(Real.log (1-(x.1:ℝ))/2)) = 1
      rw [show 2*(Real.log (x.1:ℝ)/2) = Real.log (x.1:ℝ) by ring,
        show 2*(Real.log (1-(x.1:ℝ))/2) = Real.log (1-(x.1:ℝ)) by ring,
        Real.exp_log x.1.property.1, Real.exp_log (by linarith [x.1.property.2])]
      ring⟩
    left_inv := by
      intro z
      have h : 1-Real.exp (2*z.val.1.re) = Real.exp (2*z.val.2.re) := by linarith [z.property]
      apply Subtype.ext
      apply Prod.ext
      · apply Complex.ext <;> simp [toRad]
      · apply Complex.ext <;> simp [toRad,h]
    right_inv := by
      intro x
      apply Prod.ext
      · apply Subtype.ext
        change Real.exp (2*(Real.log (x.1:ℝ)/2)) = _
        rw [show 2*(Real.log (x.1:ℝ)/2) = Real.log (x.1:ℝ) by ring, Real.exp_log x.1.property.1]
      · rfl
    continuous_toFun := by dsimp [toRad]; fun_prop
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · have hu : Continuous (fun x : G => (x.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hl := hu.log (fun x => x.1.property.1.ne')
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((hl.div_const 2).prodMk (continuous_fst.comp continuous_snd))
      · have hu : Continuous (fun x : G => 1 - (x.1 : ℝ)) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        have hl := hu.log (fun x => by linarith [x.1.property.2])
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((hl.div_const 2).prodMk (continuous_snd.comp continuous_snd)) }
  refine ⟨⟨chart, ?_⟩, ?_⟩
  · intro x p q
    have h : 1-Real.exp (2*x.val.1.re) = Real.exp (2*x.val.2.re) := by linarith [x.property]
    rw [Complex.exp_eq_exp_iff_exists_int]
    change _ ↔ (Real.exp (2*x.val.1.re))^p = (1-Real.exp (2*x.val.1.re))^q ∧ _
    rw [h, ← Real.exp_mul, ← Real.exp_mul, Real.exp_injective.eq_iff]
    change _ ↔ (2*x.val.1.re)*p = (2*x.val.2.re)*q ∧
      ∃ j : ℤ, p*x.val.1.im-q*x.val.2.im = 2*Real.pi*j
    constructor
    · rintro ⟨j,hj⟩
      have hr := congrArg Complex.re hj
      have hi := congrArg Complex.im hj
      simp [Complex.mul_re, Complex.mul_im] at hr hi
      exact ⟨by linarith, j, by linarith⟩
    · rintro ⟨hr,j,hj⟩
      refine ⟨j, Complex.ext ?_ ?_⟩ <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith
  let d := (Real.sigmoid_strictMono.orderIso Real.sigmoid).trans
    (OrderIso.setCongr _ _ Real.range_sigmoid)
  let e : G ≃ₜ ℝ × ℝ × ℝ := d.toHomeomorph.symm.prodCongr (Homeomorph.refl _)
  refine ⟨⟨e⟩, ⟨e.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp))⟩, ?_⟩
  intro p q
  constructor
  · let X := ↥(K p q)
    have lines (x : X) : ∃ (f : ℝ → X) (g : X → ℝ), Continuous f ∧ Continuous g ∧
        g ∘ f = id ∧ f (g x) = x := by
      by_cases h : q = 0
      · let f (t : ℝ) : X := ⟨(x.val.1, x.val.2.1, t), by
          exact ⟨x.property.1, by simpa [h] using x.property.2⟩⟩
        refine ⟨f, fun y => y.val.2.2, ?_, by fun_prop, rfl, rfl⟩
        dsimp [f]; fun_prop
      · let v (t : ℝ) := x.val.2.2 + (p/q) * (t-x.val.2.1)
        have phase (t : ℝ) : p*t-q*v t = p*x.val.2.1-q*x.val.2.2 := by
          dsimp [v]; field_simp; ring
        let f (t : ℝ) : X := ⟨(x.val.1,t,v t), x.property.1,
          by obtain ⟨j,hj⟩ := x.property.2; exact ⟨j,(phase t).trans hj⟩⟩
        refine ⟨f, fun y => y.val.2.1, ?_, by fun_prop, rfl, ?_⟩
        · dsimp [f,v]; fun_prop
        · apply Subtype.ext
          simp [f,v]
    have pc : IsPreconnected (univ : Set (OnePoint X)) := by
      apply isPreconnected_of_forall (∞ : OnePoint X)
      intro y _
      induction y using OnePoint.rec with
      | infty => exact ⟨{∞}, subset_univ _, by simp, by simp, isPreconnected_singleton⟩
      | coe x =>
        obtain ⟨f,g,hf,hg,hgf,hx⟩ := lines x
        have hp := isProperMap_of_comp_of_t2 hf hg (hgf ▸ isProperMap_id)
        have hc : Continuous (OnePoint.map f) := OnePoint.continuous_map hf (by
          simpa only [coclosedCompact_eq_cocompact] using
            (isProperMap_iff_tendsto_cocompact.mp hp).2)
        refine ⟨range (OnePoint.map f), subset_univ _, ⟨∞,rfl⟩,
          ⟨((g x : ℝ) : OnePoint ℝ), ?_⟩, isPreconnected_range hc⟩
        rw [OnePoint.map_some, hx]
    exact { isPreconnected_univ := pc, toNonempty := inferInstance }
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl,rfl⟩
    ext x
    simp [K]
  · intro hprod hn
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have l1 := Real.log_neg x.1.property.1 x.1.property.2
    have l2 := Real.log_neg (show 0 < 1-(x.1:ℝ) by linarith [x.1.property.2])
      (show 1-(x.1:ℝ) < 1 by linarith [x.1.property.1])
    have he := congrArg Real.log hx.1
    rw [Real.log_rpow x.1.property.1, Real.log_rpow (by linarith [x.1.property.2])] at he
    have ep : p = q * (Real.log (1-(x.1:ℝ)) / Real.log (x.1:ℝ)) := by
      field_simp [ne_of_lt l1]
      exact he
    by_cases hq : q = 0
    · exact hn ⟨by simp [hq] at ep; exact ep,hq⟩
    · have hs := mul_pos (sq_pos_of_ne_zero hq) (div_pos_of_neg_of_neg l2 l1)
      rw [ep] at hprod
      nlinarith
  · intro hpq
    have radial (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        ∃ r : Radius, ∀ s : Radius, (s:ℝ)^a = (1-(s:ℝ))^b ↔ s=r := by
      let F (t : ℝ) := t^a - (1-t)^b
      have hc : Continuous F := (Real.continuous_rpow_const ha.le).sub
        ((Real.continuous_rpow_const hb.le).comp (continuous_const.sub continuous_id))
      obtain ⟨r,hr,he⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by norm_num)
        hc.continuousOn (show (0:ℝ) ∈ Ioo (F 0) (F 1) by simp [F, Real.zero_rpow, ha.ne', hb.ne'])
      have hm : StrictMono fun s : Radius => F s := by
        intro s t h
        have hst : (s:ℝ) < t := h
        exact sub_lt_sub (Real.rpow_lt_rpow s.property.1.le hst ha)
          (Real.rpow_lt_rpow (by linarith [t.property.2]) (by linarith) hb)
      refine ⟨⟨r,hr⟩, fun s => ?_⟩
      change F r = 0 at he
      constructor
      · intro hs
        apply hm.injective
        change F s = F r
        rw [he]
        exact sub_eq_zero.mpr hs
      · rintro rfl
        exact sub_eq_zero.mp he
    rcases mul_pos_iff.mp hpq with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · obtain ⟨r,hr⟩ := radial p q hp hq
      exact ⟨r,fun x => and_congr_left' (hr x.1)⟩
    · obtain ⟨r,hr⟩ := radial (-p) (-q) (neg_pos.mpr hp) (neg_pos.mpr hq)
      refine ⟨r,fun x => and_congr_left' ?_⟩
      simpa [Real.rpow_neg x.1.property.1.le,
        Real.rpow_neg (show 0 ≤ 1-(x.1:ℝ) by linarith [x.1.property.2])] using hr x.1
