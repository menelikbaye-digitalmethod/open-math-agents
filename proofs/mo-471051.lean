import OMAStatements.S_mo_471051

open Set OMA.S_mo_471051

private lemma continuous_projection {X : Type*} [TopologicalSpace X]
    {x : X → Sphere} {v : X → Ambient} (hx : Continuous x) (hv : Continuous v) :
    Continuous fun z => tangential (x z) (v z) := by
  have hx' : Continuous fun z => ((x z : Sphere) : Ambient) :=
    continuous_subtype_val.comp hx
  have hi : Continuous (fun z => inner ℝ ((x z : Sphere) : Ambient) (v z)) :=
    hx'.inner hv
  exact hv.sub (hi.smul hx')

private lemma projection_tangent (x : Sphere) (v : Ambient) :
    inner ℝ (x : Ambient) (tangential x v) = 0 := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  simp [tangential, inner_sub_right, real_inner_smul_right, hx]

private lemma projection_pair (x : Sphere) (v w : Ambient)
    (hw : inner ℝ (x : Ambient) w = 0) :
    inner ℝ w (tangential x v) = inner ℝ w v := by
  have hw' : inner ℝ w (x : Ambient) = 0 := (real_inner_comm _ _).trans hw
  simp [tangential, inner_sub_right, real_inner_smul_right, hw']

private noncomputable def polyEval (p : Polys) (x : Sphere) : Ambient :=
  WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => (x : Ambient) j) (p i))

private lemma continuous_polyEval (p : Polys) : Continuous (polyEval p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => (MvPolynomial.continuous_eval (p i)).comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

private noncomputable def evalOn {X : Type*} [TopologicalSpace X]
    (c : C(X, Fin 3 → ℝ)) : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] C(X, ℝ) where
  toFun p := ⟨fun x => MvPolynomial.eval (c x) p, (MvPolynomial.continuous_eval p).comp c.continuous⟩
  map_one' := by ext x; exact map_one (MvPolynomial.eval (c x))
  map_mul' p q := by ext x; exact map_mul (MvPolynomial.eval (c x)) p q
  map_zero' := by ext x; exact map_zero (MvPolynomial.eval (c x))
  map_add' p q := by ext x; exact map_add (MvPolynomial.eval (c x)) p q
  commutes' r := by ext x; exact MvPolynomial.eval_C r

private lemma approx_coords {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : C(X, Fin 3 → ℝ)) (hc : Function.Injective c) (F : C(X, Ambient)) :
    ∃ p : Polys, ∀ i x, ‖MvPolynomial.eval (c x) (p i) - F x i‖ < 1 / 4 := by
  let A := (evalOn c).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, c x i ≠ c y i := by
      by_contra! h
      exact hxy (hc (funext h))
    refine ⟨_, ⟨evalOn c (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [evalOn] using hi
  have hap (i : Fin 3) : ∃ q : MvPolynomial (Fin 3) ℝ,
      ∀ x, ‖MvPolynomial.eval (c x) q - F x i‖ < 1 / 4 := by
    obtain ⟨q, hq⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (fun x => F x i) ((PiLp.continuous_apply 2 _ i).comp F.continuous) (1 / 4) (by norm_num)
    obtain ⟨r, hr⟩ := q.property
    change evalOn c r = (q : C(X, ℝ)) at hr
    refine ⟨r, fun x => ?_⟩
    change ‖evalOn c r x - F x i‖ < 1 / 4
    rw [hr]
    exact hq x
  choose p hp using hap
  exact ⟨p, hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_471051.main := by
  classical
  intro Ω _ _ G hG
  constructor
  · rintro ⟨F, hF, hboundary⟩
    let : CompactSpace Sphere :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
    let : CompactSpace (closure Ω) :=
      isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    let c : C(↥(closure Ω), Fin 3 → ℝ) :=
      ⟨fun x => WithLp.ofLp (x.val : Ambient),
        (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
    have hc : Function.Injective c := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact (WithLp.equiv 2 _).injective hxy
    -- Coordinate approximation puts the ambient polynomial within distance one.
    obtain ⟨p, hp⟩ := approx_coords c hc F
    have hpos (x : ↥(closure Ω)) : 0 < inner ℝ (F x) (polyTangent p x.val) := by
      let d : Ambient := polyEval p x.val - F x
      have hd (i : Fin 3) : ‖d i‖ < 1 / 4 := hp i x
      have hs (i : Fin 3) : (d i) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        have h := abs_lt.mp (by simpa only [Real.norm_eq_abs] using hd i)
        exact sq_lt_sq' h.1 h.2
      have hnormSq : ‖d‖ ^ 2 < 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        linarith [hs 0, hs 1, hs 2]
      have hnorm : ‖d‖ < 1 := by
        by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg d)]
      have hinner := norm_inner_le_norm (𝕜 := ℝ) (F x) d
      rw [(hF x).2, one_mul, Real.norm_eq_abs] at hinner
      have hself : inner ℝ (F x) (F x) = 1 := by
        simp [(hF x).2]
      have hdiff : inner ℝ (F x) d = inner ℝ (F x) (polyEval p x.val) - 1 := by
        rw [show d = polyEval p x.val - F x from rfl, inner_sub_right, hself]
      change 0 < inner ℝ (F x) (tangential x.val (polyEval p x.val))
      rw [projection_pair _ _ _ (hF x).1]
      rw [hdiff] at hinner
      linarith [(neg_abs_le (inner ℝ (F x) (polyEval p x.val) - 1))]
    refine ⟨p, ?_, ?_⟩
    · intro x hx hz
      have hh := hpos ⟨x, hx⟩
      change 0 < inner ℝ (F ⟨x, hx⟩) (polyTangent p x) at hh
      simp [hz] at hh
    · intro y
      simpa only [hboundary y] using hpos (Set.inclusion frontier_subset_closure y)
  · rintro ⟨p, hp, hpos⟩
    let : TietzeExtension Ambient := TietzeExtension.of_homeo
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
    obtain ⟨E, hE⟩ := G.exists_restrict_eq isClosed_frontier
    let U : Sphere → Ambient := fun x => tangential x (E x)
    let P : Sphere → Ambient := polyTangent p
    have hU : Continuous U := continuous_projection continuous_id E.continuous
    have hP : Continuous P := continuous_projection continuous_id (continuous_polyEval p)
    have hUb (y : ↥(frontier Ω)) : U y.val = G y := by
      have hh : E y.val = G y := congrArg (fun f : C(↥(frontier Ω), Ambient) => f y) hE
      simp [U, tangential, hh, (hG y).1]
    -- Blend in the boundary extension only where it makes an acute angle with P.
    let bad : Set Sphere := {x | inner ℝ (U x) (P x) ≤ 0}
    have hb : IsClosed bad := isClosed_le (hU.inner hP) continuous_const
    have hdis : Disjoint bad (frontier Ω) := by
      rw [Set.disjoint_left]
      intro y hy hbdy
      have hh := hpos ⟨y, hbdy⟩
      change inner ℝ (U y) (P y) ≤ 0 at hy
      rw [hUb ⟨y, hbdy⟩] at hy
      exact (not_lt_of_ge hy) hh
    obtain ⟨w, hw0, hw1, hw⟩ :=
      exists_continuous_zero_one_of_isClosed hb isClosed_frontier hdis
    let W : Sphere → Ambient := fun x => (1 - w x) • P x + w x • U x
    have hW : Continuous W :=
      ((continuous_const.sub w.continuous).smul hP).add (w.continuous.smul hU)
    have hWt (x : Sphere) : inner ℝ (x : Ambient) (W x) = 0 := by
      simp [W, P, polyTangent, U, inner_add_right, real_inner_smul_right, projection_tangent]
    have hWnz (x : Sphere) (hx : x ∈ closure Ω) : W x ≠ 0 := by
      by_cases hwz : w x = 0
      · simpa [W, hwz, P] using hp x hx
      · have hwpos : 0 < w x := lt_of_le_of_ne (hw x).1 (Ne.symm hwz)
        have hUP : 0 < inner ℝ (U x) (P x) := by
          by_contra! hn
          exact hwz (hw0 (show x ∈ bad from hn))
        have hi : 0 < inner ℝ (W x) (P x) := by
          simp only [W, inner_add_left, real_inner_smul_left]
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr (hw x).2) real_inner_self_nonneg)
            (mul_pos hwpos hUP)
        intro hz
        simp [hz] at hi
    let V : ↥(closure Ω) → Ambient := fun x => W x.val
    have hV : Continuous V := hW.comp continuous_subtype_val
    have hVnz (x : ↥(closure Ω)) : V x ≠ 0 := hWnz x.val x.property
    let F : C(↥(closure Ω), Ambient) :=
      ⟨fun x => ‖V x‖⁻¹ • V x, (hV.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hVnz x)).smul hV⟩
    refine ⟨F, ?_, ?_⟩
    · intro x
      change inner ℝ (x.val : Ambient) (‖V x‖⁻¹ • V x) = 0 ∧
        ‖‖V x‖⁻¹ • V x‖ = 1
      constructor
      · rw [real_inner_smul_right, show inner ℝ (x.val : Ambient) (V x) = 0 from hWt x.val, mul_zero]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hVnz x))]
    · intro y
      have hw' : w y.val = 1 := hw1 y.property
      have hWb : W y.val = G y := by simp [W, hw', hUb y]
      change ‖W y.val‖⁻¹ • W y.val = G y
      simp [hWb, (hG y).2]
