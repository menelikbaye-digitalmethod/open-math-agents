import OMAStatements.S_mo_143577

/-!
The integer translations in the real affine group with dilation factors `2^ℤ`
are closed, discrete and commensurated. A normal subgroup commensurable with
them would contain arbitrarily small dyadic dilations of one nonzero integer
translation. Finite relative index would force a fixed positive power of every
such translation back into the integers. The real translation line is connected,
so any continuous projection to a discrete factor kills the integer translations.
-/

open Multiplicative Subgroup Topology

namespace OMA.Affine143577

noncomputable section

private def scale (z : ℤ) : ℝ := (2 : ℝ) ^ z

private theorem scale_pos (z : ℤ) : 0 < scale z := by unfold scale; positivity

private def action : Multiplicative ℤ →* MulAut (Multiplicative ℝ) where
  toFun z := {
    toFun := fun x => ofAdd (scale z.toAdd * x.toAdd)
    invFun := fun x => ofAdd ((scale z.toAdd)⁻¹ * x.toAdd)
    left_inv := by
      intro x
      change (scale z.toAdd)⁻¹ * (scale z.toAdd * x.toAdd) = x.toAdd
      rw [← mul_assoc, inv_mul_cancel₀ (scale_pos _).ne', one_mul]
    right_inv := by
      intro x
      change scale z.toAdd * ((scale z.toAdd)⁻¹ * x.toAdd) = x.toAdd
      rw [← mul_assoc, mul_inv_cancel₀ (scale_pos _).ne', one_mul]
    map_mul' := by
      intro x y
      change scale z.toAdd * (x.toAdd + y.toAdd) = _
      exact mul_add _ _ _
  }
  map_one' := by
    ext x
    change scale 0 * x.toAdd = x.toAdd
    simp [scale]
  map_mul' z w := by
    ext x
    change scale (z.toAdd + w.toAdd) * x.toAdd = scale z.toAdd * (scale w.toAdd * x.toAdd)
    rw [scale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_assoc _ _ _

private abbrev G := Multiplicative ℝ ⋊[action] Multiplicative ℤ

private def coords (g : G) : ℝ × ℤ := (g.left.toAdd, g.right.toAdd)

private abbrev gTopology : TopologicalSpace G := TopologicalSpace.induced coords inferInstance

local instance : TopologicalSpace G := gTopology

private def coordHomeo : G ≃ₜ ℝ × ℤ where
  toFun := coords
  invFun p := ⟨ofAdd p.1, ofAdd p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

private theorem topGroup : IsTopologicalGroup G where
  continuous_mul := by
    apply coordHomeo.comp_continuous_iff.mp
    change Continuous (fun p : G × G =>
      (p.1.left.toAdd + scale p.1.right.toAdd * p.2.left.toAdd,
        p.1.right.toAdd + p.2.right.toAdd))
    have hl : Continuous (fun g : G => g.left.toAdd) := continuous_fst.comp coordHomeo.continuous
    have hr : Continuous (fun g : G => g.right.toAdd) := continuous_snd.comp coordHomeo.continuous
    have hs : Continuous scale := continuous_of_discreteTopology
    exact ((hl.comp continuous_fst).add
      ((hs.comp (hr.comp continuous_fst)).mul (hl.comp continuous_snd))).prodMk
        ((hr.comp continuous_fst).add (hr.comp continuous_snd))
  continuous_inv := by
    apply coordHomeo.comp_continuous_iff.mp
    change Continuous (fun g : G =>
      (scale (-g.right.toAdd) * (-g.left.toAdd), -g.right.toAdd))
    have hl : Continuous (fun g : G => g.left.toAdd) := continuous_fst.comp coordHomeo.continuous
    have hr : Continuous (fun g : G => g.right.toAdd) := continuous_snd.comp coordHomeo.continuous
    have hs : Continuous scale := continuous_of_discreteTopology
    exact ((hs.comp hr.neg).mul hl.neg).prodMk hr.neg

private def tr (x : ℝ) : G := SemidirectProduct.inl (ofAdd x)

private theorem tr_inj : Function.Injective tr := fun _ _ h =>
  congrArg (fun g : G => g.left.toAdd) h

private theorem tr_cont : Continuous tr := by
  apply coordHomeo.comp_continuous_iff.mp
  change Continuous (fun x : ℝ => (x, (0 : ℤ)))
  exact continuous_id.prodMk continuous_const

private theorem tr_zero : tr 0 = 1 := rfl

private theorem tr_pow (x : ℝ) (n : ℕ) : (tr x) ^ n = tr (n * x) := by
  unfold tr
  rw [← map_pow]
  congr 1
  change n • x = (n : ℝ) * x
  exact nsmul_eq_mul _ _

private theorem conjugate_tr (g : G) (x : ℝ) :
    (MulAut.conj g) (tr x) = tr (scale g.right.toAdd * x) := by
  apply SemidirectProduct.ext
  · change g.left.toAdd + scale g.right.toAdd * x +
      scale (g.right.toAdd + 0) * (scale (-g.right.toAdd) * -g.left.toAdd) = _
    change _ = scale g.right.toAdd * x
    have hs : scale (-g.right.toAdd) = (scale g.right.toAdd)⁻¹ := by simp [scale, zpow_neg]
    simp only [add_zero, hs]
    field_simp [(scale_pos g.right.toAdd).ne']
    ring
  · change g.right.toAdd + 0 + -g.right.toAdd = (0 : ℤ)
    simp

private def intTr : Multiplicative ℤ →* G :=
  SemidirectProduct.inl.comp (Int.castAddHom ℝ).toMultiplicative

private abbrev H : Subgroup G := intTr.range

private theorem mem_H (x : ℝ) : tr x ∈ H ↔ ∃ z : ℤ, (z : ℝ) = x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.toAdd, tr_inj hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨ofAdd z, rfl⟩

private theorem intTr_inj : Function.Injective intTr := by
  intro z w h
  have hc : (z.toAdd : ℝ) = (w.toAdd : ℝ) := tr_inj h
  exact congrArg ofAdd (by exact_mod_cast hc)

private theorem intTr_closedEmbedding : IsClosedEmbedding (fun z : ℤ => tr (z : ℝ)) := by
  have hprod : IsClosedEmbedding (fun x : ℝ => (x, (0 : ℤ))) := by
    refine ⟨isEmbedding_prodMkLeft (0 : ℤ), ?_⟩
    rw [show Set.range (fun x : ℝ => (x, (0 : ℤ))) = Prod.snd ⁻¹' {0} by
      ext p; rcases p with ⟨x, z⟩; simp [Set.mem_range, Prod.ext_iff, eq_comm]]
    exact isClosed_singleton.preimage continuous_snd
  exact coordHomeo.symm.isClosedEmbedding.comp
    (hprod.comp Int.isClosedEmbedding_coe_real)

private theorem lattice_index (j : ℕ) :
    ((AddSubgroup.zmultiples ((2 : ℤ) ^ j)).toSubgroup.map intTr).relIndex H ≠ 0 := by
  change ((AddSubgroup.zmultiples ((2 : ℤ) ^ j)).toSubgroup.map intTr).relIndex intTr.range ≠ 0
  rw [MonoidHom.range_eq_map, relIndex_map_map_of_injective _ _ intTr_inj, relIndex_top_right]
  change (AddSubgroup.zmultiples ((2 : ℤ) ^ j)).index ≠ 0
  rw [Int.index_zmultiples]
  simp

private theorem commensurated (g : G) : (H.map (MulAut.conj g).toMonoidHom).relIndex H ≠ 0 := by
  let j : ℕ := g.right.toAdd.natAbs
  let K := ((AddSubgroup.zmultiples ((2 : ℤ) ^ j)).toSubgroup.map intTr)
  have hK : K ≤ H.map (MulAut.conj g).toMonoidHom := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show a.toAdd ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ j) from ha)
    have hle : g.right.toAdd ≤ (j : ℤ) := Int.le_natAbs
    let l : ℕ := ((j : ℤ) - g.right.toAdd).toNat
    have hl : g.right.toAdd + (l : ℤ) = (j : ℤ) := by
      dsimp [l]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle)]
      omega
    have hs : scale g.right.toAdd * (2 : ℝ) ^ l = (2 : ℝ) ^ j := by
      rw [← zpow_natCast, ← zpow_natCast, scale, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hl]
    refine ⟨tr (((2 : ℤ) ^ l * r : ℤ) : ℝ), (mem_H _).mpr ⟨_, rfl⟩, ?_⟩
    change (MulAut.conj g) (tr _) = tr (a.toAdd : ℝ)
    rw [conjugate_tr]
    congr 1
    calc
      _ = (scale g.right.toAdd * (2 : ℝ) ^ l) * (r : ℝ) := by push_cast; ring
      _ = (a.toAdd : ℝ) := by rw [hs, ← hr, zsmul_eq_mul]; push_cast; ring
  exact fun h => lattice_index j (relIndex_eq_zero_of_le_left hK h)

private theorem no_normal (N : Subgroup G) (hn : N.Normal) : ¬ H.Commensurable N := by
  intro hc
  obtain ⟨a, ha, _, haN⟩ := exists_pow_mem_of_relIndex_ne_zero hc.2
    ((mem_H 1).mpr ⟨1, by norm_num⟩)
  have hA : tr (a : ℝ) ∈ N := by simpa [tr_pow] using haN.1
  let b := (H.relIndex N).factorial
  have hb : 0 < b := Nat.factorial_pos _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((a : ℝ) * b) (by norm_num : 1 < (2 : ℝ))
  let g : G := SemidirectProduct.inr (ofAdd (-(k : ℤ)))
  have hx : tr ((a : ℝ) / (2 : ℝ) ^ k) ∈ N := by
    have he := hn.conj_mem (tr (a : ℝ)) hA g
    change (MulAut.conj g) (tr (a : ℝ)) ∈ N at he
    rw [conjugate_tr] at he
    simpa [g, scale, zpow_neg, div_eq_mul_inv, mul_comm] using he
  have hpow := pow_mem_of_relIndex_ne_zero_of_dvd hc.1 hx (n := b)
    (fun m hm hmb => Nat.dvd_factorial hm hmb)
  rw [tr_pow] at hpow
  obtain ⟨z, hz⟩ := (mem_H _).mp hpow.1
  have hz0 : 0 < (z : ℝ) := by rw [hz]; positivity
  have hz1 : (z : ℝ) < 1 := by
    rw [hz, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    simpa [mul_comm] using hk
  exact (not_lt_of_ge (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (show (1 : ℤ) ≤ z by
    have : (0 : ℤ) < z := by exact_mod_cast hz0
    omega))) hz1

private theorem not_discrete : ¬ DiscreteTopology G := by
  intro hd
  letI := hd
  have h : tr 0 = tr 1 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) tr_cont
  exact zero_ne_one (tr_inj h)

private theorem no_discrete_factor : ¬ OMA.S_mo_143577.InDiscreteFactor H := by
  rintro ⟨A, B, _, _, _, _, _, _, hA, _, _, e, he, _, hH⟩
  letI := hA
  have hproj : Continuous (fun x : ℝ => (e (tr x)).1) := continuous_fst.comp (he.comp tr_cont)
  have hfst : (e (tr 1)).1 = (e (tr 0)).1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hproj
  have hsnd := hH (tr 1) ((mem_H 1).mpr ⟨1, by norm_num⟩)
  have h : e (tr 1) = e (tr 0) := by
    apply Prod.ext hfst
    simpa [tr_zero] using hsnd
  exact one_ne_zero (tr_inj (e.injective h))

end

end OMA.Affine143577

open OMA.Affine143577 in
theorem OMA.solution : type_of% @OMA.S_mo_143577.main := by
  letI : TopologicalSpace G := gTopology
  refine ⟨G, inferInstance, inferInstance, topGroup, coordHomeo.isEmbedding.t2Space,
    coordHomeo.locallyCompactSpace_iff.mpr inferInstance, not_discrete, H,
    intTr_closedEmbedding.isClosed_range,
    isDiscrete_iff_discreteTopology.mp intTr_closedEmbedding.isEmbedding.isDiscrete_range,
    ?_, commensurated, no_normal, no_discrete_factor⟩
  exact Infinite.of_injective (fun z : ℤ =>
    (⟨tr (z : ℝ), (mem_H _).mpr ⟨z, rfl⟩⟩ : H))
    (fun _ _ h => intTr_closedEmbedding.isEmbedding.injective (congrArg Subtype.val h))
