import OMAStatements.S_mo_468285

open Set Filter Function OMA.S_mo_468285
open scoped Topology

namespace OMA

private theorem reflexiveHilbert {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  let R := InnerProductSpace.toDual ℝ H
  intro f
  let f' : StrongDual ℝ H := f.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨u, hu⟩ := R.surjective f'
  refine ⟨u, ?_⟩
  ext g
  obtain ⟨v, rfl⟩ := R.surjective g
  have hh := congrArg (fun k : StrongDual ℝ H => k v) hu
  change inner ℝ u v = f (R v) at hh
  change inner ℝ v u = f (R v)
  rwa [real_inner_comm]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_468285.main := by
  classical
  intro H _ _ _ B hB hConv hClosed hBound α f hf hApprox
  let W := toWeakSpace ℝ H
  let m (k : ℕ) := valuesInf B (α k)
  have hCompact : IsCompact (W '' B) := by
    have hSurj : Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
      intro F
      obtain ⟨g, hg⟩ := reflexiveHilbert (show StrongDual ℝ (StrongDual ℝ H) from F)
      exact ⟨W g, hg⟩
    have hb : Bornology.IsBounded (W ⁻¹' (W '' B)) := by
      simpa only [preimage_image_eq _ W.injective] using hBound
    have hc := NormedSpace.isCompact_closure_of_isBounded ℝ H _ hb
      (range_eq_univ.mpr hSurj ▸ subset_univ _)
    rwa [← hConv.toWeakSpace_closure ℝ, hClosed.closure_eq] at hc
  have hPoint (ε : ℝ) (hε : 0 < ε) :
      ∃ q ∈ B, ∀ᶠ k in atTop, inner ℝ (α k) q ≤ m k + ε := by
    obtain ⟨N, hN⟩ := hApprox ε hε
    let L (k : ℕ) : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (α k)
    let C (k : Ici N) : Set (WeakSpace ℝ H) := {x | L k (W.symm x) ≤ m k + ε}
    have hC (k : Ici N) : IsClosed (C k) := by
      apply isClosed_le _ continuous_const
      exact WeakBilin.eval_continuous (topDualPairing ℝ H).flip (L k)
    have hfip (K : Finset (Ici N)) : ((W '' B) ∩ ⋂ k ∈ K, C k).Nonempty := by
      obtain ⟨q, hq, hqK⟩ := hN (K.image Subtype.val) (fun k hk => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
        exact j.2)
      refine ⟨W q, ⟨q, hq, rfl⟩, ?_⟩
      simp only [mem_iInter, C, mem_ofPred_eq, LinearEquiv.symm_apply_apply]
      exact fun k hk => hqK k (Finset.mem_image_of_mem _ hk)
    obtain ⟨x, hxB, hxC⟩ := hCompact.inter_iInter_nonempty C hC hfip
    obtain ⟨q, hq, rfl⟩ := hxB
    refine ⟨q, hq, eventually_atTop.2 ⟨N, fun k hk => ?_⟩⟩
    have hh := mem_iInter.mp hxC ⟨k, hk⟩
    change L k q ≤ m k + ε
    simpa only [C, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hh
  obtain ⟨R, hR⟩ := hBound.exists_norm_le
  have hm (k : ℕ) (q : H) (hq : q ∈ B) : m k ≤ inner ℝ (α k) q := by
    apply csInf_le _ (mem_image_of_mem _ hq)
    refine ⟨- (‖α k‖ * R), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 : |inner ℝ (α k) v| ≤ ‖α k‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (α k) v
    have h2 := mul_le_mul_of_nonneg_left (hR v hv) (norm_nonneg (α k))
    linarith [neg_abs_le (inner ℝ (α k) v)]
  have hfB : BddBelow (f '' B) := by
    obtain ⟨q, hq, hqL⟩ := hPoint 1 one_pos
    refine ⟨f q - 1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    apply le_of_tendsto_of_tendsto ((hf q hq).sub_const 1) (hf v hv)
    filter_upwards [hqL] with k hk
    linarith [hm k v hv]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq, hqL⟩ := hPoint (ε / 3) (by positivity)
  have hqinf := csInf_le hfB (mem_image_of_mem _ hq)
  obtain ⟨z, ⟨v, hv, rfl⟩, hvinf⟩ :=
    exists_lt_of_csInf_lt (hB.image f) (show sInf (f '' B) < sInf (f '' B) + ε / 3 by linarith)
  obtain ⟨Nq, hNq⟩ := Metric.tendsto_atTop.mp (hf q hq) (ε / 3) (by positivity)
  obtain ⟨Nv, hNv⟩ := Metric.tendsto_atTop.mp (hf v hv) (ε / 3) (by positivity)
  obtain ⟨No, hNo⟩ := eventually_atTop.mp hqL
  refine ⟨max Nq (max Nv No), fun k hk => ?_⟩
  have hkq := hNq k ((le_max_left _ _).trans hk)
  have hkv := hNv k ((le_max_left _ No).trans ((le_max_right Nq _).trans hk))
  have hko := hNo k ((le_max_right Nv _).trans ((le_max_right Nq _).trans hk))
  rw [Real.dist_eq, abs_lt] at hkq hkv ⊢
  constructor <;> linarith [hm k v hv]
