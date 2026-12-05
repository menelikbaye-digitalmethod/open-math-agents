import OMAStatements.S_mo_133700

/- Crux.
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompleteSpace E]
    (H : M → ℝ) (X Y : Field E M),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H → SmoothField X → SmoothField Y → ∀ x : M,
      directional X (directional Y H) x - directional Y (directional X H) x =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) H x (mlieBracket 𝓘(ℝ, E) X Y x).
-/

open scoped Manifold ContDiff Topology
open Set Filter Function VectorField OMA.S_mo_133700

namespace OMA
section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem smooth_directional {H : M → ℝ} {X : Field E M}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H) (hX : SmoothField X) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (directional X H) := by
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
    ((hH.contMDiff_tangentMap (m := ∞) (by simp)).comp hX)

private theorem directional_commutator [CompleteSpace E] {H : M → ℝ} {X Y : Field E M}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H) (hX : SmoothField X) (hY : SmoothField Y)
    (x : M) :
    directional X (directional Y H) x - directional Y (directional X H) x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) H x (mlieBracket 𝓘(ℝ, E) X Y x) := by
  let c := extChartAt 𝓘(ℝ, E) x
  let lift (W : Field E M) : E → E :=
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm W (range 𝓘(ℝ, E))
  have htarget : c.target ∈ 𝓝 (c x) := extChartAt_target_mem_nhds x
  have hbase : c.symm (c x) = x := extChartAt_to_inv x
  have hchart {y : E} (hy : y ∈ c.target) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target x hy).contMDiffAt (extChartAt_target_mem_nhds' hy)
  -- Directional derivatives pull back along the inverse chart.
  have htransfer {f : M → ℝ} (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
      (W : Field E M) {y : E} (hy : y ∈ c.target) :
      fderiv ℝ (f ∘ c.symm) y (lift W y) = directional W f (c.symm y) := by
    have hderiv : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) y =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y := by
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    have harg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y (lift W y) = W (c.symm y) := by
      unfold lift
      rw [mpullbackWithin_apply, ← hderiv]
      exact (isInvertible_mfderivWithin_extChartAt_symm hy).self_apply_inverse _
    calc
      _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ c.symm) y (lift W y) :=
        DFunLike.congr_fun mfderiv_eq_fderiv.symm _
      _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (c.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y (lift W y)) :=
        mfderiv_comp_apply y (hf _) ((hchart hy).mdifferentiableAt (by simp)) _
      _ = _ := congrArg (fun v ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (c.symm y) v) harg
  have hlift (W : Field E M) (hW : SmoothField W) : DifferentiableAt ℝ (lift W) (c x) := by
    have hs : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W) univ x :=
      (hW x).contMDiffWithinAt
    have hp := contMDiffWithinAt_mpullbackWithin_extChartAt_symm (n := ∞) hs
      uniqueMDiffOn_univ (mem_univ x) (by simp)
    simp only [preimage_univ, inter_univ] at hp
    exact ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mp hp).contDiffAt
      htarget).differentiableAt (by simp)
  have hbracket : lift (mlieBracket 𝓘(ℝ, E) X Y) (c x) =
      lieBracket ℝ (lift X) (lift Y) (c x) := by
    have hlift_at (W : Field E M) : lift W (c x) = W x := by
      let D : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) (c x)
      change D.inverse (W (c.symm (c x))) = W x
      exact (congrArg (fun p ↦ D.inverse (W p)) hbase).trans
        (mfderivWithin_extChartAt_symm_inverse_apply (W x))
    rw [hlift_at]
    change mlieBracketWithin 𝓘(ℝ, E) X Y univ x = _
    simp only [mlieBracketWithin_apply, mfderiv_extChartAt_self, preimage_univ, univ_inter]
    change (ContinuousLinearMap.id ℝ E).inverse
      (lieBracketWithin ℝ (lift X) (lift Y) (range 𝓘(ℝ, E)) (c x)) = _
    rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
      ModelWithCorners.range_eq_univ, lieBracketWithin_univ]
  have hf := hH.mdifferentiable (by simp)
  -- Local equality on the chart target lets us differentiate again.
  have hsecond (A B : Field E M) (hB : SmoothField B) :
      fderiv ℝ (fun y ↦ fderiv ℝ (H ∘ c.symm) y (lift B y)) (c x) (lift A (c x)) =
        directional A (directional B H) x := by
    have he : (fun y ↦ fderiv ℝ (H ∘ c.symm) y (lift B y)) =ᶠ[𝓝 (c x)]
        directional B H ∘ c.symm :=
      Filter.Eventually.mono htarget fun y hy ↦ htransfer hf B hy
    rw [he.fderiv_eq, htransfer ((smooth_directional hH hB).mdifferentiable (by simp))
      A (mem_extChartAt_target x), hbase]
  have hmodel : ContDiffAt ℝ ∞ (H ∘ c.symm) (c x) :=
    ((hH (c.symm (c x))).comp _ (hchart (mem_extChartAt_target x))).contDiffAt
  have hcomm := fderiv_apply_lieBracket hmodel
    (by simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (hlift Y hY) (hlift X hX)
  rw [← hbracket, htransfer hf _ (mem_extChartAt_target x), hbase,
    hsecond X Y hY, hsecond Y X hX] at hcomm
  exact hcomm.symm

private theorem omega_skew (K : KahlerData E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    K.Ω x u w = -K.Ω x w u := by
  have h := K.omega_alternating x (u + w)
  simp only [map_add, add_apply] at h
  linarith [K.omega_alternating x u, K.omega_alternating x w]

private theorem hamiltonian_preserves_omega [CompleteSpace E] (K : KahlerData E M) {V : Field E M}
    (hV : SmoothField V) (hHam : Hamiltonian K.Ω V)
    {X Y : Field E M} (hX : SmoothField X) (hY : SmoothField Y) (x : M) :
    directional V (fun p ↦ K.Ω p (X p) (Y p)) x =
      K.Ω x (mlieBracket 𝓘(ℝ, E) V X x) (Y x) +
        K.Ω x (X x) (mlieBracket 𝓘(ℝ, E) V Y x) := by
  obtain ⟨H, hH, hpot⟩ := hHam
  have h := K.omega_closed V X Y hV hX hY x
  have hy : (fun p ↦ K.Ω p (Y p) (V p)) = (fun p ↦ -directional Y H p) :=
    funext fun p ↦ (omega_skew K p _ _).trans (congrArg Neg.neg (hpot p (Y p)))
  have hx : (fun p ↦ K.Ω p (V p) (X p)) = directional X H :=
    funext fun p ↦ hpot p (X p)
  have hlast : K.Ω x (mlieBracket 𝓘(ℝ, E) Y V x) (X x) =
      K.Ω x (X x) (mlieBracket 𝓘(ℝ, E) V Y x) := by
    rw [mlieBracket_swap_apply (V := Y) (W := V), map_neg, neg_apply,
      omega_skew K x (mlieBracket 𝓘(ℝ, E) V Y x) (X x), neg_neg]
  rw [hy, hx, hlast, omega_skew K x (mlieBracket 𝓘(ℝ, E) X Y x) (V x), hpot] at h
  have hneg : directional X (fun p ↦ -directional Y H p) x =
      -directional X (directional Y H) x := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (-directional Y H) x (X x) = _
    rw [mfderiv_neg]
    rfl
  rw [hneg, ← directional_commutator hH hX hY x] at h
  linarith only [h]

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_133700.main := by
  intro E M _ _ _ _ _ _ _ _ K V hV hhol hHam X Y hX hY x
  have hJY : SmoothField (fun p ↦ K.J p (Y p)) :=
    ContMDiff.clm_bundle_apply (E₁ := TangentSpace 𝓘(ℝ, E) (M := M))
      (E₂ := TangentSpace 𝓘(ℝ, E) (M := M)) K.complex_smooth hY
  simp_rw [K.compatible]
  rw [← hhol Y hY x]
  exact OMA.hamiltonian_preserves_omega K hV hHam hX hJY x
