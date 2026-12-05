import OMAStatements.S_mo_92878

namespace OMA.S_mo_92878

open TopologicalSpace Topology

universe u

/-- A continuous real self-map with plateau `[0, 1]` at height zero. -/
private noncomputable def plateau : C(ULift.{u} ℝ, ULift.{u} ℝ) where
  toFun x := ULift.up (min x.down 0 + max (x.down - 1) 0)
  continuous_toFun := by
    exact continuous_uliftUp.comp ((continuous_uliftDown.min continuous_const).add
      ((continuous_uliftDown.sub continuous_const).max continuous_const))

private noncomputable def inputEndpoints (t : ℝ) : EndpointPairs :=
  ⟨(min t 0, 1), (min_le_right t 0).trans (by norm_num)⟩

private noncomputable def pulledEndpoints (t : ℝ) : EndpointPairs :=
  ⟨(if t < 0 then t else 1, 2), by split_ifs <;> linarith⟩

private theorem comap_openInterval (t : ℝ) :
    Opens.comap plateau.{u} (openInterval (inputEndpoints t)) =
      openInterval (pulledEndpoints t) := by
  apply Opens.ext
  ext x
  change (min t 0 < min x.down 0 + max (x.down - 1) 0 ∧
      min x.down 0 + max (x.down - 1) 0 < 1) ↔
    ((if t < 0 then t else 1) < x.down ∧ x.down < 2)
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private noncomputable def pulledPath (t : ℝ) : RealIntervals.{u} :=
  ⟨Opens.comap plateau (openInterval (inputEndpoints t)),
    ⟨pulledEndpoints t, (comap_openInterval t).symm⟩⟩

private noncomputable def intervalWidth (U : RealIntervals.{u}) : ℝ :=
  Metric.diam (ULift.up ⁻¹' (U.val : Set (ULift.{u} ℝ)))

private theorem width_endpointInterval (p : EndpointPairs) :
    intervalWidth (endpointInterval.{u} p) = p.val.2 - p.val.1 := by
  change Metric.diam (Set.Ioo p.val.1 p.val.2) = p.val.2 - p.val.1
  exact Real.diam_Ioo p.property

private theorem width_pulledPath (t : ℝ) :
    intervalWidth (pulledPath.{u} t) = 2 - (if t < 0 then t else 1) := by
  have h : pulledPath.{u} t = endpointInterval (pulledEndpoints t) :=
    Subtype.ext (comap_openInterval t)
  rw [h, width_endpointInterval]
  rfl

end OMA.S_mo_92878

open OMA.S_mo_92878 TopologicalSpace Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92878.main) := by
  rintro ⟨τ, _, _, hcomap, hquot⟩
  let _ : TopologicalSpace (Opens (ULift ℝ)) := τ (ULift ℝ) inferInstance
  have hwidth : Continuous intervalWidth := by
    apply hquot.continuous_iff.mpr
    rw [show intervalWidth ∘ endpointInterval =
        (fun p : EndpointPairs => p.val.2 - p.val.1) from funext width_endpointInterval]
    exact (continuous_snd.comp continuous_subtype_val).sub
      (continuous_fst.comp continuous_subtype_val)
  have hinput : Continuous inputEndpoints :=
    ((continuous_id.min continuous_const).prodMk continuous_const).subtype_mk _
  have hpull : Continuous pulledPath := by
    apply continuous_induced_rng.2
    exact (hcomap _ _ _ _ plateau).comp
      (continuous_subtype_val.comp (hquot.continuous.comp hinput))
  have hagree : IsClosed {t : ℝ | intervalWidth (pulledPath t) = 2 - t} :=
    isClosed_eq (hwidth.comp hpull) (continuous_const.sub continuous_id)
  have hleft : Set.Iio (0 : ℝ) ⊆ {t : ℝ | intervalWidth (pulledPath t) = 2 - t} := by
    intro t ht
    change intervalWidth (pulledPath t) = 2 - t
    rw [width_pulledPath, if_pos (Set.mem_Iio.mp ht)]
  have hz : (0 : ℝ) ∈ closure (Set.Iio 0) := by
    simp [closure_Iio]
  have hzero := closure_minimal hleft hagree hz
  change intervalWidth (pulledPath 0) = 2 - 0 at hzero
  norm_num [width_pulledPath] at hzero
