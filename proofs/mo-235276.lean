import OMAStatements.S_mo_235276

namespace OscillationAux

open MeasureTheory Set Function

variable {E : Type*} [NormedAddCommGroup E]

def difference (v : E) : Module.End ℝ (E → ℝ) where
  toFun f x := f (x + v) - f x
  map_add' f g := by
    funext x
    change (f (x + v) + g (x + v)) - (f x + g x) =
      (f (x + v) - f x) + (g (x + v) - g x)
    ring
  map_smul' c f := by
    funext x
    change c * f (x + v) - c * f x = c * (f (x + v) - f x)
    ring

lemma difference_commute (v w : E) : Commute (difference v) (difference w) := by
  change difference v * difference w = difference w * difference v
  ext f x
  change f (x + v + w) - f (x + v) - (f (x + w) - f x) =
    f (x + w + v) - f (x + w) - (f (x + v) - f x)
  rw [add_right_comm x v w]
  ring

def differences (s : List E) : Module.End ℝ (E → ℝ) :=
  (s.map difference).prod

lemma difference_commute_list (v : E) (s : List E) : Commute (difference v) (differences s) := by
  induction s with
  | nil => exact Commute.one_right _
  | cons w s ih => exact (difference_commute v w).mul_right ih

lemma differences_commute (s t : List E) : Commute (differences s) (differences t) := by
  induction s with
  | nil => exact Commute.one_left _
  | cons v s ih => exact (difference_commute_list v t).mul_left ih

lemma difference_compact (v : E) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (difference v f) := by
  change HasCompactSupport ((f ∘ (Homeomorph.addRight v : E ≃ₜ E)) - f)
  exact (hf.comp_homeomorph _).sub hf

lemma compact_periodic_zero [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) {f : E → ℝ}
    (hf : HasCompactSupport f) (hper : Periodic f v) : f = 0 := by
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport f) from hf).isBounded.exists_norm_le
  funext x
  change f x = 0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖x‖) / ‖v‖)
  have hlarge : B + ‖x‖ < ‖n • v‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    exact (div_lt_iff₀ hpos).mp hn
  rw [← hper.nsmul n x]
  by_contra! hx
  have hmem : x + n • v ∈ tsupport f := subset_tsupport f (mem_support.mpr hx)
  have ht := norm_sub_le (x + n • v) x
  rw [add_comm x, add_sub_cancel_right, add_comm (n • v) x] at ht
  linarith [hB _ hmem]

lemma differences_compact (s : List E) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (differences s f) := by
  induction s with
  | nil => exact hf
  | cons v s ih => exact difference_compact v ih

lemma differences_inj_on_compact [NormedSpace ℝ E] (s : List E) (hs : ∀ v ∈ s, v ≠ 0)
    {f : E → ℝ} (hf : HasCompactSupport f) (hzero : differences s f = 0) : f = 0 := by
  induction s with
  | nil => exact hzero
  | cons v s ih =>
    apply ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
    apply compact_periodic_zero (hs v (List.mem_cons_self)) (differences_compact s hf)
    intro x
    have hpt : (differences s f) (x+v) - (differences s f) x = 0 := congrFun hzero x
    exact sub_eq_zero.mp hpt

def periodicSpan (E : Type*) [AddZeroClass E] : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {f | ∃ v : E, v ≠ 0 ∧ Periodic f v}

/-- Taking one nonzero period from each summand annihilates a periodic combination. -/
lemma exists_annihilating_differences {f : E → ℝ} (hf : f ∈ periodicSpan E) :
    ∃ s : List E, (∀ v ∈ s, v ≠ 0) ∧ differences s f = 0 := by
  change f ∈ Submodule.span ℝ {g | ∃ v : E, v ≠ 0 ∧ Periodic g v} at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, hv, hp⟩ := hf
    refine ⟨[v], by simp [hv], ?_⟩
    funext x
    change f (x+v) - f x = 0
    exact sub_eq_zero.mpr (hp x)
  | zero =>
    exact ⟨[], by simp, map_zero _⟩
  | add f g _ _ hf hg =>
    obtain ⟨s, hs, hs'⟩ := hf
    obtain ⟨t, ht, ht'⟩ := hg
    have hall : ∀ v ∈ s ++ t, v ≠ 0 :=
      fun v hv => (List.mem_append.mp hv).elim (hs v) (ht v)
    refine ⟨s ++ t, hall, ?_⟩
    have hst : differences (s ++ t) = differences s * differences t := by
      simp [differences, List.prod_append]
    rw [hst, map_add]
    have fzero : (differences s * differences t) f = 0 := by
      rw [(differences_commute s t).eq]
      change differences t (differences s f) = 0
      rw [hs', map_zero]
    have gzero : (differences s * differences t) g = 0 := by
      change differences s (differences t g) = 0
      rw [ht', map_zero]
    rw [fzero, gzero, add_zero]
  | smul c f _ hf =>
    obtain ⟨s, hs, hs'⟩ := hf
    exact ⟨s, hs, by rw [map_smul, hs', smul_zero]⟩

def compactIntegrable (E : Type*) [TopologicalSpace E] [MeasureSpace E] :
    Submodule ℝ (E → ℝ) where
  carrier := {f | HasCompactSupport f ∧ Integrable f (volume : Measure E)}
  zero_mem' := ⟨HasCompactSupport.zero, integrable_zero _ _ _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := by
    change HasCompactSupport (c • f) ∧ Integrable (c • f) (volume : Measure E)
    exact ⟨hf.1.smul_left, hf.2.smul c⟩

noncomputable def compactIntegral (E : Type*) [TopologicalSpace E] [MeasureSpace E] :
    compactIntegrable E →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x
  map_add' f g := integral_add f.prop.2 g.prop.2
  map_smul' c f := integral_smul c f.val

lemma disjoint_compact_periodic [NormedSpace ℝ E] [MeasureSpace E] :
    Disjoint (compactIntegrable E) (periodicSpan E) := by
  rw [Submodule.disjoint_def]
  intro f hf hp
  obtain ⟨s, hs, hz⟩ := exists_annihilating_differences hp
  exact differences_inj_on_compact s hs hf.1 hz

end OscillationAux

open OMA.S_mo_235276 OscillationAux MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_235276.main := by
  intro d hd
  let C := compactIntegrable (Coordinates d)
  let P := periodicSpan (Coordinates d)
  let F : C × P →ₗ[ℝ] (Coordinates d → ℝ) := C.subtype.coprod P.subtype
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker (C.subtype.coprod P.subtype) = ⊥
    rw [LinearMap.ker_coprod_of_disjoint_range _ _
      (by simpa using disjoint_compact_periodic (E := Coordinates d))]
    simp
  let e : (C × P) ≃ₗ[ℝ] F.range := LinearEquiv.ofInjective F hF
  let J : F.range →ₗ[ℝ] ℝ :=
    (compactIntegral _).comp ((LinearMap.fst ℝ C P).comp e.symm.toLinearMap)
  refine ⟨F.range, J, ?_, ?_⟩
  · intro f hf hfi
    let z : C × P := (⟨f, hf, hfi⟩, 0)
    have hz : F z = f := by
      change f + 0 = f
      simp
    refine ⟨⟨z, hz⟩, ?_⟩
    have he : e z = ⟨f, ⟨z, hz⟩⟩ := Subtype.ext hz
    change compactIntegral _ (e.symm ⟨f, ⟨z, hz⟩⟩).1 = _
    rw [← he, LinearEquiv.symm_apply_apply]
    rfl
  · intro f hf
    obtain ⟨b, hper, _, _⟩ := hf
    let k : Fin d := ⟨0, hd⟩
    have hp : f ∈ P := Submodule.subset_span ⟨b k, b.ne_zero k, hper k⟩
    let z : C × P := (0, ⟨f, hp⟩)
    have hz : F z = f := by
      change 0 + f = f
      simp
    refine ⟨⟨z, hz⟩, ?_⟩
    have he : e z = ⟨f, ⟨z, hz⟩⟩ := Subtype.ext hz
    change compactIntegral _ (e.symm ⟨f, ⟨z, hz⟩⟩).1 = 0
    rw [← he, LinearEquiv.symm_apply_apply]
    exact map_zero _
