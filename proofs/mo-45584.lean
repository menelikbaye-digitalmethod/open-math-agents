import OMAStatements.S_mo_45584

open Metric Set Topology
open scoped Topology Topology.Homotopy
open OMA.S_mo_45584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45584.main) := by
  intro hall
  let e : (Fin 1 → ℝ) ≃ₜ ℝ :=
    { toFun := fun t => (t 0 + 1) / 2
      invFun := fun y _ => 2 * y - 1
      left_inv := fun t => by ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; ring
      right_inv := fun y => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h0 : OpenPartialHomeomorph ℝ (AddCircle (1 : ℝ)) :=
    AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0
  let p0 : PartialEquiv (Fin 0 → ℝ) (AddCircle (1 : ℝ)) :=
    { toFun := fun _ => (0 : AddCircle (1 : ℝ))
      invFun := fun _ => ![]
      source := ball 0 1
      target := {(0 : AddCircle (1 : ℝ))}
      map_source' := fun _ _ => rfl
      map_target' := fun _ _ => by simp
      left_inv' := fun x _ => Subsingleton.elim _ _
      right_inv' := fun y hy => hy.symm }
  let p1 : PartialEquiv (Fin 1 → ℝ) (AddCircle (1 : ℝ)) :=
    e.toPartialEquiv.trans h0.toPartialEquiv
  have hball : ∀ t : Fin 1 → ℝ, t ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |t 0| < 1 := fun t => by
    rw [mem_ball_zero_iff, Pi.norm_def]
    simp
  have hp1_source : p1.source = ball 0 1 := by
    ext t
    rw [hball, PartialEquiv.trans_source]
    simp only [h0, e, mem_inter_iff, mem_preimage, AddCircle.openPartialHomeomorphCoe_source,
      abs_lt]
    have ht0 : t ∈ e.toPartialEquiv.source := trivial
    have heapp : e.toPartialEquiv t = (t 0 + 1) / 2 := rfl
    rw [heapp]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨ht0, by linarith, by linarith⟩⟩
  let cw : CWComplex (Set.univ : Set (AddCircle (1 : ℝ))) := CWComplex.mkFinite
    (Set.univ : Set (AddCircle (1 : ℝ)))
    (fun n => match n with | 0 => Unit | 1 => Unit | _ + 2 => PEmpty)
    (fun n => match n with | 0 => fun _ => p0 | 1 => fun _ => p1 | _ + 2 => PEmpty.elim)
    (by rw [Filter.eventually_atTop]
        exact ⟨2, fun n hn => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; infer_instance⟩)
    (fun n => by rcases n with _ | _ | n <;> infer_instance)
    (fun n i => by rcases n with _ | _ | n; rfl; exact hp1_source; exact PEmpty.elim i)
    (fun n i => by
      rcases n with _ | _ | n
      · exact continuousOn_const
      · change ContinuousOn (fun t : Fin 1 → ℝ => ((e t : ℝ) : AddCircle (1 : ℝ))) (closedBall 0 1)
        exact (AddCircle.continuous_mk' 1 |>.comp e.continuous).continuousOn
      · exact PEmpty.elim i)
    (fun n i => by
      rcases n with _ | _ | n
      · exact continuousOn_const
      · change ContinuousOn (fun x : AddCircle (1 : ℝ) => e.symm (h0.symm x)) p1.target
        have ht : p1.target ⊆ h0.target := fun _ hx => hx.1
        exact e.symm.continuous.comp_continuousOn (h0.continuousOn_invFun.mono ht)
      · exact PEmpty.elim i)
    (fun ⟨n, i⟩ _ ⟨m, j⟩ _ hne => by
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · exact absurd (by subsingleton) hne
      · refine Set.disjoint_left.2 fun x hx0 hx1 => ?_
        dsimp at hx0 hx1
        have h0eq : x = 0 := by simpa [p0] using hx0
        rcases hx1 with ⟨t, ht, rfl⟩
        have h1mem : p1 t ∈ p1.target := p1.map_source (hp1_source ▸ ht)
        have : p1 t ≠ 0 := by simpa [h0, p1] using h1mem.1
        exact this h0eq
      · exact PEmpty.elim j
      · refine Set.disjoint_left.2 fun x hx1 hx0 => ?_
        dsimp at hx0 hx1
        have h0eq : x = 0 := by simpa [p0] using hx0
        rcases hx1 with ⟨t, ht, rfl⟩
        have h1mem : p1 t ∈ p1.target := p1.map_source (hp1_source ▸ ht)
        have : p1 t ≠ 0 := by simpa [h0, p1] using h1mem.1
        exact this h0eq
      · exact absurd (by subsingleton) hne
      · exact PEmpty.elim j
      · exact PEmpty.elim i
      · exact PEmpty.elim i
      · exact PEmpty.elim i)
    (fun n i => by
      rcases n with _ | _ | n
      · intro x hx
        exfalso
        have : dist x (0 : Fin 0 → ℝ) = 0 := by simp [Subsingleton.elim x 0]
        simp only [mem_sphere, this] at hx
        norm_num at hx
      · intro t ht
        have hnorm : |t 0| = 1 := by
          have h1 : ‖t‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using ht
          simpa [Pi.norm_def] using h1
        have h01 : ((e t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rcases abs_eq zero_le_one |>.mp hnorm with h | h
          · have : e t = 1 := by simp [e, h]
            simp [this, AddCircle.coe_period]
          · have : e t = 0 := by simp [e, h]
            simp [this]
        refine mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨(), ⟨![], by simp, ?_⟩⟩⟩
        simpa [p1, h0, p0] using h01.symm
      · exact PEmpty.elim i)
    (by
      ext x
      simp only [mem_univ, iff_true, mem_iUnion]
      by_cases hx : x = 0
      · refine ⟨0, (), ![], by simp, ?_⟩
        simpa [p0] using hx.symm
      · have hx_t : x ∈ h0.target := by simpa [h0] using hx
        have ht : h0.symm x ∈ Ioo (0 : ℝ) 1 := by
          simpa [h0] using h0.map_target hx_t
        refine ⟨1, (), e.symm (h0.symm x), ?_, ?_⟩
        · simp only [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
            Fin.forall_fin_one, Real.norm_eq_abs, abs_le, e]
          change -1 ≤ 2 * (h0.symm x : ℝ) - 1 ∧ 2 * (h0.symm x : ℝ) - 1 ≤ 1
          rcases ht with ⟨ht0, ht1⟩
          constructor <;> linarith
        · change ((e (e.symm (h0.symm x)) : ℝ) : AddCircle (1 : ℝ)) = x
          rw [e.apply_symm_apply]
          exact h0.right_inv hx_t)
  have hskel0 : (CWComplex.skeleton (Set.univ : Set (AddCircle (1 : ℝ))) 0 :
      Set (AddCircle (1 : ℝ))) = {0} := by
    ext x
    simp only [CWComplex.skeleton, CWComplex.coe_skeletonLT, zero_add, empty_union, mem_iUnion,
      exists_prop, mem_singleton_iff]
    constructor
    · rintro ⟨m, hm, j, t, ht, rfl⟩
      have hm0 : m = 0 := by
        have : (m : ℕ∞) < 1 := hm
        norm_cast at this
        omega
      subst hm0
      rfl
    · rintro rfl
      refine ⟨0, by norm_cast, (), ![], by simp, rfl⟩
  let f0 : CellularMap (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) :=
    ⟨ContinuousMap.const _ 0, fun n x _ => by
      have h0mem : (0 : AddCircle (1 : ℝ)) ∈
          (CWComplex.skeleton (Set.univ : Set (AddCircle (1 : ℝ))) 0 : Set (AddCircle (1 : ℝ))) := by
        rw [hskel0]
        exact Set.mem_singleton 0
      exact CWComplex.skeleton_mono (by simp : (0 : ℕ∞) ≤ n) h0mem⟩
  have hsurj := (hall (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))).2 0 f0 |>.2
  let gamma : Path (f0.1) (f0.1) :=
    { toFun := fun t => ContinuousMap.const (AddCircle (1 : ℝ)) ((t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_fst)
      source' := by ext x; simp [f0]
      target' := by ext x; simp [f0, AddCircle.coe_period] }
  let gLoop : Ω^ (Fin 1) C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) (incl _ _ f0) :=
    (genLoopEquivOfUnique (Fin 1)).symm gamma
  obtain ⟨alphaQ, halpha⟩ := hsurj ⟦gLoop⟧
  obtain ⟨alpha, rfl⟩ := Quotient.exists_rep alphaQ
  obtain ⟨H⟩ := Quotient.exact halpha
  let ev0 : C(C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)), AddCircle (1 : ℝ)) :=
    ⟨fun f => f 0, by fun_prop⟩
  have hcell0 : ∀ (g : CellularMap (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))), g.1 0 = 0 := by
    intro g
    have h0mem : (0 : AddCircle (1 : ℝ)) ∈
        (CWComplex.skeleton (Set.univ : Set (AddCircle (1 : ℝ))) ((0 : ℕ) : ℕ∞) :
          Set (AddCircle (1 : ℝ))) := by
      simp only [Nat.cast_zero]
      rw [hskel0]
      exact Set.mem_singleton 0
    have hg := g.2 0 h0mem
    simp only [Nat.cast_zero] at hg
    rw [hskel0] at hg
    exact hg
  let fLeft : C(unitInterval, AddCircle (1 : ℝ)) :=
    ContinuousMap.const unitInterval (0 : AddCircle (1 : ℝ))
  let fRight : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t : unitInterval => ((t : ℝ) : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩
  have hhomRel : fLeft.HomotopicRel fRight {0, 1} := by
    refine ⟨{
      toFun := fun p => ev0 (H (p.1, fun _ => p.2))
      continuous_toFun := by
        refine ev0.continuous.comp (H.continuous.comp (Continuous.prodMk continuous_fst ?_))
        exact continuous_pi fun _ => continuous_snd
      map_zero_left := fun t => by
        change (H (0, fun _ => t)).1 0 = 0
        rw [H.apply_zero]
        exact hcell0 (alpha (fun _ => t))
      map_one_left := fun t => by
        change (H (1, fun _ => t)).1 0 = ((t : ℝ) : AddCircle (1 : ℝ))
        rw [H.apply_one]
        rfl
      prop' := fun t s hs => by
        change (H (t, fun _ => s)).1 0 = 0
        have hbd : (fun _ : Fin 1 => s) ∈ Cube.boundary (Fin 1) := ⟨0, hs⟩
        rw [H.eq_fst _ hbd]
        exact hcell0 (alpha (fun _ => s)) }⟩
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have hfL0 : fLeft 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := rfl
  have hfR0 : fRight 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    change (((0 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    simp
  have hlift := cov.liftPath_apply_one_eq_of_homotopicRel hhomRel (0 : ℝ) hfL0 hfR0
  have hl1 : cov.liftPath fLeft (0 : ℝ) hfL0 =
      ContinuousMap.const unitInterval (0 : ℝ) :=
    ((cov.eq_liftPath_iff' hfL0).mpr ⟨rfl, rfl⟩).symm
  have hl2 : cov.liftPath fRight (0 : ℝ) hfR0 =
      ⟨fun t : unitInterval => (t : ℝ), continuous_subtype_val⟩ :=
    ((cov.eq_liftPath_iff' hfR0).mpr ⟨rfl, rfl⟩).symm
  rw [hl1, hl2] at hlift
  simp at hlift
