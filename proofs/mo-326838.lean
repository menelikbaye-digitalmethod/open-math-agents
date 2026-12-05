import OMAStatements.S_mo_326838

/-!
A disproof. Take `F = c₀` (here `ZeroAtInftyContinuousMap ℕ ℝ` with the sup norm), `E` its
continuous dual, and `f L y = L y`. Let `Y` be the sequences in `c₀` with values in `[0, 1]`, and
`X` the closure of the functionals of norm at most one that are eventually equal to one on the
indicators of `{0, ..., M}`. Every coordinate evaluation lies in `X`, so for each `y` the infimum
over `X` is at most `inf_n y n`, which is `0` since `y` tends to zero. Every `L` in `X` is within
`1/2` of a functional that is one on some indicator in `Y`, so the supremum over `Y` is at least
`1/2`. Both sets are closed, convex and bounded; neither is compact, since each contains a sequence
with pairwise distances at least one.
-/

namespace OMA.Mo326838

open Filter Topology

abbrev F := ZeroAtInftyContinuousMap ℕ ℝ
abbrev E := F →L[ℝ] ℝ

lemma abs_apply_le (y : F) (n : ℕ) : |y n| ≤ ‖y‖ := by
  have h : ‖y.toBCF n‖ ≤ ‖y.toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm _ n
  simpa [Real.norm_eq_abs] using h

/-- The indicator of a finite set of indices, as an element of `c₀`. -/
noncomputable def bump (S : Finset ℕ) : F where
  toFun i := if i ∈ S then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop (α := ℕ)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (S.sup id)] with i hi
    have : i ∉ S := fun h => absurd (Finset.le_sup (f := id) h) (not_le.2 hi)
    simp [this]

lemma bump_apply (S : Finset ℕ) (i : ℕ) : bump S i = if i ∈ S then 1 else 0 := rfl

/-- Evaluation at a coordinate. -/
noncomputable def ev (n : ℕ) : E :=
  LinearMap.mkContinuous
    { toFun := fun y => y n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun y => by simpa [Real.norm_eq_abs] using abs_apply_le y n)

lemma ev_apply (n : ℕ) (y : F) : ev n y = y n := rfl

def Y : Set F := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}

def D : Set E := {L | ‖L‖ ≤ 1 ∧ ∃ N, ∀ M, N ≤ M → L (bump (Finset.range (M + 1))) = 1}

def X : Set E := closure D

lemma norm_le_of_mem_Y {y : F} (hy : y ∈ Y) : ‖y‖ ≤ 1 := by
  show ‖y.toBCF‖ ≤ 1
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun i => ?_
  change |y i| ≤ 1
  rw [abs_le]
  exact ⟨by linarith [(hy i).1], (hy i).2⟩

lemma bump_mem_Y (S : Finset ℕ) : bump S ∈ Y := fun i => by
  rw [bump_apply]
  split_ifs <;> norm_num

lemma ev_mem_D (n : ℕ) : ev n ∈ D := by
  refine ⟨LinearMap.mkContinuous_norm_le _ zero_le_one _, n, fun M hM => ?_⟩
  rw [ev_apply, bump_apply, if_pos (Finset.mem_range.2 (by omega))]

lemma ev_mem_X (n : ℕ) : ev n ∈ X := subset_closure (ev_mem_D n)

lemma convex_D : Convex ℝ D := by
  rintro L ⟨hL, N, hN⟩ K ⟨hK, N', hN'⟩ a b ha hb hab
  refine ⟨?_, max N N', fun M hM => ?_⟩
  · have h1 : ‖a • L‖ ≤ a * ‖L‖ := by
      simpa [Real.norm_of_nonneg ha] using L.opNorm_smul_le a
    have h2 : ‖b • K‖ ≤ b * ‖K‖ := by
      simpa [Real.norm_of_nonneg hb] using K.opNorm_smul_le b
    calc ‖a • L + b • K‖ ≤ ‖a • L‖ + ‖b • K‖ := (a • L).opNorm_add_le (b • K)
      _ ≤ a * ‖L‖ + b * ‖K‖ := add_le_add h1 h2
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, hN M (le_of_max_le_left hM),
      hN' M (le_of_max_le_right hM), smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

lemma X_subset_ball : X ⊆ Metric.closedBall (0 : E) 1 :=
  closure_minimal (fun L hL => (mem_closedBall_zero_iff (a := L)).2 hL.1) Metric.isClosed_closedBall

lemma convex_Y : Convex ℝ Y := by
  intro y hy z hz a b ha hb hab i
  have h1 := hy i
  have h2 := hz i
  change 0 ≤ a * y i + b * z i ∧ a * y i + b * z i ≤ 1
  constructor <;> nlinarith

lemma isClosed_Y : IsClosed Y := by
  have hY : Y = ⋂ i, (ev i) ⁻¹' Set.Icc 0 1 := by
    ext y
    simp [Y, ev_apply]
  rw [hY]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (ev i).continuous

lemma not_isCompact_of_sep {α : Type*} [PseudoMetricSpace α] {S : Set α} (u : ℕ → α)
    (hu : ∀ n, u n ∈ S) (hsep : ∀ n m, n ≠ m → 1 ≤ dist (u n) (u m)) : ¬ IsCompact S := by
  intro hS
  obtain ⟨a, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hu
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega)
  have h2 := hsep (φ (N + 1)) (φ N) (hφ.injective.ne (by omega))
  simp only [Function.comp] at h1
  linarith

lemma not_isCompact_Y : ¬ IsCompact Y := by
  refine not_isCompact_of_sep (fun n => bump {n}) (fun n => bump_mem_Y _) fun n m hnm => ?_
  rw [dist_eq_norm (bump {n}) (bump {m})]
  have h := abs_apply_le (bump {n} - bump {m}) n
  have h' : (bump {n} - bump {m}) n = 1 := by
    change bump {n} n - bump {m} n = 1
    simp [bump_apply, hnm]
  rw [h', abs_one] at h
  exact h

lemma not_isCompact_X : ¬ IsCompact X := by
  refine not_isCompact_of_sep ev ev_mem_X fun n m hnm => ?_
  rw [dist_eq_norm (ev n) (ev m)]
  have h := (ev n - ev m).le_opNorm (bump {n})
  have hb := norm_le_of_mem_Y (bump_mem_Y {n})
  have h' : (ev n - ev m) (bump {n}) = 1 := by
    rw [ContinuousLinearMap.sub_apply, ev_apply, ev_apply]
    simp [bump_apply, Ne.symm hnm]
  rw [h', norm_one] at h
  nlinarith [(ev n - ev m).opNorm_nonneg]

lemma convex_X : Convex ℝ X :=
  @Convex.closure ℝ E _ _ _ _ _ inferInstance inferInstance D convex_D

lemma X_bdd : Bornology.IsVonNBounded ℝ X := by
  rw [NormedSpace.isVonNBounded_iff (s := X) ℝ]
  exact (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset X_subset_ball

lemma Y_bdd : Bornology.IsVonNBounded ℝ Y := by
  rw [NormedSpace.isVonNBounded_iff (s := Y) ℝ]
  refine (Metric.isBounded_closedBall (x := (0 : F)) (r := 1)).subset ?_
  intro y hy
  rw [mem_closedBall_zero_iff (a := y)]
  exact norm_le_of_mem_Y hy

end OMA.Mo326838

open Filter Topology OMA.Mo326838 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326838.main) := by
  intro h
  have key := h E F X Y convex_X convex_Y isClosed_closure isClosed_Y X_bdd Y_bdd
    not_isCompact_X not_isCompact_Y (fun x y => (x : E) (y : F))
    (fun x => ⟨x.1.continuous.comp continuous_subtype_val, x.1.toLinearMap, fun _ => rfl⟩)
    (fun y => ⟨(ContinuousLinearMap.apply ℝ ℝ y.1).continuous.comp continuous_subtype_val,
      (ContinuousLinearMap.apply ℝ ℝ y.1).toLinearMap, fun _ => rfl⟩)
  have hA : (((1 / 2 : ℝ)) : EReal) ≤
      ⨅ x : X, ⨆ y : Y, (((x : E) (y : F) : ℝ) : EReal) := by
    refine le_iInf fun x => ?_
    obtain ⟨L, hL, hd⟩ := (Metric.mem_closure_iff (α := E) (s := D) (a := (x : E))).1 x.2 (1 / 2) (by norm_num)
    obtain ⟨-, N, hN⟩ := hL
    have hv := bump_mem_Y (Finset.range (N + 1))
    have hvn := norm_le_of_mem_Y hv
    have h1 := hN N le_rfl
    have h2 := ((x : E) - L).le_opNorm (bump (Finset.range (N + 1)))
    rw [ContinuousLinearMap.sub_apply, h1, Real.norm_eq_abs] at h2
    rw [dist_eq_norm (x : E) L] at hd
    have h3 : ‖(x : E) - L‖ * ‖bump (Finset.range (N + 1))‖ ≤ ‖(x : E) - L‖ :=
      mul_le_of_le_one_right (((x : E) - L).opNorm_nonneg) hvn
    refine le_iSup_of_le ⟨bump (Finset.range (N + 1)), hv⟩ ?_
    refine EReal.coe_le_coe_iff.2 ?_
    have h4 := neg_abs_le ((x : E) (bump (Finset.range (N + 1))) - 1)
    linarith
  have hB : (⨆ y : Y, ⨅ x : X, (((x : E) (y : F) : ℝ) : EReal)) ≤ ((0 : ℝ) : EReal) := by
    refine iSup_le fun y => ?_
    have hlim : Tendsto (fun n => (y : F) n) atTop (𝓝 0) := by
      have := (y : F).zero_at_infty'
      rwa [cocompact_eq_atTop (α := ℕ)] at this
    have hlim' : Tendsto (fun n => (((y : F) n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
      EReal.tendsto_coe.2 hlim
    exact ge_of_tendsto' hlim' fun n => iInf_le_of_le ⟨ev n, ev_mem_X n⟩ le_rfl
  rw [key] at hA
  have := EReal.coe_le_coe_iff.1 (hA.trans hB)
  norm_num at this
