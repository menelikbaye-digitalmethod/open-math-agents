import OMAStatements.S_mo_353495

/-!
Source: https://mathoverflow.net/questions/353495
Credit: @Aryan-Poonacha
The question gives the sigma-compact case. In the comments, yada (2020-02-27)
suggested truncation in the discrete case and user131781 (2020-02-28) suggested
partitions of unity. Only the Lean formalization is this submission's own.
-/

open Set OMA.S_mo_353495

namespace CompactDualProof

variable {X 𝕜 : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [RCLike 𝕜]
private abbrev E (X 𝕜 : Type*) [TopologicalSpace X] [RCLike 𝕜] :=
  CompactlySupportedContinuousMap X 𝕜

private def Admissible (p : Seminorm 𝕜 (E X 𝕜)) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ f : E X 𝕜,
    (∀ x ∉ K, f x = 0) → (∀ x, ‖f x‖ ≤ 1) → p f ≤ M

private theorem norming {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (p : Seminorm 𝕜 V) (v : V) :
    ∃ L : V →ₗ[𝕜] 𝕜, (∀ u, ‖L u‖ ≤ p u) ∧ ‖L v‖ = p v := by
  classical
  by_cases hv : v = 0
  · subst v
    exact ⟨0, fun u => by simp, by simp⟩
  let c := LinearEquiv.coord 𝕜 V v hv
  let l := ((p v : ℝ) : 𝕜) • c.toLinearMap
  have h (z : Submodule.span 𝕜 ({v} : Set V)) : ‖l z‖ = p z := by
    change ‖((p v : ℝ) : 𝕜) * (c z)‖ = p (z : V)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ p v)]
    conv_rhs => rw [← LinearEquiv.coord_apply_smul 𝕜 V v hv z, map_smul_eq_mul]
    exact mul_comm _ _
  obtain ⟨L, he, hL⟩ := Module.Dual.exists_extension_of_le_seminorm _ l (p := p) (fun z => (h z).le)
  let z : Submodule.span 𝕜 ({v} : Set V) := ⟨v, Submodule.mem_span_singleton_self _⟩
  exact ⟨L, hL, (congrArg norm (he z)).trans (h z)⟩

private theorem cutoff (v : E X 𝕜) :
    ∃ h : E X 𝕜, (∀ x, ‖h x‖ ≤ 1) ∧ h * v = v := by
  obtain ⟨f, hf, hK, _, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    v.hasCompactSupport isOpen_univ (subset_univ _)
  let h : E X 𝕜 := ⟨⟨fun x => ((f x : ℝ) : 𝕜), RCLike.continuous_ofReal.comp f.continuous⟩,
    (show HasCompactSupport f from hK).comp_left (RCLike.ofReal_zero : ((0 : ℝ) : 𝕜) = 0)⟩
  refine ⟨h, fun x => ?_, ?_⟩
  · change ‖((f x : ℝ) : 𝕜)‖ ≤ 1
    simpa [RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2
  · ext x
    change ((f x : ℝ) : 𝕜) * v x = v x
    by_cases hx : x ∈ tsupport v
    · have hx' : f x = 1 := hf hx
      simp [hx']
    · simp [image_eq_zero_of_notMem_tsupport hx]

omit [T2Space X] [LocallyCompactSpace X] in
private theorem scaled_bound (p : Seminorm 𝕜 (E X 𝕜)) (hp : Admissible p)
    (v : E X 𝕜) : ∃ B : ℝ, ∀ h : E X 𝕜, (∀ x, ‖h x‖ ≤ 1) → p (h * v) ≤ B := by
  obtain ⟨M, hM⟩ := hp _ v.hasCompactSupport
  let R : ℝ := max 1 ‖v.toBoundedContinuousFunction‖
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hn : ‖(R : 𝕜)‖ = R := by simp [abs_of_pos hR]
  refine ⟨R * M, fun h hh => ?_⟩
  have hb := hM (((R : 𝕜)⁻¹) • (h * v)) (fun x hx => by
    change (R : 𝕜)⁻¹ * (h x * v x) = 0
    simp [image_eq_zero_of_notMem_tsupport hx]) (fun x => by
    change ‖(R : 𝕜)⁻¹ * (h x * v x)‖ ≤ 1
    rw [norm_mul, norm_inv, hn, inv_mul_le_iff₀ hR, mul_one, norm_mul]
    calc ‖h x‖ * ‖v x‖ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)
      _ ≤ R := by rw [one_mul]; exact (v.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_max_right 1 _))
  rwa [map_smul_eq_mul, norm_inv, hn, inv_mul_le_iff₀ hR] at hb

private theorem strong_le : strongTopology X 𝕜 ≤ inductiveLimitTopology X 𝕜 := by
  classical
  let : TopologicalSpace (E X 𝕜) := strongTopology X 𝕜
  apply le_generateFrom
  rintro _ ⟨p, hp, a, r, hr, rfl⟩
  let A : Set (E X 𝕜 →ₗ[𝕜] 𝕜) := {L | ∃ (h : E X 𝕜) (l : E X 𝕜 →ₗ[𝕜] 𝕜),
    (∀ x, ‖h x‖ ≤ 1) ∧ (∀ u, ‖l u‖ ≤ p u) ∧ L = l.comp (LinearMap.mulLeft 𝕜 h)}
  have hind : ∀ L ∈ A, ∃ M : ℝ, ∀ f : E X 𝕜, (∀ x, ‖f x‖ ≤ 1) → ‖L f‖ ≤ M := by
    rintro _ ⟨h,l,hh,hl,rfl⟩
    obtain ⟨M,hM⟩ := hp _ h.hasCompactSupport
    refine ⟨M, fun f hf => (hl _).trans (hM (h * f) (fun x hx => ?_) (fun x => ?_))⟩
    · change h x * f x = 0
      simp [image_eq_zero_of_notMem_tsupport hx]
    · change ‖h x * f x‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one₀ (hh x) (norm_nonneg _) (hf x)
  have hpt : ∀ f : E X 𝕜, ∃ M : ℝ, ∀ L ∈ A, ‖L f‖ ≤ M := by
    intro f
    obtain ⟨B,hB⟩ := scaled_bound p hp f
    refine ⟨B, ?_⟩
    rintro _ ⟨h,l,hh,hl,rfl⟩
    exact (hl _).trans (hB h hh)
  have hatt (v : E X 𝕜) : ∃ L ∈ A, ‖L v‖ = p v := by
    obtain ⟨h,hh,he⟩ := cutoff v
    obtain ⟨l,hl,hv⟩ := norming p v
    refine ⟨_, ⟨h,l,hh,hl,rfl⟩, ?_⟩
    change ‖l (h * v)‖ = p v
    rwa [he]
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  change p (y - a) < r at hy
  let d := r - p (y-a)
  have hd : 0 < d := sub_pos.mpr hy
  let V := {f : E X 𝕜 | ∃ s : ℝ, s < d ∧ ∀ L ∈ A, ‖L (f-y)‖ ≤ s}
  refine ⟨V, ?_, TopologicalSpace.GenerateOpen.basic _ ⟨A,hind,hpt,y,d,hd,rfl⟩, ?_⟩
  · rintro f ⟨s,hs,hf⟩
    obtain ⟨L,hL,he⟩ := hatt (f-y)
    have hb := hf L hL
    rw [he] at hb
    change p (f-a) < r
    calc p (f-a) = p ((f-y)+(y-a)) := by abel_nf
      _ ≤ p (f-y) + p (y-a) := map_add_le_add _ _ _
      _ < r := by dsimp [d] at hs; linarith
  · exact ⟨0, hd, fun L _ => by simp⟩


private theorem unit_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : V →ₗ[𝕜] 𝕜) (M : ℝ) (h : ∀ z : V, ‖z‖ ≤ 1 → ‖T z‖ ≤ M) :
    ∀ z : V, ‖T z‖ ≤ M * ‖z‖ := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : ‖(↑‖z‖ : 𝕜)‖ = ‖z‖ := by simp
  have he := h ((↑‖z‖ : 𝕜)⁻¹ • z) (by rw [norm_smul, norm_inv, hn, inv_mul_cancel₀ hp.ne'])
  rw [map_smul, norm_smul, norm_inv, hn, inv_mul_le_iff₀ hp] at he
  simpa [mul_comm] using he

private theorem compact_uniform (A : Set (E X 𝕜 →ₗ[𝕜] 𝕜))
    (hi : ∀ L ∈ A, ∃ M : ℝ, ∀ f : E X 𝕜, (∀ x, ‖f x‖ ≤ 1) → ‖L f‖ ≤ M)
    (hp : ∀ f : E X 𝕜, ∃ M : ℝ, ∀ L ∈ A, ‖L f‖ ≤ M)
    (K : Set X) (hK : IsCompact K) : ∃ M : ℝ, ∀ f : E X 𝕜,
    (∀ x ∉ K, f x = 0) → (∀ x, ‖f x‖ ≤ 1) → ∀ L ∈ A, ‖L f‖ ≤ M := by
  classical
  let F : Submodule 𝕜 (BoundedContinuousFunction X 𝕜) :=
    { carrier := {f | ∀ x ∉ K, f x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {f g} hf hg x hx => by change f x + g x = 0; simp [hf x hx,hg x hx]
      smul_mem' := fun c f hf x hx => by change c * f x = 0; simp [hf x hx] }
  have hc : IsClosed (F : Set (BoundedContinuousFunction X 𝕜)) := by
    have he : (F : Set (BoundedContinuousFunction X 𝕜)) = ⋂ x : {x // x ∉ K}, {f : BoundedContinuousFunction X 𝕜 | f x.val = 0} := by
      ext f
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x,hx⟩⟩
    rw [he]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_eval_const x.val) continuous_const)
  let : CompleteSpace F := hc.completeSpace_coe
  let J : F →ₗ[𝕜] E X 𝕜 :=
    { toFun := fun f => ⟨f.val.toContinuousMap, exists_compact_iff_hasCompactSupport.mp ⟨K,hK,f.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hB (l : A) : ∃ M : ℝ, ∀ z : F, ‖(l.val.comp J) z‖ ≤ M * ‖z‖ := by
    obtain ⟨M,hM⟩ := hi _ l.property
    refine ⟨M, unit_bound _ _ (fun z hz => hM (J z) (fun x => ?_))⟩
    exact (z.val.norm_coe_le_norm x).trans hz
  let g (l : A) : F →L[𝕜] 𝕜 := (l.val.comp J).mkContinuous (hB l).choose (hB l).choose_spec
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) (fun z => by
    obtain ⟨M,hM⟩ := hp (J z)
    exact ⟨M, fun l => hM l.val l.property⟩)
  refine ⟨C, fun f hf hu L hL => ?_⟩
  let z : F := ⟨f.toBoundedContinuousFunction,hf⟩
  have hz : ‖z‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr hu
  let l : A := ⟨L,hL⟩
  have h := (g l).le_opNorm z
  change ‖(g l) z‖ ≤ C
  calc ‖(g l) z‖ ≤ ‖g l‖ * ‖z‖ := h
    _ ≤ ‖g l‖ * 1 := mul_le_mul_of_nonneg_left hz (g l).opNorm_nonneg
    _ ≤ C := by simpa using hC l

private theorem inductive_le : inductiveLimitTopology X 𝕜 ≤ strongTopology X 𝕜 := by
  classical
  let : TopologicalSpace (E X 𝕜) := inductiveLimitTopology X 𝕜
  apply le_generateFrom
  rintro _ ⟨A,hi,hp,a,r,hr,rfl⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have he : {f : E X 𝕜 | ∃ s : ℝ, s < r ∧ ∀ L ∈ (∅ : Set (E X 𝕜 →ₗ[𝕜] 𝕜)), ‖L (f-a)‖ ≤ s} = univ := by
      apply eq_univ_of_forall
      intro f
      exact ⟨0,hr,by simp⟩
    rw [he]
    exact isOpen_univ
  let : Nonempty A := hA.to_subtype
  let q (l : A) := (normSeminorm 𝕜 𝕜).comp l.val
  have hb (v : E X 𝕜) : BddAbove (range fun l : A => q l v) := by
    obtain ⟨M,hM⟩ := hp v
    exact ⟨M, forall_mem_range.mpr (fun l => hM l.val l.property)⟩
  have hq := Seminorm.bddAbove_range_iff.mpr hb
  let p : Seminorm 𝕜 (E X 𝕜) := ⨆ l : A, q l
  have he (v : E X 𝕜) : p v = ⨆ l : A, q l v := Seminorm.iSup_apply hq
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨p, ?_, a, r, hr, ?_⟩
  · intro K hK
    obtain ⟨M,hM⟩ := compact_uniform A hi hp K hK
    refine ⟨M, fun f hf hu => ?_⟩
    rw [he]
    exact ciSup_le (fun l => hM f hf hu l.val l.property)
  · ext f
    change (∃ s : ℝ, s < r ∧ ∀ L ∈ A, ‖L (f-a)‖ ≤ s) ↔ p (f-a) < r
    rw [he]
    constructor
    · rintro ⟨s,hs,hs'⟩
      exact (ciSup_le (fun l : A => (show q l (f-a) ≤ s from hs' l l.property))).trans_lt hs
    · intro hs
      exact ⟨_, hs, fun L hL => le_ciSup (hb _) (⟨L,hL⟩ : A)⟩

end CompactDualProof

theorem OMA.solution : type_of% @OMA.S_mo_353495.main := by
  intro X 𝕜 _ _ _ _
  exact le_antisymm CompactDualProof.strong_le CompactDualProof.inductive_le
