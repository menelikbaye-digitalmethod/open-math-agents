import OMAStatements.S_mo_113790

/- References:
Qingping Zeng, Fredholm theory on Frechet spaces, 2012. https://mathoverflow.net/q/113790
John B. Conway, A Course in Functional Analysis, 2nd edition, 1990, Fréchet open mapping theorem.
https://doi.org/10.1007/978-1-4757-4383-8
-/

-- Problem: mo-113790 (statement written in this run, statements/mo-113790.lean)
-- Credit: @julianibarz

namespace OMA.Mo113790

open Function
open OMA.S_mo_113790

section Algebra

variable {K X Y Z : Type} [DivisionRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

theorem finite_of_ker_range (f : X →ₗ[K] Y)
    [FiniteDimensional K f.ker] [FiniteDimensional K f.range] :
    FiniteDimensional K X := by
  let : FiniteDimensional K (X ⧸ f.ker) := f.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient f.ker

-- Rank-nullity along the kernel-cokernel sequence of the composite.
theorem composition_dimensions (t : X →ₗ[K] Y) (s : Y →ₗ[K] Z)
    [FiniteDimensional K t.ker] [FiniteDimensional K s.ker] :
    FiniteDimensional K (s.comp t).ker ∧
      (FiniteDimensional K (Z ⧸ (s.comp t).range) ↔
        FiniteDimensional K (Y ⧸ t.range) ∧ FiniteDimensional K (Z ⧸ s.range)) ∧
      (FiniteDimensional K (Z ⧸ (s.comp t).range) →
        Module.finrank K (s.comp t).ker + Module.finrank K (Y ⧸ t.range) +
          Module.finrank K (Z ⧸ s.range) =
        Module.finrank K t.ker + Module.finrank K s.ker +
          Module.finrank K (Z ⧸ (s.comp t).range)) := by
  let a := t.range
  let b := s.ker
  let c := (s.comp t).range
  let d := s.range
  let k := (s.comp t).ker
  -- The middle maps of the sequence are restrictions or maps on quotients.
  let f := t.comp k.subtype
  let j := a.mkQ.comp b.subtype
  have hk : k = b.comap t := LinearMap.ker_comp _ _
  have hc : c = a.map s := LinearMap.range_comp _ _
  have hf_range : f.range = a ⊓ b := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hk, Submodule.map_comap_eq]
  have hf_ker : f.ker.map k.subtype = t.ker := by
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, inf_eq_right.mpr]
    intro x hx
    rw [hk]
    change t x ∈ s.ker
    rw [LinearMap.mem_ker.mp hx]
    exact b.zero_mem
  have hj_ker : j.ker.map b.subtype = a ⊓ b := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_subtype, inf_comm]
  have hj_range : j.range = b.map a.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hca : c ≤ d := by
    rw [hc]
    exact le_trans (Submodule.map_mono le_top) (by rw [Submodule.map_top])
  let g := a.mapQ c s (by rw [hc]; exact Submodule.le_comap_map s a)
  let q := Submodule.factor hca
  have hg_ker : g.ker = j.range := by
    rw [Submodule.ker_mapQ, hc, Submodule.comap_map_eq, Submodule.map_sup, hj_range]
    have hbot : a.map a.mkQ = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ a.mkQ.ker := by rwa [Submodule.ker_mkQ]
      simp [LinearMap.mem_ker.mp hx']
    simp [hbot, b]
  have hq_ker : q.ker = g.range := by
    change (c.mapQ d (LinearMap.id : Z →ₗ[K] Z) _).ker = _
    rw [Submodule.ker_mapQ, Submodule.comap_id, Submodule.range_mapQ]
  let ef := (k.equivSubtypeMap f.ker).trans (LinearEquiv.ofEq _ _ hf_ker)
  let ej := (b.equivSubtypeMap j.ker).trans (LinearEquiv.ofEq _ _ hj_ker)
  let : FiniteDimensional K f.ker := ef.symm.finiteDimensional
  let : FiniteDimensional K f.range := by
    rw [hf_range]
    exact ej.finiteDimensional
  let : FiniteDimensional K k := finite_of_ker_range f
  let : FiniteDimensional K g.ker := by
    rw [hg_ker]
    infer_instance
  have hfin : FiniteDimensional K (Z ⧸ c) ↔
      FiniteDimensional K (Y ⧸ a) ∧ FiniteDimensional K (Z ⧸ d) := by
    constructor
    · intro h
      let _ := h
      have : FiniteDimensional K g.range := inferInstance
      have : FiniteDimensional K q.range := inferInstance
      exact ⟨finite_of_ker_range g, FiniteDimensional.of_surjective q
        (Submodule.factor_surjective hca)⟩
    · rintro ⟨h₁, h₂⟩
      let _ := h₁
      let _ := h₂
      let : FiniteDimensional K q.ker := by
        rw [hq_ker]
        infer_instance
      exact finite_of_ker_range q
  refine ⟨inferInstance, hfin, ?_⟩
  intro h
  let _ := h
  let _ := (hfin.mp h).1
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := j.finrank_range_add_finrank_ker
  have h₃ := g.finrank_range_add_finrank_ker
  have h₄ := q.finrank_range_add_finrank_ker
  have hq_rank' : Module.finrank K q.range = Module.finrank K (Z ⧸ d) := by
    exact (LinearEquiv.ofBijective q.range.subtype
      ⟨Subtype.val_injective, fun x => by
        obtain ⟨z, rfl⟩ := Submodule.factor_surjective hca x
        exact ⟨⟨q z, LinearMap.mem_range_self q z⟩, rfl⟩⟩).finrank_eq
  rw [ef.finrank_eq, hf_range, ← ej.finrank_eq] at h₁
  rw [hg_ker] at h₃
  rw [hq_ker, hq_rank'] at h₄
  change Module.finrank K k + Module.finrank K (Y ⧸ a) + Module.finrank K (Z ⧸ d) =
    Module.finrank K t.ker + Module.finrank K b + Module.finrank K (Z ⧸ c)
  omega

end Algebra

end OMA.Mo113790

namespace OMA.Mo113790

open Function Filter Set Topology
open scoped Pointwise

section Topology

variable {K E F : Type} [RCLike K]
  [AddCommGroup E] [Module K E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul K E]
  [AddCommGroup F] [Module K F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul K F]

-- Baire category gives a neighborhood of zero in the closure of the image.
theorem closure_image_mem_nhds_zero [BaireSpace F] (f : E →L[K] F)
    (hf : Surjective f) (U : Set E) (hU : U ∈ 𝓝 0) :
    closure (f '' U) ∈ 𝓝 (0 : F) := by
  obtain ⟨V, hV, hadd⟩ := exists_nhds_zero_half hU
  let W : Set E := V ∩ (fun x : E => -x) ⁻¹' V
  have hW : W ∈ 𝓝 0 := inter_mem hV (by simpa using
    (continuous_neg.continuousAt (x := (0 : E))).preimage_mem_nhds (by simpa using hV))
  let c : K := RCLike.ofReal (1 / 2)
  have hc : c ≠ 0 := by
    intro h
    have hh := congrArg RCLike.re h
    norm_num [c] at hh
  have hnorm : ‖c‖ < 1 := by norm_num [c, RCLike.norm_ofReal]
  let D := closure (f '' W)
  let Dn (n : ℕ) := (fun y : F => c ^ n • y) ⁻¹' D
  have hcover : ⋃ n, Dn n = univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hf y
    have ht : Tendsto (fun n : ℕ => c ^ n • x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).smul
        (tendsto_const_nhds (x := x))
    obtain ⟨n, hn⟩ := (ht.eventually hW).exists
    exact mem_iUnion.mpr ⟨n, subset_closure ⟨c ^ n • x, hn, by simp⟩⟩
  have hclosed (n : ℕ) : IsClosed (Dn n) :=
    isClosed_closure.preimage (continuous_const_smul (c ^ n))
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let e : F ≃ₜ F := Homeomorph.smulOfNeZero (c ^ n) (pow_ne_zero n hc)
  let O := e '' interior (Dn n)
  have hO : IsOpen O := e.isOpenMap _ isOpen_interior
  have hzO : e z ∈ O := ⟨z, hz, rfl⟩
  have hOD : O ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    exact (interior_subset : interior (Dn n) ⊆ Dn n) hw
  have hdiff (a b : F) (ha : a ∈ D) (hb : b ∈ D) : a - b ∈ closure (f '' U) := by
    have hab : (a, b) ∈ closure ((f '' W) ×ˢ (f '' W)) := by
      rw [closure_prod_eq]
      exact ⟨ha, hb⟩
    have hs : Continuous (fun p : F × F => p.1 - p.2) :=
      continuous_fst.sub continuous_snd
    apply closure_mono _ (image_closure_subset_closure_image hs ⟨(a,b), hab, rfl⟩)
    rintro _ ⟨⟨r, t⟩, ⟨⟨u, hu, hur⟩, ⟨v, hv, hvt⟩⟩, rfl⟩
    exact ⟨u - v, by simpa only [sub_eq_add_neg] using hadd u hu.1 (-v) hv.2, by rw [f.map_sub, hur, hvt]⟩
  have hnh : (fun w : F => w + e z) ⁻¹' O ∈ 𝓝 (0 : F) := by
    have hh := (continuous_id.add continuous_const :
      Continuous (fun w : F => w + e z)).continuousAt (x := (0 : F))
    exact hh.preimage_mem_nhds (hO.mem_nhds (by simpa using hzO))
  apply mem_of_superset hnh
  intro w hw
  simpa using hdiff (w + e z) (e z) (hOD hw) (hOD hzO)

theorem baire_of_complete
    {G : Type} [AddCommGroup G] [u : UniformSpace G] [IsUniformAddGroup G]
    [CompleteSpace G] [FirstCountableTopology G] : BaireSpace G := by
  let : (uniformity G).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace G := UniformSpace.pseudoMetricSpace G
  exact BaireSpace.of_completelyPseudoMetrizable

-- Successive corrections converge in the complete domain.
theorem frechet_open_map [FirstCountableTopology E] [CompleteSpace E]
    [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
    (f : E →L[K] F) (hf : Surjective f) : IsOpenMap f := by
  let : BaireSpace F := baire_of_complete
  obtain ⟨A, hA, hadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  obtain ⟨B, hB, _⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro U hU
  rcases Filter.mem_map.mp hU with hU
  obtain ⟨C, hC, hhalf⟩ := exists_nhds_zero_half hU
  have hCU : closure C ⊆ f ⁻¹' U := by
    intro p hp
    have hnh : (fun z : E => p - z) ⁻¹' C ∈ 𝓝 p :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hC)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hp _ hnh
    simpa using hhalf (p - z) hz z hz'
  obtain ⟨N, -, hNC⟩ := hA.1.mem_iff.mp hC
  let V (n : ℕ) := closure (f '' A (N + n + 1)) ∩ B n
  have hV (n : ℕ) : V n ∈ 𝓝 (0 : F) :=
    inter_mem (closure_image_mem_nhds_zero f hf _ (hA.mem _)) (hB.mem _)
  have hW : V 0 ⊆ U := by
    intro y hy
    have step (n : ℕ) (x : E) (hx : y - f x ∈ V n) :
        ∃ w ∈ A (N + n + 1), y - f (x + w) ∈ V (n + 1) := by
      have hh : Continuous (fun z : F => y - f x - z) := continuous_const.sub continuous_id
      have hnh : (fun z : F => y - f x - z) ⁻¹' V (n + 1) ∈ 𝓝 (y - f x) :=
        hh.continuousAt.preimage_mem_nhds (by simpa using hV (n + 1))
      obtain ⟨_, hz, w, hw, rfl⟩ := mem_closure_iff_nhds.mp hx.1 _ hnh
      change y - f x - f w ∈ V (n + 1) at hz
      exact ⟨w, hw, by simpa only [f.map_add, ← sub_sub] using hz⟩
    let x' (n : ℕ) : {x : E // y - f x ∈ V n} :=
      Nat.rec (motive := fun n => {x : E // y - f x ∈ V n})
        ⟨0, by simpa using hy⟩
        (fun n p =>
          let h := step n p.1 p.2
          ⟨p.1 + Classical.choose h, (Classical.choose_spec h).2⟩) n
    let x (n : ℕ) := (x' n).1
    have hx0 : x 0 = 0 := rfl
    have hstep (n : ℕ) : x (n + 1) - x n ∈ A (N + n + 1) := by
      change (x' n).1 + Classical.choose (step n (x' n).1 (x' n).2) - (x' n).1 ∈ _
      simpa using (Classical.choose_spec (step n (x' n).1 (x' n).2)).1
    have htail (k n : ℕ) : x (n + k) - x n ∈ A (N + n) := by
      induction k generalizing n with
      | zero => simpa using mem_of_mem_nhds (hA.mem (N + n))
      | succ k ih =>
        have hk := ih (n + 1)
        rw [show n + 1 + k = n + (k + 1) by omega, ← Nat.add_assoc] at hk
        have he : x (n + (k + 1)) - x n =
            (x (n + (k + 1)) - x (n + 1)) + (x (n + 1) - x n) := by abel
        rw [he]
        exact hadd (N + n) (Set.add_mem_add hk (hstep n))
    have htail' (n m : ℕ) (hnm : n ≤ m) : x m - x n ∈ A (N + n) := by
      simpa [Nat.add_sub_of_le hnm] using htail (m - n) n
    have hCauchy : CauchySeq x := by
      rw [cauchySeq_iff, uniformity_eq_comap_nhds_zero]
      intro D hD
      obtain ⟨W, hW, hWD⟩ := Filter.mem_comap.mp hD
      have hWneg : (fun p : E => -p) ⁻¹' W ∈ 𝓝 (0 : E) :=
        continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hW)
      obtain ⟨M, -, hM⟩ := hA.1.mem_iff.mp (inter_mem hW hWneg)
      refine ⟨M, fun n hn m hm => hWD ?_⟩
      change x m - x n ∈ W
      rcases le_total n m with h | h
      · exact (hM (hA.antitone (by omega : M ≤ N + n) (htail' n m h))).1
      · have hh := (hM (hA.antitone (by omega : M ≤ N + m) (htail' m n h))).2
        change -(x n - x m) ∈ W at hh
        simpa using hh
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hpC : p ∈ closure C := isClosed_closure.mem_of_tendsto hp
      (Eventually.of_forall fun n => subset_closure (hNC (by simpa [hx0] using htail n 0)))
    have hr : Tendsto (fun n => y - f (x n)) atTop (𝓝 0) := by
      apply hB.1.tendsto_right_iff.mpr
      intro i _
      exact eventually_atTop.mpr ⟨i, fun n hn => hB.antitone hn (x' n).2.2⟩
    have heq : y - f p = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.sub (f.continuous.continuousAt.tendsto.comp hp)) hr
    have hpu : f p ∈ U := hCU hpC
    rwa [← sub_eq_zero.mp heq] at hpu
  exact mem_of_superset (hV 0) hW

end Topology

end OMA.Mo113790
namespace OMA.Mo113790

open Function Set Topology OMA.S_mo_113790

theorem isClosed_comp_range
    {K Y Z : Type} [RCLike K]
    [AddCommGroup Y] [Module K Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousSMul K Y] [CompleteSpace Y] [FirstCountableTopology Y]
    [AddCommGroup Z] [Module K Z] [UniformSpace Z] [IsUniformAddGroup Z]
    [ContinuousSMul K Z] [CompleteSpace Z] [FirstCountableTopology Z] [T2Space Z]
    (s : Y →L[K] Z) (a : Submodule K Y)
    (ha : IsClosed (a : Set Y)) (hs : IsClosed ((s : Y →ₗ[K] Z).range : Set Z))
    [FiniteDimensional K (s : Y →ₗ[K] Z).ker] :
    IsClosed (a.map (s : Y →ₗ[K] Z) : Set Z) := by
  let g := s.rangeRestrict
  have hg : Surjective g := (s : Y →ₗ[K] Z).surjective_rangeRestrict
  let : CompleteSpace (s : Y →ₗ[K] Z).range := hs.isComplete.completeSpace_coe
  let : IsUniformAddGroup (s : Y →ₗ[K] Z).range :=
    IsUniformInducing.isUniformAddGroup (s : Y →ₗ[K] Z).range.subtype ⟨rfl⟩
  let : FirstCountableTopology (s : Y →ₗ[K] Z).range :=
    IsInducing.subtypeVal.firstCountableTopology
  let : T2Space (s : Y →ₗ[K] Z).range := IsEmbedding.subtypeVal.t2Space
  have ho := frechet_open_map g hg
  -- The preimage of the image of a is the sum of a and the kernel.
  let D : Set (s : Y →ₗ[K] Z).range := Subtype.val ⁻¹' (a.map (s : Y →ₗ[K] Z) : Set Z)
  have hpre : g ⁻¹' D = ((a ⊔ (s : Y →ₗ[K] Z).ker : Submodule K Y) : Set Y) := by
    change ((a.map (s : Y →ₗ[K] Z)).comap (s : Y →ₗ[K] Z) : Set Y) = _
    rw [Submodule.comap_map_eq]
  have hD : IsClosed D := by
    have hcl : IsClosed (g ⁻¹' D) := by
      rw [hpre]
      exact a.isClosed_sup_finiteDimensional _ ha
    have hop := ho (g ⁻¹' Dᶜ) (by simpa only [Set.preimage_compl] using hcl.isOpen_compl)
    rw [Set.image_preimage_eq _ hg] at hop
    simpa only [compl_compl] using (isClosed_compl_iff.mpr hop)
  have himage : Subtype.val '' D = (a.map (s : Y →ₗ[K] Z) : Set Z) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g y, ⟨y, hy, rfl⟩, rfl⟩
  rw [← himage]
  exact hs.isClosedMap_subtype_val _ hD

section Index

variable {K E F : Type} [RCLike K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

theorem index_of_finite (f : E →L[K] F)
    (h : FiniteDimensional K (F ⧸ (f : E →ₗ[K] F).range)) :
    upperSemiFredholmIndex f =
      (((Module.finrank K (f : E →ₗ[K] F).ker : ℤ) -
        Module.finrank K (F ⧸ (f : E →ₗ[K] F).range) : ℤ) : WithBot ℤ) := by
  unfold upperSemiFredholmIndex
  rw [if_pos h]

theorem index_of_infinite (f : E →L[K] F)
    (h : ¬ FiniteDimensional K (F ⧸ (f : E →ₗ[K] F).range)) :
    upperSemiFredholmIndex f = ⊥ := by
  unfold upperSemiFredholmIndex
  rw [if_neg h]

end Index

end OMA.Mo113790

open OMA.S_mo_113790 OMA.Mo113790

theorem OMA.solution : type_of% @OMA.S_mo_113790.main := by
  intro K _ X _ _ _ _ _ _ _ _ _ _ _
    Y _ _ _ _ _ _ _ _ _ _ _
    Z _ _ _ _ _ _ _ _ _ _ _ T S hT hS
  classical
  let t : X →ₗ[K] Y := T
  let s : Y →ₗ[K] Z := S
  let : FiniteDimensional K t.ker := hT.1
  let : FiniteDimensional K s.ker := hS.1
  obtain ⟨hker, hfin, hdim⟩ := composition_dimensions t s
  refine ⟨⟨hker, ?_⟩, ?_⟩
  · change IsClosed ((s.comp t).range : Set Z)
    rw [LinearMap.range_comp]
    exact isClosed_comp_range S t.range hT.2 hS.2
  · by_cases hc : FiniteDimensional K (Z ⧸ (s.comp t).range)
    · obtain ⟨ht, hs⟩ := hfin.mp hc
      have hd := hdim hc
      have he :
          (Module.finrank K (s.comp t).ker : ℤ) - Module.finrank K (Z ⧸ (s.comp t).range) =
          ((Module.finrank K s.ker : ℤ) - Module.finrank K (Z ⧸ s.range)) +
          ((Module.finrank K t.ker : ℤ) - Module.finrank K (Y ⧸ t.range)) := by omega
      rw [index_of_finite (S.comp T) hc, index_of_finite S hs, index_of_finite T ht,
        ← WithBot.coe_add]
      exact congrArg (fun z : ℤ => (z : WithBot ℤ)) he
    · rw [index_of_infinite (S.comp T) hc]
      by_cases ht : FiniteDimensional K (Y ⧸ t.range)
      · have hs : ¬ FiniteDimensional K (Z ⧸ s.range) :=
          fun hs => hc (hfin.mpr ⟨ht, hs⟩)
        simp [index_of_infinite S hs]
      · simp [index_of_infinite T ht]
