import OMAStatements.S_mo_398487

-- Problem: Topology on the hom space between profinite groups
-- Upstream: formal-conjectures statements/mo-398487.lean:0 (declaration OMA.S_mo_398487.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.MO398487

open Filter Set Topology OMA.S_mo_398487

universe u

theorem restriction_injective {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {s : Finset A} (hs : Generates s) :
    Function.Injective (fun (f : A →ₜ* B) (x : (↑s : Set A)) => f x.1) := by
  intro f g h
  have agree : Set.EqOn f g (Subgroup.closure (s : Set A)) :=
    MonoidHom.eqOn_closure (f := f.toMonoidHom) (g := g.toMonoidHom)
      (fun x hx => congrFun h ⟨x, hx⟩)
  exact DFunLike.coe_injective (f.continuous.ext_on hs g.continuous agree)

theorem eventually_maps_into {G H : ProfiniteGrp.{u}} {s : Finset G}
    (hs : Generates s) {V : Set H} (hv : IsOpen V) (h1 : (1 : H) ∈ V) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ f : G →ₜ* H, f x ∈ V := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv h1
  let Q := H ⧸ N.toSubgroup
  let : Finite Q := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let : DiscreteTopology Q := QuotientGroup.discreteTopology_iff.mpr N.isOpen
  let : Finite (G →ₜ* Q) := Finite.of_injective _ (restriction_injective (B := Q) hs)
  have all_kernels : ∀ᶠ x in 𝓝 (1 : G), ∀ g : G →ₜ* Q, g x = 1 := by
    rw [Filter.eventually_all]
    intro g
    exact (isOpen_discrete ({1} : Set Q)).preimage g.continuous |>.mem_nhds (by simp)
  let quotient : H →ₜ* Q := ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩
  filter_upwards [all_kernels] with x hx f
  exact hN ((QuotientGroup.eq_one_iff _).mp (hx (quotient.comp f)))

theorem compact_hom {G H : ProfiniteGrp.{u}} {s : Finset G} (hs : Generates s) :
    CompactSpace (G →ₜ* H) := by
  let := IsTopologicalGroup.rightUniformSpace H
  have equicont : Equicontinuous (fun f : G →ₜ* H => (f : G → H)) := by
    apply equicontinuous_of_equicontinuousAt_one (fun f : G →ₜ* H => f)
    rw [(nhds_basis_opens (1 : H)).uniformity_of_nhds_one.equicontinuousAt_iff_right]
    intro V hV
    simpa only [Function.comp_apply, mem_ofPred_eq, map_one, div_one] using
      eventually_maps_into hs hV.2 hV.1
  let compacts : Set (Set G) := {K | IsCompact K}
  have covers : ⋃₀ compacts = univ :=
    eq_univ_of_forall fun x => mem_sUnion.mpr ⟨univ, isCompact_univ, mem_univ x⟩
  let := UniformOnFun.t2Space_of_covering (β := H) covers
  have uniform_embedding : IsUniformEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(G, H) → UniformOnFun G H compacts) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
  have h_embed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(G, H) → UniformOnFun G H compacts) :=
    ⟨uniform_embedding.isEmbedding, uniform_embedding.isUniformInducing.isComplete_range.isClosed⟩
  have h_hom := h_embed.comp (ContinuousMonoidHom.isClosedEmbedding_toContinuousMap G H)
  refine ArzelaAscoli.compactSpace_of_isClosedEmbedding (𝔖 := compacts)
    (fun _ hK => hK) h_hom (fun K _ => equicont.equicontinuousOn K) ?_
  exact fun _ _ _ _ => ⟨univ, isCompact_univ, fun _ => mem_univ _⟩

theorem finitely_generated {G H : ProfiniteGrp.{u}} {s : Finset G} (hs : Generates s) :
    CompactSpace (G →ₜ* H) ∧ T2Space (G →ₜ* H) ∧
      TotallyDisconnectedSpace (G →ₜ* H) ∧ IsClosedEmbedding (restrictHom (H := H) s) := by
  let := compact_hom (H := H) hs
  have continuous_restriction : Continuous (restrictHom (H := H) s) :=
    continuous_pi fun x => continuous_eval_const x.1
  have embedding := continuous_restriction.isClosedEmbedding (restriction_injective hs)
  exact ⟨inferInstance, inferInstance,
    embedding.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _), embedding⟩

def coordinate {B : Type*} [Group B] [TopologicalSpace B] (i : ℕ) :
    (ℕ → B) →ₜ* B where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

def assemble {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] (f : ℕ → A →ₜ* B) :
    A →ₜ* (ℕ → B) where
  toFun x i := f i x
  map_one' := funext fun i => map_one (f i)
  map_mul' x y := funext fun i => map_mul (f i) x y
  continuous_toFun := continuous_pi fun i => (f i).continuous

theorem continuous_assemble {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [LocallyCompactSpace A] :
    Continuous (assemble (A := A) (B := B)) := by
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  exact continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).eval continuous_snd

theorem discrete_hom {A B : Type*} [Group A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [DiscreteTopology B] :
    DiscreteTopology (A →ₜ* B) := by
  apply discreteTopology_of_isOpen_singleton_one
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := A) isCompact_univ
      (isOpen_discrete ({(1 : B)} : Set B))).preimage
    (ContinuousMonoidHom.isInducing_toContinuousMap A B).continuous
  convert h using 1
  ext f
  change f = 1 ↔ Set.MapsTo (⇑f) univ ({1} : Set B)
  simp only [mapsTo_univ_iff, mem_singleton_iff]
  exact ⟨fun e x => by simp [e], fun e => ContinuousMonoidHom.ext fun x => e x⟩

theorem not_locally_compact_hom {A B : Type*} [Group A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [CompactSpace A] [DiscreteTopology B]
    [Infinite (A →ₜ* B)] : ¬ LocallyCompactSpace (A →ₜ* (ℕ → B)) := by
  intro h
  let := h
  let := discrete_hom (A := A) (B := B)
  let base : ℕ → A →ₜ* B := fun _ => 1
  obtain ⟨K, hK, hK'⟩ := exists_compact_mem_nhds (assemble base)
  have preimage_mem : assemble ⁻¹' K ∈ 𝓝 base := continuous_assemble.continuousAt hK'
  rw [nhds_pi, Filter.mem_pi] at preimage_mem
  obtain ⟨s, hs, U, hU, contained⟩ := preimage_mem
  obtain ⟨i, hi⟩ := hs.exists_notMem
  let project : (A →ₜ* (ℕ → B)) → (A →ₜ* B) := fun f => (coordinate i).comp f
  have image_full : project '' K = univ := by
    refine eq_univ_of_forall fun g => ⟨assemble (Function.update base i g), ?_, ?_⟩
    · apply contained
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      change Function.update base i g j ∈ U j
      rw [Function.update_of_ne hji]
      exact mem_of_mem_nhds (hU j)
    · apply ContinuousMonoidHom.ext
      intro x
      change Function.update base i g i x = g x
      rw [Function.update_self]
  have compact_univ : IsCompact (univ : Set (A →ₜ* B)) :=
    image_full ▸ hK.image (coordinate i).continuous_comp_right
  exact (isCompact_iff_finite.mp compact_univ).not_infinite infinite_univ

theorem counterexample :
    ∃ G H : ProfiniteGrp.{0}, ¬ TopologicallyFinitelyGenerated G ∧
      ¬ LocallyCompactSpace (G →ₜ* H) := by
  let B := Multiplicative (ZMod 2)
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  have coordinates_distinct : Function.Injective (coordinate (B := B)) := by
    intro i j e
    by_contra hij
    let x : ℕ → B := Function.update (fun _ => 1) i (Multiplicative.ofAdd 1)
    have he : x i = x j := DFunLike.congr_fun e x
    have hn : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : B) := by decide
    have hji : j ≠ i := fun e => hij e.symm
    exact hn (by simpa only [x, Function.update_self, Function.update_of_ne hji] using he)
  let : Infinite ((ℕ → B) →ₜ* B) := Infinite.of_injective _ coordinates_distinct
  refine ⟨ProfiniteGrp.of (ℕ → B), ProfiniteGrp.of (ℕ → B), ?_,
    not_locally_compact_hom (A := ℕ → B) (B := B)⟩
  rintro ⟨s, hs⟩
  have : Finite ((ℕ → B) →ₜ* B) := Finite.of_injective _ (restriction_injective (B := B) hs)
  exact not_finite ((ℕ → B) →ₜ* B)

end OMA.MO398487

theorem OMA.solution : type_of% @OMA.S_mo_398487.main := by
  exact ⟨fun _ _ _ hs => OMA.MO398487.finitely_generated hs, OMA.MO398487.counterexample⟩
