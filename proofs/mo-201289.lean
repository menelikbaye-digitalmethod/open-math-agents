import OMAStatements.S_mo_201289

/-!
# Proof of MO 201289: Continuity and homeomorphism characterization for topological ultrapowers

Proof outline:
1. Establish the universal characterization of `ultralimitMap X μ`: for any `x : I → X`,
   `Filter.Tendsto x (μ : Filter I) (nhds (ultralimitMap X μ ⟦x⟧))`, which characterizes
   `ultralimitMap X μ ⟦x⟧` uniquely via open neighborhoods.
2. Prove `Continuous (ultralimitMap X μ)` for every compact Hausdorff space `X` and every
   ultrafilter `μ` on any index set `I`: compact Hausdorff implies regular (`RegularSpace`), so any
   open neighborhood `V` of `y = ultralimitMap X μ ⟦x⟧` contains a closed neighborhood `K` and an
   open `W ⊆ K` with `y ∈ W`; then `⟦x⟧ ∈ ultrapowerBox μ (fun _ => W) ⊆ ultralimitMap X μ ⁻¹' V`.
3. If `Finite X`, then `X` is discrete (`T1Space` + `Finite`), so `{y}` is open for every `y`,
   making `ultralimitMap X μ` bijective with inverse `a ↦ ⟦fun _ => a⟧` (automatically continuous
   on discrete `X`), hence a homeomorphism for every `I` and `μ`.
4. Conversely, if `Infinite X`, choose an injection `e : ℕ ↪ X` and the non-principal ultrafilter
   `μ = Ultrafilter.hyperfilter ℕ` (lifted to `ULift.{v} ℕ` for general universe `v`). Then `⟦e⟧`
   and the constant class `⟦fun _ => ultralimitMap X μ ⟦e⟧⟧` have the same image under
   `ultralimitMap X μ`, yet agree on at most one index (a finite set, not in `hyperfilter ℕ`), so
   `ultralimitMap X μ` is not injective and hence not a homeomorphism.
-/

namespace OMA.P_mo_201289

open OMA.S_mo_201289

universe u v

private lemma ultralimitMap_tendsto {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I : Type v} (μ : Ultrafilter I) (x : I → X) :
    Filter.Tendsto x (μ : Filter I)
      (nhds (ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x))) := by
  unfold ultralimitMap
  dsimp only [Quotient.lift_mk]
  exact Classical.choose_spec (by
    obtain ⟨y, _, hy⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ (μ.map x) (by simp)
    exact ⟨y, hy⟩ : ∃ y : X, (μ.map x : Filter X) ≤ nhds y)

private lemma ultralimitMap_char {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I : Type v} (μ : Ultrafilter I) (x : I → X) :
    (∀ U : Set X, IsOpen U →
      ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x) ∈ U →
        {j : I | x j ∈ U} ∈ μ) ∧
    (∀ y : X, (∀ U : Set X, IsOpen U → y ∈ U → {j : I | x j ∈ U} ∈ μ) →
      y = ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x)) := by
  have ht := ultralimitMap_tendsto μ x
  refine ⟨fun U hU hmem => ?_, fun y hy => ?_⟩
  · exact ht (hU.mem_nhds hmem)
  · have hty : Filter.Tendsto x (μ : Filter I) (nhds y) := by
      rw [Filter.tendsto_def]
      intro s hs
      rcases mem_nhds_iff.mp hs with ⟨U, hUs, hUopen, hyU⟩
      exact Filter.mem_of_superset (hy U hUopen hyU) (fun j hj => hUs hj)
    exact tendsto_nhds_unique hty ht

private lemma ultralimitMap_const {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I : Type v} (μ : Ultrafilter I) (a : X) :
    ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) (fun _ : I => a)) = a := by
  symm
  refine (ultralimitMap_char μ (fun _ : I => a)).2 a fun U _ haU => ?_
  have hEq : {j : I | a ∈ U} = Set.univ := Set.eq_univ_of_forall fun _ => haU
  rw [hEq]
  exact Filter.univ_mem

private lemma ultralimitMap_continuous {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {I : Type v} (μ : Ultrafilter I) :
    Continuous (ultralimitMap X μ) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  induction q using Quotient.inductionOn with
  | h x =>
    let y : X := ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x)
    have hyV : y ∈ V := hq
    have hK_ex : ∃ K : Set X, K ∈ nhds y ∧ IsClosed K ∧ K ⊆ V := by
      have hV_nhds : V ∈ nhds y := hV.mem_nhds hyV
      rcases (closed_nhds_basis y).mem_iff.mp hV_nhds with ⟨K, ⟨hK_nhds, hK_closed⟩, hKV⟩
      exact ⟨K, hK_nhds, hK_closed, hKV⟩
    rcases hK_ex with ⟨K, hK_nhds, hK_closed, hKV⟩
    rcases mem_nhds_iff.mp hK_nhds with ⟨W, hWK, hW_open, hyW⟩
    refine ⟨ultrapowerBox μ (fun _ : I => W), ?_, ?_, ?_⟩
    · intro q' hq'
      induction q' using Quotient.inductionOn with
      | h z =>
        have hzW : {j : I | z j ∈ W} ∈ μ := hq'
        have hzK : {j : I | z j ∈ K} ∈ μ := Filter.mem_of_superset hzW (fun _ hj => hWK hj)
        have hmemK : ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) z) ∈ K := by
          by_contra hnotK
          have hzKc : {j : I | z j ∈ Kᶜ} ∈ μ :=
            (ultralimitMap_char μ z).1 Kᶜ hK_closed.isOpen_compl hnotK
          have hempty : (∅ : Set I) ∈ (μ : Filter I) :=
            Filter.mem_of_superset (Filter.inter_mem hzK hzKc) (fun _ ⟨h1, h2⟩ => h2 h1)
          exact Filter.empty_notMem (μ : Filter I) hempty
        exact hKV hmemK
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨fun _ => W, fun _ => hW_open, rfl⟩
    · exact (ultralimitMap_char μ x).1 W hW_open hyW

private lemma homeomorph_of_finite {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Finite X] {I : Type v} (μ : Ultrafilter I) :
    ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ := by
  have hdisc : DiscreteTopology X := Finite.instDiscreteTopology
  let inv : X → Ultrapower X μ := fun a => Quotient.mk (ultrapowerSetoid X μ) (fun _ : I => a)
  refine ⟨
    { toFun := ultralimitMap X μ
      invFun := inv
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          let y : X := ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x)
          have hy_open : IsOpen ({y} : Set X) := isOpen_discrete _
          have hmem : {j : I | x j ∈ ({y} : Set X)} ∈ μ :=
            (ultralimitMap_char μ x).1 {y} hy_open rfl
          apply Quotient.sound
          exact Filter.mem_of_superset hmem (fun _ hj => hj.symm)
      right_inv := fun a => ultralimitMap_const μ a
      continuous_toFun := ultralimitMap_continuous μ
      continuous_invFun := continuous_of_discreteTopology }, rfl⟩

private lemma finite_of_homeomorph_map_hyperfilter {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {I : Type v} (f : ℕ → I) (g : I → ℕ)
    (hgf : ∀ n : ℕ, g (f n) = n)
    (h : ∃ e : Ultrapower X ((Filter.hyperfilter ℕ).map f) ≃ₜ X,
      (e : Ultrapower X ((Filter.hyperfilter ℕ).map f) → X) =
        ultralimitMap X ((Filter.hyperfilter ℕ).map f)) :
    Finite X := by
  by_contra hnotfin
  have hinf : Infinite X := not_finite_iff_infinite.mp hnotfin
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  let μ : Ultrafilter I := (Filter.hyperfilter ℕ).map f
  obtain ⟨e, he⟩ := h
  let x : I → X := fun j => emb (g j)
  let y : X := ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x)
  have heq_img :
      ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x) =
        ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) (fun _ : I => y)) := by
    rw [ultralimitMap_const]
  have hinj : Function.Injective (ultralimitMap X μ) := by
    rw [← he]
    exact e.injective
  have hq : Quotient.mk (ultrapowerSetoid X μ) x =
      Quotient.mk (ultrapowerSetoid X μ) (fun _ : I => y) := hinj heq_img
  have hrel : {j : I | emb (g j) = y} ∈ μ := Quotient.exact hq
  have hnat : {n : ℕ | emb n = y} ∈ Filter.hyperfilter ℕ := by
    simpa only [μ, Ultrafilter.mem_map, Set.preimage_ofPred_eq, hgf] using hrel
  have hfin : {n : ℕ | emb n = y}.Finite := by
    refine Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ => ?_
    exact emb.injective (hn₁.trans hn₂.symm)
  exact Filter.notMem_hyperfilter_of_finite hfin hnat

private lemma main_proof :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ (I : Type v) (μ : Ultrafilter I) (x : I → X),
        (∀ U : Set X, IsOpen U →
          ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x) ∈ U →
            {j : I | x j ∈ U} ∈ μ) ∧
        (∀ y : X, (∀ U : Set X, IsOpen U → y ∈ U → {j : I | x j ∈ U} ∈ μ) →
          y = ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x))) ∧
      (∀ (I : Type v) (μ : Ultrafilter I), Continuous (ultralimitMap X μ)) ∧
      ((∀ (I : Type v) (μ : Ultrafilter I),
          ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ) ↔ Finite X) ∧
      ((∀ (μ : Ultrafilter ℕ),
          ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ) ↔ Finite X) := by
  intro X _ _ _
  refine ⟨fun I μ x => ultralimitMap_char μ x, fun I μ => ultralimitMap_continuous μ, ?_, ?_⟩
  · constructor
    · intro hall
      exact finite_of_homeomorph_map_hyperfilter ULift.up ULift.down (fun _ => rfl)
        (hall (ULift.{v} ℕ) ((Filter.hyperfilter ℕ).map ULift.up))
    · intro hfin I μ
      exact @homeomorph_of_finite X _ _ _ hfin I μ
  · constructor
    · intro hnat
      exact finite_of_homeomorph_map_hyperfilter (id : ℕ → ℕ) id (fun _ => rfl)
        (hnat ((Filter.hyperfilter ℕ).map id))
    · intro hfin μ
      exact @homeomorph_of_finite X _ _ _ hfin ℕ μ

end OMA.P_mo_201289

theorem OMA.solution : type_of% @OMA.S_mo_201289.main :=
  OMA.P_mo_201289.main_proof
