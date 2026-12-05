import OMAStatements.S_mo_13479
import Mathlib

namespace MO13479

open Set Topology

abbrev E := EuclideanSpace ℝ (Fin 1)

abbrev X : Type := Option E

noncomputable def j1 : E → X := fun x => some x
noncomputable def j2 : E → X := fun x => if x = 0 then none else some x
noncomputable def p : X → E := fun x => match x with
  | none => 0
  | some a => a

noncomputable instance instTopX : TopologicalSpace X :=
  TopologicalSpace.coinduced j1 inferInstance ⊔ TopologicalSpace.coinduced j2 inferInstance

lemma isOpen_iff (U : Set X) : IsOpen U ↔ IsOpen (j1 ⁻¹' U) ∧ IsOpen (j2 ⁻¹' U) :=
  Iff.rfl

lemma p_j1 (x : E) : p (j1 x) = x := rfl

lemma p_j2 (x : E) : p (j2 x) = x := by
  by_cases h : x = 0
  · subst h; simp [j2, p]
  · simp [j2, h, p]

lemma j2_zero : j2 0 = none := by simp [j2]

lemma j2_ne {x : E} (h : x ≠ 0) : j2 x = some x := by simp [j2, h]

lemma cont_p : Continuous p := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff]
  have h1 : j1 ⁻¹' (p ⁻¹' V) = V := by ext x; simp [p_j1]
  have h2 : j2 ⁻¹' (p ⁻¹' V) = V := by ext x; simp [p_j2]
  rw [h1, h2]
  exact ⟨hV, hV⟩

lemma cont_j1 : Continuous j1 := by
  rw [continuous_def]
  intro U hU
  exact ((isOpen_iff U).1 hU).1

lemma cont_j2 : Continuous j2 := by
  rw [continuous_def]
  intro U hU
  exact ((isOpen_iff U).1 hU).2

lemma open_p : IsOpenMap p := by
  intro U hU
  have h : p '' U = j1 ⁻¹' U ∪ j2 ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases x with
      | none =>
        right
        show j2 0 ∈ U
        rw [j2_zero]; exact hx
      | some a => left; exact hx
    · rintro (h | h)
      · exact ⟨j1 y, h, p_j1 y⟩
      · exact ⟨j2 y, h, p_j2 y⟩
  rw [h]
  exact ((isOpen_iff U).1 hU).1.union ((isOpen_iff U).1 hU).2

def U1 : Set X := {x | x ≠ none}
def U2 : Set X := {x | x ≠ some (0 : E)}

lemma open_U1 : IsOpen U1 := by
  rw [isOpen_iff]
  have h1 : j1 ⁻¹' U1 = univ := by
    ext x; simp [U1, j1]
  have h2 : j2 ⁻¹' U1 = {0}ᶜ := by
    ext x
    by_cases h : x = 0
    · subst h; simp [U1, j2_zero]
    · simp [U1, j2_ne h, h]
  rw [h1, h2]
  exact ⟨isOpen_univ, isOpen_compl_singleton⟩

lemma open_U2 : IsOpen U2 := by
  rw [isOpen_iff]
  have h1 : j1 ⁻¹' U2 = {0}ᶜ := by
    ext x; simp [U2, j1]
  have h2 : j2 ⁻¹' U2 = univ := by
    ext x
    by_cases h : x = 0
    · subst h; simp [U2, j2_zero]
    · simp [U2, j2_ne h, h]
  rw [h1, h2]
  exact ⟨isOpen_compl_singleton, isOpen_univ⟩

lemma inj_U1 : InjOn p U1 := by
  intro x hx y hy hxy
  cases x with
  | none => exact absurd rfl hx
  | some a =>
    cases y with
    | none => exact absurd rfl hy
    | some b => exact congrArg some hxy

lemma inj_U2 : InjOn p U2 := by
  intro x hx y hy hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      exfalso; apply hy
      have : (0 : E) = b := hxy
      rw [this]
  | some a =>
    cases y with
    | none =>
      exfalso; apply hx
      have : a = (0 : E) := hxy
      rw [this]
    | some b => exact congrArg some hxy

lemma emb (U : Set X) (hU : IsOpen U) (hi : InjOn p U) : IsOpenEmbedding (U.domRestrict p) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (cont_p.comp continuous_subtype_val)
    (injOn_iff_injective.1 hi) (open_p.domRestrict hU)

lemma localHomeo : IsLocalHomeomorph p := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  by_cases hx : x = none
  · refine ⟨U2, open_U2.mem_nhds ?_, emb U2 open_U2 inj_U2⟩
    rw [hx]; intro h; cases h
  · exact ⟨U1, open_U1.mem_nhds hx, emb U1 open_U1 inj_U1⟩

lemma surj : Function.Surjective p := fun y => ⟨j1 y, p_j1 y⟩

lemma exE : ∃ y : E, y ≠ 0 := _root_.exists_ne 0

noncomputable instance instConnX : ConnectedSpace X := by
  rw [connectedSpace_iff_univ]
  obtain ⟨y, hy⟩ := exE
  have h1 : IsConnected (range j1) := isConnected_range cont_j1
  have h2 : IsConnected (range j2) := isConnected_range cont_j2
  have h : (univ : Set X) = range j1 ∪ range j2 := by
    symm
    rw [eq_univ_iff_forall]
    intro x
    cases x with
    | none => right; exact ⟨0, j2_zero⟩
    | some a => left; exact ⟨a, rfl⟩
  rw [h]
  exact IsConnected.union ⟨some y, ⟨y, rfl⟩, ⟨y, j2_ne hy⟩⟩ h1 h2

lemma not_sep : ¬ IsSeparatedMap p := by
  intro hs
  obtain ⟨s1, s2, o1, o2, m1, m2, hd⟩ := hs (none : X) (some (0 : E) : X) rfl (by intro h; cases h)
  have a1 : j2 ⁻¹' s1 ∈ 𝓝 (0 : E) :=
    ((isOpen_iff s1).1 o1).2.mem_nhds (by show j2 0 ∈ s1; rw [j2_zero]; exact m1)
  have a2 : j1 ⁻¹' s2 ∈ 𝓝 (0 : E) := ((isOpen_iff s2).1 o2).1.mem_nhds m2
  have hne : (𝓝[≠] (0 : E)).NeBot := Module.punctured_nhds_neBot ℝ E 0
  have hmem : {0}ᶜ ∩ (j2 ⁻¹' s1 ∩ j1 ⁻¹' s2) ∈ 𝓝[≠] (0 : E) :=
    inter_mem_nhdsWithin _ (Filter.inter_mem a1 a2)
  obtain ⟨y, hy0, hy1, hy2⟩ := hne.nonempty_of_mem hmem
  have hy0' : y ≠ 0 := hy0
  have e1 : (some y : X) ∈ s1 := by
    have : j2 y ∈ s1 := hy1
    rwa [j2_ne hy0'] at this
  have e2 : (some y : X) ∈ s2 := hy2
  exact (Set.disjoint_left.1 hd e1) e2

end MO13479

theorem OMA.solution : type_of% @OMA.S_mo_13479.main := by
  intro H
  exact MO13479.not_sep (H 1 MO13479.X MO13479.p MO13479.localHomeo MO13479.surj).isSeparatedMap
