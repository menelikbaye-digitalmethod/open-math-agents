import OMAStatements.S_mo_439724
import Mathlib

namespace OMA.S_mo_439724_Proof

open OMA.S_mo_439724

section LOTS

open scoped Classical

variable {X : Type*} [LinearOrder X]

private lemma wf_wellOrdering (X : Type*) : WellFounded (WellOrderingRel : X → X → Prop) :=
  IsWellFounded.wf

private noncomputable def pick (a b : X) (h : (Set.Ioo a b).Nonempty) : X :=
  (wf_wellOrdering X).min (Set.Ioo a b) h

private lemma pick_mem (a b : X) (h : (Set.Ioo a b).Nonempty) :
    pick a b h ∈ Set.Ioo a b :=
  (wf_wellOrdering X).min_mem (Set.Ioo a b) h

private lemma pick_mono_right {a b₁ b₂ : X} (hb : b₁ ≤ b₂)
    (h₁ : (Set.Ioo a b₁).Nonempty) (h₂ : (Set.Ioo a b₂).Nonempty) :
    pick a b₁ h₁ ≤ pick a b₂ h₂ := by
  by_contra hlt
  replace hlt : pick a b₂ h₂ < pick a b₁ h₁ := not_le.mp hlt
  have hm₁ := pick_mem a b₁ h₁
  have hm₂ := pick_mem a b₂ h₂
  have hm₂_in₁ : pick a b₂ h₂ ∈ Set.Ioo a b₁ := ⟨hm₂.1, lt_trans hlt hm₁.2⟩
  have hm₁_in₂ : pick a b₁ h₁ ∈ Set.Ioo a b₂ := ⟨hm₁.1, lt_of_lt_of_le hm₁.2 hb⟩
  have h12 : ¬ WellOrderingRel (pick a b₁ h₁) (pick a b₂ h₂) :=
    (wf_wellOrdering X).not_lt_min (Set.Ioo a b₂) hm₁_in₂
  have h21 : ¬ WellOrderingRel (pick a b₂ h₂) (pick a b₁ h₁) :=
    (wf_wellOrdering X).not_lt_min (Set.Ioo a b₁) hm₂_in₁
  rcases trichotomous_of WellOrderingRel (pick a b₁ h₁) (pick a b₂ h₂) with h | heq | h
  · exact h12 h
  · exact ne_of_lt hlt heq.symm
  · exact h21 h

private lemma pick_mono_left {a₁ a₂ b : X} (ha : a₁ ≤ a₂)
    (h₁ : (Set.Ioo a₁ b).Nonempty) (h₂ : (Set.Ioo a₂ b).Nonempty) :
    pick a₁ b h₁ ≤ pick a₂ b h₂ := by
  by_contra hlt
  replace hlt : pick a₂ b h₂ < pick a₁ b h₁ := not_le.mp hlt
  have hm₁ := pick_mem a₁ b h₁
  have hm₂ := pick_mem a₂ b h₂
  have hm₁_in₂ : pick a₁ b h₁ ∈ Set.Ioo a₂ b := ⟨lt_trans hm₂.1 hlt, hm₁.2⟩
  have hm₂_in₁ : pick a₂ b h₂ ∈ Set.Ioo a₁ b := ⟨lt_of_le_of_lt ha hm₂.1, hm₂.2⟩
  have h12 : ¬ WellOrderingRel (pick a₁ b h₁) (pick a₂ b h₂) :=
    (wf_wellOrdering X).not_lt_min (Set.Ioo a₂ b) hm₁_in₂
  have h21 : ¬ WellOrderingRel (pick a₂ b h₂) (pick a₁ b h₁) :=
    (wf_wellOrdering X).not_lt_min (Set.Ioo a₁ b) hm₂_in₁
  rcases trichotomous_of WellOrderingRel (pick a₁ b h₁) (pick a₂ b h₂) with h | heq | h
  · exact h12 h
  · exact ne_of_lt hlt heq.symm
  · exact h21 h

private noncomputable def R₀ (a b : X) : Set X :=
  if h : (Set.Ioo a b).Nonempty then Set.Ico a (pick a b h) else {a}

private noncomputable def L₀ (a b : X) : Set X :=
  if h : (Set.Ioo a b).Nonempty then Set.Ioc (pick a b h) b else {b}

private lemma R₀_eq_Ico {a b : X} (h : (Set.Ioo a b).Nonempty) :
    R₀ a b = Set.Ico a (pick a b h) :=
  dif_pos h

private lemma R₀_eq_singleton {a b : X} (h : ¬ (Set.Ioo a b).Nonempty) :
    R₀ a b = {a} :=
  dif_neg h

private lemma L₀_eq_Ioc {a b : X} (h : (Set.Ioo a b).Nonempty) :
    L₀ a b = Set.Ioc (pick a b h) b :=
  dif_pos h

private lemma L₀_eq_singleton {a b : X} (h : ¬ (Set.Ioo a b).Nonempty) :
    L₀ a b = {b} :=
  dif_neg h

private lemma self_mem_R₀ (a b : X) : a ∈ R₀ a b := by
  by_cases h : (Set.Ioo a b).Nonempty
  · rw [R₀_eq_Ico h]
    exact ⟨le_rfl, (pick_mem a b h).1⟩
  · rw [R₀_eq_singleton h]
    exact Set.mem_singleton a

private lemma self_mem_L₀ (a b : X) : b ∈ L₀ a b := by
  by_cases h : (Set.Ioo a b).Nonempty
  · rw [L₀_eq_Ioc h]
    exact ⟨(pick_mem a b h).2, le_rfl⟩
  · rw [L₀_eq_singleton h]
    exact Set.mem_singleton b

private lemma R₀_subset_Iio {a b : X} (hab : a < b) : R₀ a b ⊆ Set.Iio b := by
  by_cases h : (Set.Ioo a b).Nonempty
  · rw [R₀_eq_Ico h]
    intro z hz
    exact lt_trans hz.2 (pick_mem a b h).2
  · rw [R₀_eq_singleton h]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hab

private lemma L₀_subset_Ioi {a b : X} (hab : a < b) : L₀ a b ⊆ Set.Ioi a := by
  by_cases h : (Set.Ioo a b).Nonempty
  · rw [L₀_eq_Ioc h]
    intro z hz
    exact lt_trans (pick_mem a b h).1 hz.1
  · rw [L₀_eq_singleton h]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hab

private lemma disjoint_R₀_L₀ {a b : X} (hab : a < b) : Disjoint (R₀ a b) (L₀ a b) := by
  rw [Set.disjoint_left]
  intro z hzR hzL
  by_cases h : (Set.Ioo a b).Nonempty
  · rw [R₀_eq_Ico h] at hzR
    rw [L₀_eq_Ioc h] at hzL
    exact lt_asymm hzR.2 hzL.1
  · rw [R₀_eq_singleton h] at hzR
    rw [L₀_eq_singleton h] at hzL
    exact ne_of_lt hab ((Set.mem_singleton_iff.mp hzR).symm.trans (Set.mem_singleton_iff.mp hzL))

private lemma R₀_mono {a b₁ b₂ : X} (hb : b₁ ≤ b₂) : R₀ a b₁ ⊆ R₀ a b₂ := by
  by_cases h₁ : (Set.Ioo a b₁).Nonempty
  · have h₂ : (Set.Ioo a b₂).Nonempty := h₁.mono (Set.Ioo_subset_Ioo_right hb)
    rw [R₀_eq_Ico h₁, R₀_eq_Ico h₂]
    exact Set.Ico_subset_Ico_right (pick_mono_right hb h₁ h₂)
  · rw [R₀_eq_singleton h₁, Set.singleton_subset_iff]
    exact self_mem_R₀ a b₂

private lemma L₀_mono {a₁ a₂ b : X} (ha : a₁ ≤ a₂) : L₀ a₂ b ⊆ L₀ a₁ b := by
  by_cases h₂ : (Set.Ioo a₂ b).Nonempty
  · have h₁ : (Set.Ioo a₁ b).Nonempty := h₂.mono (Set.Ioo_subset_Ioo_left ha)
    rw [L₀_eq_Ioc h₂, L₀_eq_Ioc h₁]
    exact Set.Ioc_subset_Ioc_left (pick_mono_left ha h₁ h₂)
  · rw [L₀_eq_singleton h₂, Set.singleton_subset_iff]
    exact self_mem_L₀ a₁ b

private noncomputable def R (x : X) (B : Set X) : Set X :=
  Set.Ici x ∩ ⋂ b ∈ B, ⋂ (_ : x < b), R₀ x b

private noncomputable def L (x : X) (B : Set X) : Set X :=
  Set.Iic x ∩ ⋂ b ∈ B, ⋂ (_ : b < x), L₀ b x

private lemma R_anti {x : X} {B' B : Set X} (hB : B' ⊆ B) : R x B ⊆ R x B' := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  have h2 := hz.2
  simp only [Set.mem_iInter] at h2 ⊢
  intro b hb hxb
  exact h2 b (hB hb) hxb

private lemma L_anti {x : X} {B' B : Set X} (hB : B' ⊆ B) : L x B ⊆ L x B' := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  have h2 := hz.2
  simp only [Set.mem_iInter] at h2 ⊢
  intro b hb hbx
  exact h2 b (hB hb) hbx

private lemma disjoint_LR {x y : X} {A B : Set X} (hxA : x ∈ A) (hyB : y ∈ B) (hxy : x ≠ y) :
    Disjoint (L x B ∪ R x B) (L y A ∪ R y A) := by
  have aux : ∀ {u v : X} {P Q : Set X}, u ∈ P → v ∈ Q → u < v →
      Disjoint (L u Q ∪ R u Q) (L v P ∪ R v P) := by
    intro u v P Q huP hvQ huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    rcases hzu with hzL | hzR <;> rcases hzv with hzL' | hzR'
    · have h1 : z ≤ u := hzL.1
      have h2 : z ∈ L₀ u v := by
        have := hzL'.2
        simp only [Set.mem_iInter] at this
        exact this u huP huv
      have h3 : u < z := L₀_subset_Ioi huv h2
      exact not_lt_of_ge h1 h3
    · exact not_lt_of_ge hzL.1 (lt_of_lt_of_le huv hzR'.1)
    · have h1 : z ∈ R₀ u v := by
        have := hzR.2
        simp only [Set.mem_iInter] at this
        exact this v hvQ huv
      have h2 : z ∈ L₀ u v := by
        have := hzL'.2
        simp only [Set.mem_iInter] at this
        exact this u huP huv
      exact Set.disjoint_left.mp (disjoint_R₀_L₀ huv) h1 h2
    · have h1 : z ∈ R₀ u v := by
        have := hzR.2
        simp only [Set.mem_iInter] at this
        exact this v hvQ huv
      have h2 : z < v := R₀_subset_Iio huv h1
      exact not_lt_of_ge hzR'.1 h2
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact aux hxA hyB hlt
  · exact (aux hyB hxA hgt).symm

variable [TopologicalSpace X]

private noncomputable def G (x : X) (B : Set X) : Set X :=
  interior (L x B ∪ R x B)

private lemma mem_G [OrderTopology X] {x : X} {B : Set X} (hB : IsClosed B) (hxB : x ∉ B) :
    x ∈ G x B := by
  have hnhds : Bᶜ ∈ nhds x := hB.isOpen_compl.mem_nhds hxB
  have hR_open : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ Set.Ici x ⊆ R x B := by
    by_cases hgt : ∃ b ∈ B, x < b
    · obtain ⟨b₀, _, hxb₀⟩ := hgt
      obtain ⟨u, hxu, hu⟩ := exists_Ico_subset_of_mem_nhds hnhds ⟨b₀, hxb₀⟩
      have hsub : Set.Ici x ∩ R₀ x u ⊆ R x B := by
        intro z ⟨hzx, hzR₀⟩
        refine ⟨hzx, ?_⟩
        simp only [Set.mem_iInter]
        intro b hb hxb
        have hub : u ≤ b := by
          by_contra hbu
          exact hu ⟨le_of_lt hxb, not_le.mp hbu⟩ hb
        exact R₀_mono hub hzR₀
      by_cases hne : (Set.Ioo x u).Nonempty
      · refine ⟨Set.Iio (pick x u hne), isOpen_Iio, (pick_mem x u hne).1, ?_⟩
        intro z ⟨hzm, hzx⟩
        apply hsub
        refine ⟨hzx, ?_⟩
        rw [R₀_eq_Ico hne]
        exact ⟨hzx, hzm⟩
      · refine ⟨Set.Iio u, isOpen_Iio, hxu, ?_⟩
        intro z ⟨hzu, hzx⟩
        apply hsub
        refine ⟨hzx, ?_⟩
        rw [R₀_eq_singleton hne, Set.mem_singleton_iff]
        rcases eq_or_lt_of_le hzx with rfl | hlt
        · rfl
        · exfalso
          exact hne ⟨z, hlt, hzu⟩
    · refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
      intro z ⟨_, hzx⟩
      refine ⟨hzx, ?_⟩
      simp only [Set.mem_iInter]
      intro b hb hxb
      exact absurd ⟨b, hb, hxb⟩ hgt
  have hL_open : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ Set.Iic x ⊆ L x B := by
    by_cases hlt : ∃ b ∈ B, b < x
    · obtain ⟨b₀, _, hb₀x⟩ := hlt
      obtain ⟨l, hlx, hl⟩ := exists_Ioc_subset_of_mem_nhds hnhds ⟨b₀, hb₀x⟩
      have hsub : Set.Iic x ∩ L₀ l x ⊆ L x B := by
        intro z ⟨hzx, hzL₀⟩
        refine ⟨hzx, ?_⟩
        simp only [Set.mem_iInter]
        intro b hb hbx
        have hbl : b ≤ l := by
          by_contra hlb
          exact hl ⟨not_le.mp hlb, le_of_lt hbx⟩ hb
        exact L₀_mono hbl hzL₀
      by_cases hne : (Set.Ioo l x).Nonempty
      · refine ⟨Set.Ioi (pick l x hne), isOpen_Ioi, (pick_mem l x hne).2, ?_⟩
        intro z ⟨hmz, hzx⟩
        apply hsub
        refine ⟨hzx, ?_⟩
        rw [L₀_eq_Ioc hne]
        exact ⟨hmz, hzx⟩
      · refine ⟨Set.Ioi l, isOpen_Ioi, hlx, ?_⟩
        intro z ⟨hlz, hzx⟩
        apply hsub
        refine ⟨hzx, ?_⟩
        rw [L₀_eq_singleton hne, Set.mem_singleton_iff]
        rcases eq_or_lt_of_le hzx with rfl | hgt
        · rfl
        · exfalso
          exact hne ⟨z, hlz, hgt⟩
    · refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
      intro z ⟨_, hzx⟩
      refine ⟨hzx, ?_⟩
      simp only [Set.mem_iInter]
      intro b hb hbx
      exact absurd ⟨b, hb, hbx⟩ hlt
  obtain ⟨U, hU_open, hxU, hU_sub⟩ := hR_open
  obtain ⟨V, hV_open, hxV, hV_sub⟩ := hL_open
  have hUV_sub : U ∩ V ⊆ L x B ∪ R x B := by
    intro z ⟨hzU, hzV⟩
    rcases le_total z x with hzx | hxz
    · exact Or.inl (hV_sub ⟨hzV, hzx⟩)
    · exact Or.inr (hU_sub ⟨hzU, hxz⟩)
  exact mem_interior.mpr ⟨U ∩ V, hUV_sub, hU_open.inter hV_open, hxU, hxV⟩

private lemma G_anti {x : X} {B' B : Set X} (hB : B' ⊆ B) : G x B ⊆ G x B' :=
  interior_mono (Set.union_subset_union (L_anti hB) (R_anti hB))

private noncomputable def H_X (A B : Set X) : Set X :=
  ⋃ x ∈ A, G x B

private lemma isOpen_H_X (A B : Set X) : IsOpen (H_X A B) :=
  isOpen_biUnion fun _ _ => isOpen_interior

private lemma subset_H_X [OrderTopology X] {A B : Set X} (hB : IsClosed B) (hAB : Disjoint A B) :
    A ⊆ H_X A B := by
  intro x hxA
  exact Set.mem_biUnion hxA (mem_G hB (Set.disjoint_left.mp hAB hxA))

private lemma disjoint_H_X {A B : Set X} (hAB : Disjoint A B) :
    Disjoint (H_X A B) (H_X B A) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  simp only [H_X, Set.mem_iUnion] at hzA hzB
  obtain ⟨x, hxA, hzx⟩ := hzA
  obtain ⟨y, hyB, hzy⟩ := hzB
  have hxy : x ≠ y := fun h => Set.disjoint_left.mp hAB hxA (h ▸ hyB)
  exact Set.disjoint_left.mp (disjoint_LR hxA hyB hxy)
    (interior_subset hzx) (interior_subset hzy)

private lemma H_X_mono {A B A' B' : Set X} (hA : A ⊆ A') (hB : B' ⊆ B) :
    H_X A B ⊆ H_X A' B' := by
  intro z hz
  simp only [H_X, Set.mem_iUnion] at hz ⊢
  obtain ⟨x, hxA, hzx⟩ := hz
  exact ⟨x, hA hxA, G_anti hB hzx⟩

end LOTS

end OMA.S_mo_439724_Proof

theorem OMA.solution : type_of% @OMA.S_mo_439724.main := by
  intro X Y _ _ _ _ f hf_cont hf_closed hf_surj
  constructor
  · refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf_surj y
    rw [← Set.image_singleton]
    exact hf_closed {x} isClosed_singleton
  · refine ⟨fun A B => (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' A) (f ⁻¹' B))ᶜ)ᶜ, ?_, ?_, ?_, ?_⟩
    · intro A B _ _ _
      exact (hf_closed _ (OMA.S_mo_439724_Proof.isOpen_H_X _ _).isClosed_compl).isOpen_compl
    · intro A B _ hB hAB y hyA hy_img
      obtain ⟨x, hx_not, rfl⟩ := hy_img
      exact hx_not (OMA.S_mo_439724_Proof.subset_H_X (hB.preimage hf_cont) (hAB.preimage f) hyA)
    · intro A B hA hB hAB
      have hdisj : Disjoint
          (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' A) (f ⁻¹' B))ᶜ)ᶜ
          (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' B) (f ⁻¹' A))ᶜ)ᶜ := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, rfl⟩ := hf_surj y
        have hx1 : x ∈ OMA.S_mo_439724_Proof.H_X (f ⁻¹' A) (f ⁻¹' B) := by
          by_contra hx
          exact hy1 ⟨x, hx, rfl⟩
        have hx2 : x ∈ OMA.S_mo_439724_Proof.H_X (f ⁻¹' B) (f ⁻¹' A) := by
          by_contra hx
          exact hy2 ⟨x, hx, rfl⟩
        exact Set.disjoint_left.mp
          (OMA.S_mo_439724_Proof.disjoint_H_X (hAB.preimage f)) hx1 hx2
      have hopen_BA : IsOpen (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' B) (f ⁻¹' A))ᶜ)ᶜ :=
        (hf_closed _ (OMA.S_mo_439724_Proof.isOpen_H_X _ _).isClosed_compl).isOpen_compl
      have hB_sub : B ⊆ (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' B) (f ⁻¹' A))ᶜ)ᶜ := by
        intro y hyB hy_img
        obtain ⟨x, hx_not, rfl⟩ := hy_img
        exact hx_not
          (OMA.S_mo_439724_Proof.subset_H_X (hA.preimage hf_cont) (hAB.symm.preimage f) hyB)
      have hcl : closure (f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' A) (f ⁻¹' B))ᶜ)ᶜ ⊆
          ((f '' (OMA.S_mo_439724_Proof.H_X (f ⁻¹' B) (f ⁻¹' A))ᶜ)ᶜ)ᶜ :=
        closure_minimal hdisj.subset_compl_right hopen_BA.isClosed_compl
      exact Set.disjoint_left.mpr fun y hy_cl hyB => hcl hy_cl (hB_sub hyB)
    · intro A B A' B' _ _ _ _ _ _ hA hB
      exact Set.compl_subset_compl.mpr
        (Set.image_mono
          (Set.compl_subset_compl.mpr
            (OMA.S_mo_439724_Proof.H_X_mono (Set.preimage_mono hA) (Set.preimage_mono hB))))
