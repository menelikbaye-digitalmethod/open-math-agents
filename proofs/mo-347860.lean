import OMAStatements.S_mo_347860
import Mathlib

namespace OMA.P_mo_347860

open CategoryTheory Opposite TopologicalSpace
open OMA.S_mo_347860

universe u v

variable {X : TopCat.{u}} {S : X.Sheaf (Type v)} {U : Opens X}

private theorem restrictSection_refl {V : Opens X} (s : S.1.obj (op V)) :
    restrictSection S le_rfl s = s := by
  change S.1.map (𝟙 (op V)) s = s
  simp

private theorem restrictSection_trans {V W T : Opens X} (hWV : W ≤ V) (hTW : T ≤ W)
    (s : S.1.obj (op V)) :
    restrictSection S hTW (restrictSection S hWV s) =
      restrictSection S (hTW.trans hWV) s := by
  unfold restrictSection
  rw [← ConcreteCategory.comp_apply, ← S.1.map_comp]
  rfl

private theorem exists_description (A : SubsingletonSections S U) :
    ∃ p : PartialSection S U, Describes A p := by
  classical
  let D : Set (Opens X) := {W | (A.sections W).Nonempty}
  let W : D → Opens X := Subtype.val
  let s : ∀ i : D, S.1.obj (op (W i)) := fun i => Classical.choose i.property
  have hs (i : D) : s i ∈ A.sections (W i) := Classical.choose_spec i.property
  have compatible : TopCat.Presheaf.IsCompatible S.1 W s := by
    intro i j
    exact A.unique _ (A.restrict inf_le_left (hs i)) (A.restrict inf_le_right (hs j))
  have isSheaf : TopCat.Presheaf.IsSheaf S.1 := S.2
  obtain ⟨t, ht, _⟩ := isSheaf.isSheafUniqueGluing_types s compatible
  have ht_mem : t ∈ A.sections (⨆ i, W i) := by
    apply A.local_mem D
    intro i
    rw [show restrictSection S (le_iSup W i) t = s i from ht i]
    exact hs i
  have hU : (⨆ i, W i) ≤ U := iSup_le fun i => A.within (hs i)
  refine ⟨⟨⟨⨆ i, W i, hU⟩, t⟩, ?_⟩
  intro O x
  constructor
  · intro hx
    let i : D := ⟨O, ⟨x, hx⟩⟩
    have hO : O ≤ ⨆ i, W i := le_iSup W i
    exact ⟨hO, A.unique O (A.restrict hO ht_mem) hx⟩
  · rintro ⟨hO, rfl⟩
    exact A.restrict hO ht_mem

private def ofPair (p : PartialSection S U) : SubsingletonSections S U where
  sections W := {s | ∃ h : W ≤ p.1.1, restrictSection S h p.2 = s}
  within := fun ⟨h, _⟩ => h.trans p.1.2
  unique W := by
    rintro s ⟨hs, rfl⟩ t ⟨ht, rfl⟩
    rfl
  restrict := by
    rintro V W h s ⟨hV, rfl⟩
    exact ⟨h.trans hV, (restrictSection_trans hV h _).symm⟩
  local_mem := by
    intro D s hs
    let W : D → Opens X := Subtype.val
    have hV : (⨆ i, W i) ≤ p.1.1 := iSup_le fun i => (hs i).choose
    refine ⟨hV, ?_⟩
    let parts : ∀ i : D, S.1.obj (op (W i)) :=
      fun i => restrictSection S (le_iSup W i) s
    have compatible : TopCat.Presheaf.IsCompatible S.1 W parts := by
      intro i j
      change restrictSection S inf_le_left (parts i) =
        restrictSection S inf_le_right (parts j)
      unfold parts
      rw [restrictSection_trans, restrictSection_trans]
    have isSheaf : TopCat.Presheaf.IsSheaf S.1 := S.2
    obtain ⟨t, _, ht⟩ := isSheaf.isSheafUniqueGluing_types parts compatible
    have hs_glues : TopCat.Presheaf.IsGluing S.1 W parts s := fun i => rfl
    have hp_glues : TopCat.Presheaf.IsGluing S.1 W parts (restrictSection S hV p.2) := by
      intro i
      change restrictSection S (le_iSup W i) (restrictSection S hV p.2) = parts i
      rw [restrictSection_trans]
      exact (hs i).choose_spec
    exact (ht _ hp_glues).trans (ht _ hs_glues).symm

private theorem ofPair_describes (p : PartialSection S U) :
    Describes (ofPair p) p := fun _ _ => Iff.rfl

private theorem description_unique {A : SubsingletonSections S U}
    {p q : PartialSection S U} (hp : Describes A p) (hq : Describes A q) : p = q := by
  obtain ⟨⟨V, hV⟩, s⟩ := p
  obtain ⟨⟨W, hW⟩, t⟩ := q
  have hs := (hp V s).mpr ⟨le_rfl, restrictSection_refl s⟩
  have ht := (hq W t).mpr ⟨le_rfl, restrictSection_refl t⟩
  obtain ⟨hVW, hst⟩ := (hq V s).mp hs
  obtain ⟨hWV, _⟩ := (hp W t).mp ht
  have h : W = V := le_antisymm hWV hVW
  subst W
  have hts : t = s := (restrictSection_refl t).symm.trans hst
  rw [hts]

private theorem sections_ext {A B : SubsingletonSections S U}
    (h : ∀ W, A.sections W = B.sections W) : A = B := by
  have he := funext h
  cases A
  cases B
  cases he
  rfl

private noncomputable def toPair (A : SubsingletonSections S U) : PartialSection S U :=
  Classical.choose (exists_description A)

private theorem toPair_describes (A : SubsingletonSections S U) : Describes A (toPair A) :=
  Classical.choose_spec (exists_description A)

private theorem toPair_bijective : Function.Bijective (toPair (S := S) (U := U)) := by
  constructor
  · intro A B h
    apply sections_ext
    intro W
    ext s
    rw [toPair_describes A W s, toPair_describes B W s, h]
  · intro p
    exact ⟨ofPair p, description_unique (toPair_describes _) (ofPair_describes p)⟩

end OMA.P_mo_347860

theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  intro X S U
  exact ⟨Equiv.ofBijective OMA.P_mo_347860.toPair OMA.P_mo_347860.toPair_bijective,
    OMA.P_mo_347860.toPair_describes⟩
