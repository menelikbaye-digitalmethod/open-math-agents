import OMAStatements.S_mo_157448
import Mathlib

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_157448.main := by
  classical
  intro G _
  let X := {x : G // x ∉ center G}
  let W := ∀ x : X, {y : G // y ∉ centralizer ({x.val} : Set G)}
  let K (w : W) := closure (Set.range (fun x => (w x).val))
  let A := {H : Subgroup G // centralizer (H : Set G) = center G}
  change (⨅ H : A, H.val) = ⨅ w : W, K w
  have hc (w : W) : centralizer (K w : Set G) = center G := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      let a : X := ⟨x, hn⟩
      have hw : (w a).val ∈ K w := subset_closure ⟨a, rfl⟩
      have he := mem_centralizer_iff.mp hx _ hw
      exact (w a).property (mem_centralizer_iff.mpr (by
        intro t ht
        have ht' : t = x := Set.mem_singleton_iff.mp ht
        subst t
        exact he.symm))
    · intro x hx
      exact mem_centralizer_iff.mpr (fun t _ => mem_center_iff.mp hx t)
  apply le_antisymm
  · apply le_iInf
    intro w
    exact iInf_le (fun H : A => H.val) (⟨K w, hc w⟩ : A)
  · apply le_iInf
    intro H
    have hex (x : X) : ∃ y : G, y ∈ H.val ∧ y ∉ centralizer ({x.val} : Set G) := by
      by_contra hn
      have hxc : x.val ∈ centralizer (H.val : Set G) := by
        apply mem_centralizer_iff.mpr
        intro y hy
        have hmem : y ∈ centralizer ({x.val} : Set G) := by
          by_contra hny
          exact hn ⟨y, hy, hny⟩
        exact (mem_centralizer_iff.mp hmem x.val (Set.mem_singleton _)).symm
      exact x.property (H.property.le hxc)
    choose y hy hny using hex
    let w : W := fun x => ⟨y x, hny x⟩
    have hle : K w ≤ H.val := (closure_le _).mpr (by
      rintro _ ⟨x, rfl⟩
      exact hy x)
    exact (iInf_le K w).trans hle
