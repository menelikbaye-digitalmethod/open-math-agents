import OMAStatements.S_mo_415646
import Mathlib

open OMA.S_mo_415646
open Cardinal

namespace HV9_415646

/-- The finite subsets of the graph of `f`. -/
def Gr {L Γ : Type} (f : L → Γ) : Set (Finset (L × Γ)) := {s | ∀ p ∈ s, p.2 = f p.1}

lemma mk_Gr {L Γ : Type} [Infinite L] (f : L → Γ) : #(Gr f) = #L := by
  classical
  have e : Gr f ≃ Finset L :=
    { toFun := fun s => s.1.image Prod.fst
      invFun := fun t => ⟨t.image (fun a => (a, f a)), by
        intro p hp
        simp only [Finset.mem_image] at hp
        obtain ⟨a, _, rfl⟩ := hp
        rfl⟩
      left_inv := by
        rintro ⟨s, hs⟩
        apply Subtype.ext
        ext p
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨q, hq, rfl⟩, rfl⟩
          have h := hs q hq
          have : q = (q.1, f q.1) := Prod.ext rfl h
          rw [← this]
          exact hq
        · intro hp
          exact ⟨p.1, ⟨p, hp, rfl⟩, Prod.ext rfl (hs p hp).symm⟩
      right_inv := by
        intro t
        ext a
        simp }
  rw [Cardinal.mk_congr e, Cardinal.mk_finset_of_infinite]

end HV9_415646

open HV9_415646

theorem OMA.solution : type_of% @OMA.S_mo_415646.main := by
  intro Γ lam h0 h1
  classical
  set L : Type := lam.out with hLdef
  have hL : #L = lam := Cardinal.mk_out lam
  have : Infinite L := Cardinal.infinite_iff.mpr (hL ▸ h0)
  have : Infinite Γ := Cardinal.infinite_iff.mpr (h0.trans h1)
  have hcard : #(Finset (L × Γ)) = #Γ := by
    rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hL,
      mul_comm]
    exact Cardinal.mul_eq_left (h0.trans h1) h1 (by
      intro h
      rw [h] at h0
      exact absurd h0 (not_le.mpr Cardinal.aleph0_pos))
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have inj : Function.Injective (fun f : L → Γ => e '' Gr f) := by
    intro f g hfg
    have h2 : Gr f = Gr g := (Set.image_injective.mpr e.injective) hfg
    funext a
    have hm : ({(a, f a)} : Finset (L × Γ)) ∈ Gr f := by
      intro p hp
      rw [Finset.mem_singleton] at hp
      rw [hp]
    rw [h2] at hm
    exact hm (a, f a) (Finset.mem_singleton_self _)
  refine ⟨Set.range (fun f : L → Γ => e '' Gr f), ?_, ?_, ?_⟩
  · rintro A ⟨f, rfl⟩
    rw [Cardinal.mk_image_eq e.injective, mk_Gr, hL]
  · rw [Cardinal.mk_range_eq _ inj, ← hL, Cardinal.power_def]
  · rintro A0 ⟨f, rfl⟩ F hF hA0
    have hw : ∀ B ∈ F, ∃ a : L, ∀ s : Finset (L × Γ), (a, f a) ∈ s → e s ∉ B := by
      intro B hB
      obtain ⟨g, rfl⟩ := hF hB
      have hne : g ≠ f := by
        rintro rfl
        exact hA0 hB
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
      refine ⟨a, fun s hs hmem => ?_⟩
      rw [e.injective.mem_set_image] at hmem
      exact ha (hmem (a, f a) hs).symm
    choose w hw' using hw
    let s0 : Finset (L × Γ) := F.attach.image (fun B => (w B.1 B.2, f (w B.1 B.2)))
    let D : Finset L := F.attach.image (fun B => w B.1 B.2)
    have hs0 : ∀ p ∈ s0, p.1 ∈ D ∧ p.2 = f p.1 := by
      intro p hp
      simp only [s0, Finset.mem_image] at hp
      obtain ⟨B, _, rfl⟩ := hp
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _), rfl⟩
    have key : ∀ a : L, a ∉ D → e (insert (a, f a) s0) ∈ (e '' Gr f \ ⋃ A ∈ F, A) := by
      intro a _
      refine ⟨⟨insert (a, f a) s0, ?_, rfl⟩, ?_⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · rfl
        · exact (hs0 p hp).2
      · simp only [Set.mem_iUnion, not_exists]
        intro B hB
        apply hw' B hB
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨B, hB⟩)
    apply le_antisymm
    · calc #↥(e '' Gr f \ ⋃ A ∈ F, A) ≤ #↥(e '' Gr f) := Cardinal.mk_le_mk_of_subset Set.sdiff_subset
        _ = lam := by rw [Cardinal.mk_image_eq e.injective, mk_Gr, hL]
    · have hc : #((↑D : Set L)ᶜ : Set L) = lam := by
        rw [Cardinal.mk_compl_of_infinite, hL]
        exact (D.finite_toSet).lt_aleph0.trans_le (Cardinal.infinite_iff.mp inferInstance)
      rw [← hc]
      refine Cardinal.mk_le_of_injective (f := fun a : ((↑D : Set L)ᶜ : Set L) =>
        (⟨e (insert (a.1, f a.1) s0), key a.1 (fun h => a.2 (Finset.mem_coe.mpr h))⟩ :
          ↥(e '' Gr f \ ⋃ A ∈ F, A))) ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [Subtype.mk.injEq] at hab
      have h3 := e.injective hab
      have h4 : (a, f a) ∈ insert (b, f b) s0 := h3 ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert] at h4
      rcases h4 with h | h
      · exact Subtype.ext (Prod.ext_iff.mp h).1
      · exact absurd (Finset.mem_coe.mpr (hs0 _ h).1) ha
