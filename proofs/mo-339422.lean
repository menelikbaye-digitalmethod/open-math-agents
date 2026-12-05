import OMAStatements.S_mo_339422
import Mathlib

open OMA.S_mo_339422

theorem OMA.solution : type_of% @OMA.S_mo_339422.main := by
  intro p q hp hq
  constructor
  · intro H
    obtain ⟨a, ha⟩ := hp.hasRightInverse
    obtain ⟨b, hb⟩ := hq.hasRightInverse
    let f : Square → Square := fun x => q (a x)
    let g : Square → Square := fun x => p (b x)
    have hf (t) : f (p t) = q t := (H _ _).mp (ha _)
    have hg (t) : g (q t) = p t := (H _ _).mpr (hb _)
    let e : Square ≃ Square := { toFun := f, invFun := g, left_inv := by
                                  intro x; obtain ⟨t,rfl⟩ := hp x; rw [hf,hg]
                                 right_inv := by
                                  intro x; obtain ⟨t,rfl⟩ := hq x; rw [hg,hf] }
    have cf : Continuous f := (Topology.IsQuotientMap.of_surjective_continuous hp p.continuous).continuous_iff.mpr (by
      have eq : f ∘ p = ⇑q := funext hf
      rw [eq]; exact q.continuous)
    have cg : Continuous g := (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr (by
      have eq : g ∘ q = ⇑p := funext hg
      rw [eq]; exact p.continuous)
    exact ⟨⟨e,cf,cg⟩, hf⟩
  · rintro ⟨h,H⟩ s t
    rw [← H s, ← H t, h.injective.eq_iff]
