import OMAStatements.S_mo_463778
import Mathlib

open OMA.S_mo_463778
open Relation

theorem OMA.solution : type_of% @OMA.S_mo_463778.main := by
  classical
  intro V r κ ac rep size ex compare
  obtain ⟨y, hy⟩ := ex
  have hycard := hy y ReflTransGen.refl
  have htwo : 2 ≤ Cardinal.mk {w : V // r w y} := by rwa [hycard]
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp htwo
  have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have neq {v : V} (hv : r v y) : v ≠ y := by
    rintro rfl
    exact ac _ (TransGen.single hv)
  have step {x : V} (hc : ∀ z, r z x → r z y ∨ z = y) {z : V}
      (hz : TransGen r z x) : ReflTransGen r z y := by
    induction hz using TransGen.head_induction_on with
    | single h =>
      rcases hc _ h with hh | hh
      · exact ReflTransGen.single hh
      · cases hh
        exact ReflTransGen.refl
    | head h _ ih => exact (ReflTransGen.single h).trans ih
  have build (a : {w : V // r w y}) :
      ∃ x, hereditary r κ x ∧ ∀ z, r z x ↔ (r z y ∧ z ≠ a.val) ∨ z = y := by
    obtain ⟨x, hx⟩ := rep y a.val y
    have e : {w : V // r w y} ≃ {w : V // r w x} := by
      refine Equiv.ofBijective (fun w => ⟨if w.val = a.val then y else w.val, ?_⟩) ⟨?_, ?_⟩
      · by_cases h : w.val = a.val
        · simp [h, hx]
        · simp [h, hx, w.property]
      · intro v w he
        have he' := congrArg Subtype.val he
        change (if v.val = a.val then y else v.val) = (if w.val = a.val then y else w.val) at he'
        by_cases hv : v.val = a.val <;> by_cases hw : w.val = a.val
        · exact Subtype.ext (hv.trans hw.symm)
        · have hh : y = w.val := by simpa [hv, hw] using he'
          exact (neq w.property hh.symm).elim
        · have hh : v.val = y := by simpa [hv, hw] using he'
          exact (neq v.property hh).elim
        · exact Subtype.ext (by simpa [hv, hw] using he')
      · intro w
        rcases (hx w.val).mp w.property with h | h
        · exact ⟨⟨w.val, h.1⟩, Subtype.ext (by simp [h.2])⟩
        · exact ⟨a, Subtype.ext (by simpa using h.symm)⟩
    refine ⟨x, ?_, hx⟩
    intro z hz
    cases hz with
    | refl => exact (Cardinal.mk_congr e).symm.trans hycard
    | tail h h' =>
      apply hy _ (step _ (TransGen.tail' h h'))
      intro z hz
      exact ((hx z).mp hz).imp And.left id
  obtain ⟨x, hx, hxmem⟩ := build a
  obtain ⟨t, ht, htmem⟩ := build b
  have sep : x ≠ t := by
    intro he
    have ha : r a.val t := (htmem _).mpr (Or.inl ⟨a.property, hab'⟩)
    rw [← he] at ha
    rcases (hxmem _).mp ha with h | h
    · exact h.2 rfl
    · exact neq a.property h
  have noPath (s t : V) (hs : r y s)
      (ht : ∀ z, r z t → r z y ∨ z = y) : ¬ below r s t := by
    intro h
    exact ac y ((TransGen.single hs).trans_left (step ht h))
  rcases compare x t hx ht sep with h | h
  · exact noPath x t ((hxmem y).mpr (Or.inr rfl))
      (fun z hz => ((htmem z).mp hz).imp And.left id) h
  · exact noPath t x ((htmem y).mpr (Or.inr rfl))
      (fun z hz => ((hxmem z).mp hz).imp And.left id) h
