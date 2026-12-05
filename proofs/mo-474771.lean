import OMAStatements.S_mo_474771
import Mathlib

namespace OMA.P_mo_474771

open OMA.S_mo_474771

variable {L : Type*} [Lattice L]

open Classical

noncomputable def H (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (k : Across x ≃o Across y) : L → L := fun z =>
  if h1 : z ≤ x then (f ⟨z, h1⟩).1 else
    if h2 : x ≤ z then (g ⟨z, h2⟩).1 else (k ⟨z, h1, h2⟩).1

lemma H_mono (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (k : Across x ≃o Across y)
    (hk : ∀ z : Across x,
      f (lowLabel x z) = lowLabel y (k z) ∧ g (highLabel x z) = highLabel y (k z)) :
    Monotone (H x y f g k) := by
  intro a b hab
  unfold H
  by_cases ha1 : a ≤ x
  · by_cases hb1 : b ≤ x
    · rw [dif_pos ha1, dif_pos hb1]
      exact f.monotone (show (⟨a, ha1⟩ : Below x) ≤ ⟨b, hb1⟩ from hab)
    · by_cases hb2 : x ≤ b
      · rw [dif_pos ha1, dif_neg hb1, dif_pos hb2]
        exact le_trans (f ⟨a, ha1⟩).2 (g ⟨b, hb2⟩).2
      · rw [dif_pos ha1, dif_neg hb1, dif_neg hb2]
        have h1 : (f ⟨a, ha1⟩) ≤ f (lowLabel x ⟨b, hb1, hb2⟩) :=
          f.monotone (show (⟨a, ha1⟩ : Below x) ≤ lowLabel x ⟨b, hb1, hb2⟩ from le_inf hab ha1)
        rw [(hk _).1] at h1
        exact le_trans (show (f ⟨a, ha1⟩).1 ≤ (k ⟨b, hb1, hb2⟩).1 ⊓ y from h1) inf_le_left
  · by_cases ha2 : x ≤ a
    · have hb1 : ¬ b ≤ x := fun h => ha1 (le_trans hab h)
      have hb2 : x ≤ b := le_trans ha2 hab
      rw [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_pos hb2]
      exact g.monotone (show (⟨a, ha2⟩ : Above x) ≤ ⟨b, hb2⟩ from hab)
    · have hb1 : ¬ b ≤ x := fun h => ha1 (le_trans hab h)
      by_cases hb2 : x ≤ b
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2]
        have h1 : g (highLabel x ⟨a, ha1, ha2⟩) ≤ g ⟨b, hb2⟩ :=
          g.monotone (show highLabel x ⟨a, ha1, ha2⟩ ≤ (⟨b, hb2⟩ : Above x) from sup_le hab hb2)
        rw [(hk _).2] at h1
        exact le_trans le_sup_left (show (k ⟨a, ha1, ha2⟩).1 ⊔ y ≤ (g ⟨b, hb2⟩).1 from h1)
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2]
        exact k.monotone (show (⟨a, ha1, ha2⟩ : Across x) ≤ ⟨b, hb1, hb2⟩ from hab)

lemma H_inv (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (k : Across x ≃o Across y) (z : L) :
    H y x f.symm g.symm k.symm (H x y f g k z) = z := by
  by_cases h1 : z ≤ x
  · have e : H x y f g k z = (f ⟨z, h1⟩).1 := by unfold H; rw [dif_pos h1]
    rw [e]
    unfold H
    rw [dif_pos (f ⟨z, h1⟩).2]
    simp
  · by_cases h2 : x ≤ z
    · have e : H x y f g k z = (g ⟨z, h2⟩).1 := by unfold H; rw [dif_neg h1, dif_pos h2]
      rw [e]
      have h3 : ¬ (g ⟨z, h2⟩).1 ≤ y := by
        intro h
        apply h1
        have h4 : g ⟨z, h2⟩ ≤ g ⟨x, le_refl x⟩ :=
          show (g ⟨z, h2⟩).1 ≤ (g ⟨x, le_refl x⟩).1 from le_trans h (g ⟨x, le_refl x⟩).2
        exact g.le_iff_le.mp h4
      unfold H
      rw [dif_neg h3, dif_pos (g ⟨z, h2⟩).2]
      simp
    · have e : H x y f g k z = (k ⟨z, h1, h2⟩).1 := by unfold H; rw [dif_neg h1, dif_neg h2]
      rw [e]
      unfold H
      rw [dif_neg (k ⟨z, h1, h2⟩).2.1, dif_neg (k ⟨z, h1, h2⟩).2.2]
      simp

end OMA.P_mo_474771

open OMA.S_mo_474771 OMA.P_mo_474771 in
theorem OMA.solution : type_of% @OMA.S_mo_474771.main := by
  intro L _ _
  constructor
  · intro hE x y f g
    obtain ⟨h, hf, hg⟩ := hE x y f g
    have hxy : h x = y := le_antisymm
      (by rw [hf ⟨x, le_refl x⟩]; exact (f ⟨x, le_refl x⟩).2)
      (by rw [hg ⟨x, le_refl x⟩]; exact (g ⟨x, le_refl x⟩).2)
    have hyx : h.symm y = x := by rw [← hxy]; simp
    refine ⟨
      { toFun := fun z => ⟨h z.1, by rw [← hxy]; simpa using z.2⟩
        invFun := fun w => ⟨h.symm w.1, by rw [← hyx]; simpa using w.2⟩
        left_inv := fun z => by simp
        right_inv := fun w => by simp
        map_rel_iff' := by
          intro a b
          exact h.le_iff_le }, ?_⟩
    intro z
    constructor
    · apply Subtype.ext
      rw [← hf]
      show h (z.1 ⊓ x) = h z.1 ⊓ y
      rw [map_inf, hxy]
    · apply Subtype.ext
      rw [← hg]
      show h (z.1 ⊔ x) = h z.1 ⊔ y
      rw [map_sup, hxy]
  · intro hP x y f g
    obtain ⟨k, hk⟩ := hP x y f g
    have hk' : ∀ w : Across y,
        f.symm (lowLabel y w) = lowLabel x (k.symm w) ∧
        g.symm (highLabel y w) = highLabel x (k.symm w) := by
      intro w
      have := hk (k.symm w)
      simp only [OrderIso.apply_symm_apply] at this
      constructor
      · rw [← this.1]; simp
      · rw [← this.2]; simp
    have m1 := H_mono x y f g k hk
    have m2 := H_mono y x f.symm g.symm k.symm hk'
    have i1 := H_inv x y f g k
    have i2 := H_inv y x f.symm g.symm k.symm
    simp only [OrderIso.symm_symm] at i2
    refine ⟨
      { toFun := H x y f g k
        invFun := H y x f.symm g.symm k.symm
        left_inv := i1
        right_inv := i2
        map_rel_iff' := by
          intro a b
          constructor
          · intro hab
            have : H y x f.symm g.symm k.symm (H x y f g k a) ≤
                H y x f.symm g.symm k.symm (H x y f g k b) := m2 hab
            rwa [i1, i1] at this
          · intro hab
            exact m1 hab }, ?_, ?_⟩
    · intro a
      show H x y f g k a.1 = _
      unfold H
      rw [dif_pos a.2]
    · intro b
      show H x y f g k b.1 = _
      unfold H
      by_cases hb : b.1 ≤ x
      · rw [dif_pos hb]
        have hbx : b.1 = x := le_antisymm hb b.2
        have e1 : (f ⟨b.1, hb⟩).1 = y := by
          apply le_antisymm (f ⟨b.1, hb⟩).2
          have h4 : f.symm ⟨y, le_refl y⟩ ≤ ⟨b.1, hb⟩ := by
            show (f.symm ⟨y, le_refl y⟩).1 ≤ b.1
            rw [hbx]
            exact (f.symm ⟨y, le_refl y⟩).2
          have h5 := f.monotone h4
          rw [OrderIso.apply_symm_apply] at h5
          exact h5
        have e2 : (g b).1 = y := by
          apply le_antisymm _ (g b).2
          have h4 : b ≤ g.symm ⟨y, le_refl y⟩ := by
            show b.1 ≤ (g.symm ⟨y, le_refl y⟩).1
            rw [hbx]
            exact (g.symm ⟨y, le_refl y⟩).2
          have h5 := g.monotone h4
          rw [OrderIso.apply_symm_apply] at h5
          exact h5
        rw [e1, e2]
      · rw [dif_neg hb, dif_pos b.2]
