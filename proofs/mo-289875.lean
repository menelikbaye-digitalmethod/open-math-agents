import OMAStatements.S_mo_289875
import Mathlib

open OMA.S_mo_289875 in
theorem OMA.solution : type_of% @OMA.S_mo_289875.main := by
  intro A _ _ r
  have hmono : ∀ (L L' : ℕ) (f : Family A), L ≤ L' → Bounded L f → Bounded L' f :=
    fun L L' f h hb x hx => hb x (by omega)
  have hzero : ∀ r' : ℕ, Cochains r' (fun _ : List A => (0 : ℂ)) := by
    intro r'
    refine ⟨rfl, fun n => ⟨0, fun x => by simp⟩, fun n _ x => rfl⟩
  have hdiff0 : ∀ x, differential (A := A) (fun _ => 0) x = 0 := by
    intro x; simp [differential]
  have hrefl : ∀ L (z : Cycles A r), BoundaryVia r L z z := fun L z =>
    ⟨fun _ => 0, hzero _, fun _ _ => rfl, fun x => by rw [sub_self, hdiff0]⟩
  let toStage : Cycles A r → Stages A r := fun z =>
    ⟨z.2.2.1.choose, z, hmono _ _ _ (by omega) z.2.2.1.choose_spec⟩
  have hkey : ∀ s t : Stages A r, PeriodicBoundary s.2.val t.2.val → AtCommonStage s t := by
    rintro s t ⟨L, f, hc, hb, hd⟩
    refine ⟨max (max s.1 t.1) L, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), f, hc, hmono _ _ _ ?_ hb, hd⟩
    have := le_max_right (max s.1 t.1) L
    omega
  have hf : ∀ s t : Stages A r, AtCommonStage s t → PeriodicBoundary s.2.val t.2.val :=
    fun s t ⟨_, _, _, h⟩ => ⟨_, h⟩
  refine ⟨{ toFun := Quot.lift (fun s => Quot.mk _ s.2.val) (fun s t h => Quot.sound (hf s t h)),
            invFun := Quot.lift (fun z => Quot.mk _ (toStage z))
              (fun z w h => Quot.sound (hkey (toStage z) (toStage w) h)),
            left_inv := ?_, right_inv := ?_ }, fun s => rfl⟩
  · intro q
    induction q using Quot.ind with
    | mk s => exact Quot.sound (hkey (toStage s.2.val) s ⟨0, hrefl 0 s.2.val⟩)
  · intro q
    induction q using Quot.ind
    rfl
