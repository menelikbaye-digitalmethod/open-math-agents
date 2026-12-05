import OMAStatements.S_mo_332597
import Mathlib
open OMA.S_mo_332597
 theorem OMA.solution : type_of% @OMA.S_mo_332597.main := by
  refine ⟨?_, ?_, ?_⟩
  · let e : ∀ X Y : Type, (Sum X X → Y) ≃ (X → Y × Y) := fun X Y =>
      { toFun := fun g x => (g (Sum.inl x), g (Sum.inr x))
        invFun := fun g => Sum.elim (fun x => (g x).1) (fun x => (g x).2)
        left_inv := by intro g; funext x; cases x <;> rfl
        right_inv := by intro g; rfl }
    exact ⟨e, by intros; rfl, by intros; rfl⟩
  · intro X Y f hf
    constructor
    · intro a b h
      apply Prod.ext
      · exact hf.1 (congrArg Prod.fst h)
      · exact hf.1 (congrArg Prod.snd h)
    · intro y
      obtain ⟨a, ha⟩ := hf.2 y.1
      obtain ⟨b, hb⟩ := hf.2 y.2
      exact ⟨(a,b), by simp [squareMap, ha, hb]⟩
  · rintro ⟨R, e, hn⟩
    let g : Bool × Bool → Bool := fun p => p.1
    let h : Bool × Bool → Bool := fun p => p.2
    have he : e Bool Bool g = e Bool Bool h := by
      funext b
      let f : Unit → Bool := fun _ => b
      have hg := congrFun (hn Unit Bool Bool f g) ()
      have hh := congrFun (hn Unit Bool Bool f h) ()
      have hc : g ∘ squareMap f = h ∘ squareMap f := rfl
      rw [hc] at hg
      exact hg.symm.trans hh
    have heq := (e Bool Bool).injective he
    have bad := congrFun heq (false, true)
    cases bad
