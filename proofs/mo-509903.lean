import OMAStatements.S_mo_509903
import Mathlib
open OMA.S_mo_509903

theorem OMA.solution : type_of% @OMA.S_mo_509903.main := by
  intro K V W _ _ _ _ _ F G _ _ _ d hc
  classical
  let enc (f : {f : V →ₗ[K] W // ∀ n, ∃ i, F i ≤ (G n).comap f}) : Data F G d :=
    ⟨fun n => (G n).mkQ.comp f.val, fun n x => rfl, by
      intro n
      obtain ⟨i,hi⟩ := f.property n
      let g := (G n).mkQ.comp f.val
      have h : F i ≤ LinearMap.ker g := by
        intro x hx
        change (G n).mkQ (f.val x) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hi hx)
      exact ⟨i,(F i).liftQ g h, by ext; rfl⟩⟩
  have sep {x y : W} (h : ∀ n, (G n).mkQ x = (G n).mkQ y) : x = y := hc.injective (Subtype.ext (funext h))
  refine ⟨Equiv.ofBijective enc ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro a b hab
    apply Subtype.ext
    ext x
    exact sep (fun n => congrArg (fun z : Data F G d => z.val n x) hab)
  · intro a
    let t (x : V) : Tower G d := ⟨fun n => a.val n x, fun n => a.property.1 n x⟩
    let f (x : V) := (hc.surjective (t x)).choose
    have hf (x : V) (n : ℕ) : (G n).mkQ (f x) = a.val n x := congrArg (fun z : Tower G d => z.val n) (hc.surjective (t x)).choose_spec
    let g : V →ₗ[K] W := { toFun := f, map_add' := fun x y => sep (fun n => by rw [map_add, hf, hf, hf, map_add]), map_smul' := fun c x => sep (fun n => by simp only [map_smul, hf, RingHom.id_apply]) }
    have hg : ∀ n, ∃ i, F i ≤ (G n).comap g := by
      intro n
      obtain ⟨i,b,hb⟩ := a.property.2 n
      refine ⟨i, fun x hx => ?_⟩
      change f x ∈ G n
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (G n).mkQ (f x) = 0
      rw [hf,hb,LinearMap.comp_apply]
      have hz : (F i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [hz,map_zero]
    refine ⟨⟨g,hg⟩, Subtype.ext ?_⟩
    funext n
    ext x
    exact hf x n
