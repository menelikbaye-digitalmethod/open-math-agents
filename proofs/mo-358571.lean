import OMAStatements.S_mo_358571
import Mathlib
open OMA.S_mo_358571
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358571.main) := by
  intro h
  let f : ℤ →+ ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  have hf (x y : ℤ) : Cell f.ker x y ↔ f x = f y := by
    change f (x-y) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
  have hk (x y : ZMod 2) : Cell ⊥ x y ↔ x = y := by
    change x-y = 0 ↔ _
    exact sub_eq_zero
  have section' (y : ZMod 2) : f (y.val : ℤ) = y := by
    change ((y.val : ℤ) : ZMod 2) = y
    simp
  have loc : LocalEq f.ker ⊥ f := by
    refine ⟨fun y => (y.val : ℤ), ?_, fun x => (hf _ _).2 (section' _), fun y => (hk _ _).2 (section' _).symm⟩
    intro x y e
    rw [(hk _ _).1 e]
    exact (hf _ _).2 rfl
  obtain ⟨g, _, _, u, hu⟩ := (h ℤ (ZMod 2) f.ker ⊥ f (fun x y e => (hk _ _).2 ((hf _ _).1 e))).2 loc
  have eqn := (hk _ _).1 (hu 1)
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have gz : g 1 + g 1 = 0 := by rw [← map_add, two, map_zero]
  have : g 1 = 0 := by omega
  simp [this] at eqn
