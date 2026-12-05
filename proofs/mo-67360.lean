import OMAStatements.S_mo_67360
import Mathlib
open OMA.S_mo_67360

private def swapComponent (x : Bool × Role) : Bool × Role := (!x.1, x.2)

private def aut : L.Equiv (Bool × Role) (Bool × Role) where
  toFun := swapComponent
  invFun := swapComponent
  left_inv := by
    rintro ⟨b, r⟩
    simp [swapComponent]
  right_inv := by
    rintro ⟨b, r⟩
    simp [swapComponent]
  map_fun' := by
    intro n f
    exact nomatch f
  map_rel' := by
    intro n r x
    cases r
    change Adj (swapComponent (x 0)) (swapComponent (x 1)) ↔ Adj (x 0) (x 1)
    simp only [Adj, swapComponent]
    have hn : ((!(x 0).1) = (!(x 1).1)) ↔ (x 0).1 = (x 1).1 := by
      cases (x 0).1 <;> cases (x 1).1 <;> simp
    rw [hn]

theorem OMA.solution : type_of% @OMA.S_mo_67360.main := by
  intro i ⟨φ, h⟩
  let v : Unit → Bool × Role := fun _ => (i, Role.symbol)
  have hi : φ.Realize v := (h i).2 rfl
  have e : φ.Realize (aut.toFun ∘ v) ↔ φ.Realize v :=
    FirstOrder.Language.StrongHomClass.realize_formula aut φ
  have he : φ.Realize (fun _ : Unit => (!i, Role.symbol)) := e.mpr hi
  have bad := (h (!i)).1 he
  cases i <;> contradiction
