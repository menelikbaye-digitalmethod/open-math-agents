import OMAStatements.S_mo_416122
import Mathlib
open OMA.S_mo_416122
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416122.main) := by
  intro h
  have hp : Products := by
    intro I D
    let P : Obj := ⟨∀ i, D i, ⟨fun i => (D i).inhabited'.some⟩⟩
    refine ⟨P, fun i x => x i, ?_⟩
    intro X a
    refine ⟨fun x i => a i x, fun _ => rfl, ?_⟩
    intro u hu
    funext x i
    exact congrFun (hu i) x
  have hs : Split := by
    intro X e he
    let Y : Obj := ⟨{x : X // e x = x}, ⟨⟨e X.inhabited'.some, congrFun he _⟩⟩⟩
    refine ⟨Y, fun x => x.1, fun x => ⟨e x, congrFun he x⟩, rfl, ?_⟩
    funext y
    exact Subtype.ext y.2
  have ha : ArrowLimits := by
    intro A B f
    refine ⟨A, id, f, rfl, ?_⟩
    intro X a b hab
    exact ⟨a, ⟨rfl, hab⟩, fun _ hu => hu.1⟩
  let B : Obj := ⟨Bool, inferInstance⟩
  obtain ⟨L, p, hp', _⟩ := h hp hs ha B B (fun _ => true) (fun _ => false)
  have bad : true = false := congrFun hp' L.inhabited'.some
  contradiction
