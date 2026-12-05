import OMAStatements.S_mo_393615
import Mathlib

open CategoryTheory CategoryTheory.Limits
universe u v w

private theorem obstruction (C : Type w) [Category.{v} C] (S : C)
    (hsmall : ∀ Y : C, Small.{u} (S ⟶ Y))
    (hn : ∃ a b : S ⟶ S, a ≠ b)
    (hp : HasProduct (fun _ : (Σ i : Type u, i) => S)) : False := by
  classical
  rcases hn with ⟨a, b, hab⟩
  let I := Σ i : Type u, i
  let f : I → C := fun _ => S
  letI : HasProduct f := hp
  let P : C := ∏ᶜ f
  letI : Small.{u} (S ⟶ P) := hsmall P
  let e := equivShrink (S ⟶ P)
  let j : (S ⟶ P) → I := fun m => ⟨Shrink (S ⟶ P), e m⟩
  have hj : Function.Injective j := by
    intro x y h
    apply e.injective
    exact eq_of_heq (Sigma.mk.inj h).2
  let p : (i : I) → S ⟶ f i := fun i =>
    if h : ∃ m : S ⟶ P, j m = i then
      if (h.choose ≫ Pi.π f i) = a then b else a
    else a
  let m : S ⟶ P := Pi.lift p
  have h : ∃ n : S ⟶ P, j n = j m := ⟨m, rfl⟩
  have hh := Pi.lift_π p (j m)
  change m ≫ Pi.π f (j m) = p (j m) at hh
  have hchoose : h.choose = m := hj h.choose_spec
  dsimp only [p] at hh
  rw [dif_pos h, hchoose] at hh
  by_cases hq : m ≫ Pi.π f (j m) = a
  · rw [if_pos hq] at hh
    exact hab (hq.symm.trans hh)
  · rw [if_neg hq] at hh
    exact hq hh

theorem OMA.solution : type_of% @OMA.S_mo_393615.main := by
  exact obstruction
