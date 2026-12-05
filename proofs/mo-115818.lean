import OMAStatements.S_mo_115818
import Mathlib

namespace OMA.Counter115818
open CategoryTheory MonoidalCategory

structure Arr (a b : Bool) where
  same : a = b
  label : ℤ

theorem Arr.ext {a b} {f g : Arr a b} (h : f.label = g.label) : f = g := by
  cases f; cases g; congr

instance : Category Bool where
  Hom := Arr
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.same.trans g.same, f.label + g.label⟩
  id_comp _ := Arr.ext (zero_add _)
  comp_id _ := Arr.ext (add_zero _)
  assoc _ _ _ := Arr.ext (add_assoc ..)

def iso {a b : Bool} (e : a = b) (n : ℤ) : a ≅ b where
  hom := ⟨e,n⟩
  inv := ⟨e.symm,-n⟩
  hom_inv_id := Arr.ext (add_neg_cancel n)
  inv_hom_id := Arr.ext (neg_add_cancel n)

instance : MonoidalCategory Bool where
  tensorObj := xor
  tensorUnit := false
  whiskerLeft a _ _ f := ⟨congrArg (xor a) f.same, f.label⟩
  whiskerRight f a := ⟨congrArg (fun b => xor b a) f.same, f.label⟩
  tensorHom f g := ⟨congrArg₂ xor f.same g.same, f.label + g.label⟩
  associator a b c := iso (by cases a <;> cases b <;> cases c <;> rfl) 0
  leftUnitor a := iso (by cases a <;> rfl) 0
  rightUnitor a := iso (by cases a <;> rfl) 0
  tensorHom_def _ _ := Arr.ext rfl
  id_tensorHom_id _ _ := Arr.ext rfl
  tensorHom_comp_tensorHom _ _ _ _ := Arr.ext (by change (_ + _) + (_ + _) = (_ + _) + (_ + _); abel)
  whiskerLeft_id _ _ := Arr.ext rfl
  id_whiskerRight _ _ := Arr.ext rfl
  associator_naturality _ _ _ := Arr.ext (by change (_ + _ + _) + 0 = 0 + (_ + (_ + _)); abel)
  leftUnitor_naturality _ := Arr.ext (by change _ + 0 = 0 + _; abel)
  rightUnitor_naturality _ := Arr.ext (by change _ + 0 = 0 + _; abel)
  pentagon _ _ _ _ := Arr.ext rfl
  triangle _ _ := Arr.ext rfl

def q (a b : Bool) : a ⊗ b ≅ b ⊗ a := iso (by cases a <;> cases b <;> rfl) (if a && b then 1 else 0)

end OMA.Counter115818

open CategoryTheory MonoidalCategory OMA.Counter115818

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115818.main) := by
  intro h
  obtain ⟨b,hb⟩ := (h Bool q).mp (by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X X' Y Y' f g
      have hf := f.same
      have hg := g.same
      subst X'; subst Y'
      apply Arr.ext
      change (_ + _) + _ = _ + (_ + _)
      abel
    · intro X; cases X <;> apply Arr.ext <;> rfl
    · intro X; cases X <;> apply Arr.ext <;> rfl
    · intro X Y Z; cases X <;> cases Y <;> cases Z <;> apply Arr.ext <;> rfl)
  have hh := b.hexagon_forward true true true
  rw [hb] at hh
  have he := congrArg Arr.label hh
  change (0 : ℤ) = 2 at he
  omega
