import OMAStatements.S_mo_283449
import Mathlib

namespace Examples283449

open OMA.S_mo_283449

def chain : CommSemigroup (Fin 3) where
  mul := min
  mul_assoc := min_assoc
  mul_comm := min_comm

/-- A two-element left-zero semigroup with two successively adjoined identities. -/
def layeredMul (x y : Fin 4) : Fin 4 :=
  if x < 2 then x else if y < 2 then y else min x y

def layered : Semigroup (Fin 4) where
  mul := layeredMul
  mul_assoc := by decide

def leftZero : Semigroup Bool where
  mul := fun x _ => x
  mul_assoc := by intros; rfl

def rightZero : Semigroup Bool where
  mul := fun _ y => y
  mul_assoc := by intros; rfl

end Examples283449

open Examples283449 OMA.S_mo_283449

theorem OMA.solution : type_of% @OMA.S_mo_283449.main := by
  refine ⟨⟨Fin 3, chain, fun x => decide (x < 2), ?_⟩,
    ⟨Fin 4, layered, fun x => decide (x < 3), ?_⟩,
    ⟨Bool, rightZero, id, ?_⟩, ⟨Bool, leftZero, id, ?_⟩,
    ⟨Fin 4, layered, fun x => decide (x < 3), ?_⟩⟩
  all_goals
    simp only [idealMonoid, idealGroup, leftIdeal, rightIdeal, identityOn] <;> decide
