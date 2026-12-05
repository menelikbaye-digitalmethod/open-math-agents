import Mathlib

/-! Source: https://mathoverflow.net/questions/251385 -/

namespace OMA.S_mo_251385

open Order

/-- Pairs whose supremum is the given element. -/
abbrev Decomposition {A : Type*} [SemilatticeSup A] (a : A) :=
  {p : WithBot A × WithBot A // p.1 ⊔ p.2 = (a : WithBot A)}

/-- Adjoin a value at the formal bottom used for an empty part. -/
def extend {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] [OrderBot B]
    (f : SupHom A B) : SupHom (WithBot A) B where
  toFun x := match x with
    | none => ⊥
    | some a => f a
  map_sup' x y := by
    induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
      simp [← WithBot.coe_sup, map_sup]

/-- The pointwise formula for the greatest lower bound of two supremum homomorphisms. -/
def meetValue {A B : Type*} [SemilatticeSup A] [CompleteLattice B]
    (f g : SupHom A B) (a : A) : B :=
  ⨅ p : Decomposition a, extend f p.val.1 ⊔ extend g p.val.2

/-- Binary-supremum homomorphisms from a distributive lattice into a coframe form a distributive lattice, with meets given by infima over all binary decompositions. -/
theorem main : ∀ {A B : Type*} [DistribLattice A] [Order.Coframe B],
  ∃ meet : SupHom A B → SupHom A B → SupHom A B,
    (∀ f g a, meet f g a = meetValue f g a) ∧
    (∀ f g, IsGreatest (Set.Iic f ∩ Set.Iic g) (meet f g)) ∧
    ∀ f g h, h ⊔ meet f g = meet (h ⊔ f) (h ⊔ g) := by sorry

end OMA.S_mo_251385
