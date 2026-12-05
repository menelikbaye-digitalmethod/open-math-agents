import Mathlib

namespace OMA.S_mo_424656

open Ordinal Cardinal Set

inductive Hull (a b : Ordinal.{u}) (prev : ∀ y : Ordinal.{u}, y < a → Ordinal.{u}) :
    Ordinal.{u} → Prop where
  | seed {y} : y < b → Hull a b prev y
  | zero : Hull a b prev 0
  | big : Hull a b prev ω₁
  | add {y z} : Hull a b prev y → Hull a b prev z → Hull a b prev (y + z)
  | power {y} : Hull a b prev y → Hull a b prev (ω ^ y)
  | earlier {y} (h : y < a) : Hull a b prev y → Hull a b prev (prev y h)

def Candidates (a : Ordinal.{u}) (prev : ∀ y : Ordinal.{u}, y < a → Ordinal.{u}) :
    Set Ordinal.{u} :=
  {b | b < ω₁ ∧ ∀ y < ω₁, Hull a b prev y ↔ y < b}

noncomputable def psi : Ordinal.{u} → Ordinal.{u} :=
  wellFounded_lt.fix (fun a prev => sInf (Candidates a prev))

def C (a b : Ordinal.{u}) : Set Ordinal.{u} :=
  {y | Hull a b (fun z _ => psi z) y}

theorem main : ∀ a : Ordinal.{u}, psi a < ω₁ ∧
    Ordinal.typein (α := C a (psi a)) (· < ·) ⟨ω₁, Hull.big⟩ =
      Ordinal.lift.{u+1} (psi a) := by
  sorry

end OMA.S_mo_424656
