import OMAStatements.S_mo_168967
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

-- Collapse the two nonidentity elements of a three-element max monoid.
-- The map has a homomorphic section and a singleton identity-fiber kernel,
-- but its source has three elements while kernel × target has two.

private inductive Three
  | low | mid | high
  deriving DecidableEq

private inductive Two
  | low | high
  deriving DecidableEq

private instance : Fintype Three where
  elems := {.low, .mid, .high}
  complete x := by cases x <;> simp

private instance : Fintype Two where
  elems := {.low, .high}
  complete x := by cases x <;> simp

private abbrev threeMonoid : CommMonoid Three where
  mul x y := if x = .low then y else if y = .low then x else
    if x = .high ∨ y = .high then .high else .mid
  one := .low
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

private abbrev twoMonoid : CommMonoid Two where
  mul x y := if x = .low then y else .high
  one := .low
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  let : CommMonoid Three := threeMonoid
  let : CommMonoid Two := twoMonoid
  let p : Three →* Two := {
    toFun := fun x => if x = .low then .low else .high
    map_one' := by decide
    map_mul' := by decide
  }
  let s : Two →* Three := {
    toFun := fun x => if x = .low then .low else .mid
    map_one' := by decide
    map_mul' := by decide
  }
  have hs : p.comp s = MonoidHom.id Two := by
    ext x
    cases x <;> rfl
  obtain ⟨e⟩ := h Three Two p s hs
  have hk : Fintype.card (MonoidHom.mker p) = 1 := by decide
  have hm : Fintype.card Three = 3 := by decide
  have hn : Fintype.card Two = 2 := by decide
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod, hk, hm, hn] at hc
  exact (by decide : (3 : ℕ) ≠ 1 * 2) hc
