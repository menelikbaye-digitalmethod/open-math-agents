import Mathlib

/-! Computation of the Galois cohomology of algebraic number field
https://mathoverflow.net/questions/250089 -/
namespace OMA.S_mo_250089
abbrev G := Equiv.Perm (Fin 3)
abbrev U (L : Type*) [Field L] := (NumberField.RingOfIntegers L)ˣ
def s : G := Equiv.swap 0 1
def t : G := Equiv.swap 0 1 * Equiv.swap 1 2
variable {L : Type*} [Field L] [Algebra ℚ L]
def onIntegers (e : L ≃ₐ[ℚ] L) : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers L where
  toFun x := ⟨e x, IsIntegral.map (e.restrictScalars ℤ) x.property⟩
  map_one' := Subtype.ext (map_one e)
  map_zero' := Subtype.ext (map_zero e)
  map_mul' x y := Subtype.ext (map_mul e (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add e (x : L) (y : L))
variable (ε : G ≃* (L ≃ₐ[ℚ] L))
def act (g : G) : U L →* U L := Units.map (onIntegers (ε g)).toMonoidHom
def cocycles : Subgroup (G → U L) where
  carrier := {f | ∀ g h, f (g*h) = f g * act ε g (f h)}
  one_mem' := by simp
  mul_mem' := by
    intro f k hf hk
    change ∀ g h, f (g*h) = f g * act ε g (f h) at hf
    change ∀ g h, k (g*h) = k g * act ε g (k h) at hk
    intro g h
    simp only [Pi.mul_apply, hf, hk, map_mul]
    ac_rfl
  inv_mem' := by
    intro f hf
    change ∀ g h, f (g*h) = f g * act ε g (f h) at hf
    intro g h
    simp [hf, mul_comm]
def evalPair : cocycles ε →* U L × U L where
  toFun f := (f.val s, f.val t)
  map_one' := rfl
  map_mul' _ _ := rfl
def recipe (p : U L × U L) (g : G) : U L :=
  if g = 1 then 1 else if g = t then p.2 else if g = t*t then p.2 * act ε t p.2
  else if g = s then p.1 else if g = t*s then p.2 * act ε t p.1
  else (p.2 * act ε t p.2) * act ε (t*t) p.1
def test (p : U L × U L) : Prop :=
  ∀ g, recipe ε p (g*s) = recipe ε p g * act ε g p.1 ∧
       recipe ε p (g*t) = recipe ε p g * act ε g p.2
def principalPair : U L →* U L × U L where
  toFun u := (act ε s u * u⁻¹, act ε t u * u⁻¹)
  map_one' := by simp
  map_mul' u v := by ext <;> simp [mul_comm, mul_left_comm, mul_assoc]

theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (_ : Module.finrank ℚ L = 6) (ε : G ≃* (L ≃ₐ[ℚ] L)),
    Function.Injective (evalPair ε) ∧
    (∀ p, p ∈ (evalPair ε).range ↔ test ε p) ∧
    (∃ d : U L →* cocycles ε,
      (∀ u g, (d u).val g = act ε g u * u⁻¹) ∧
      ∃ E : (cocycles ε ⧸ d.range) ≃* ((evalPair ε).range ⧸
          (d.range.map ((evalPair ε).rangeRestrict))),
        (∀ u, evalPair ε (d u) = principalPair ε u) ∧
        Nat.card (cocycles ε ⧸ d.range) = (d.range.map ((evalPair ε).rangeRestrict)).index) := by sorry
end OMA.S_mo_250089
