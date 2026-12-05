import Mathlib

/-!
# Primitive elements and generators of a closed surface group

MathOverflow 249586 asks how many primitive elements and generators the
Fuchsian group of a compact Riemann surface of genus at least two has.
We use its standard surface-group presentation with ordered relator
the product of the genus-many commutators. Primitive means not a proper
power, as in the Euler product for the Selberg zeta function.

https://mathoverflow.net/questions/249586
-/

namespace OMA.S_mo_249586

abbrev Generator (g : ℕ) := Fin 2 × Fin g

def surfaceRelator (g : ℕ) : FreeGroup (Generator g) :=
  (List.ofFn fun i : Fin g =>
    let a := FreeGroup.of ((0 : Fin 2), i)
    let b := FreeGroup.of ((1 : Fin 2), i)
    a * b * a⁻¹ * b⁻¹).prod

abbrev SurfaceGroup (g : ℕ) := PresentedGroup {surfaceRelator g}

def Primitive {G : Type*} [Group G] (x : G) : Prop :=
  ∀ y : G, ∀ n : ℕ, 2 ≤ n → y ^ n ≠ x

theorem main :
    ∀ g : ℕ, 2 ≤ g → Set.Infinite {x : SurfaceGroup g | Primitive x} ∧
      IsLeast {n : ℕ | ∃ f : Fin n → SurfaceGroup g,
        Subgroup.closure (Set.range f) = ⊤} (2 * g) := by
  sorry

end OMA.S_mo_249586
