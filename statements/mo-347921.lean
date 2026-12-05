import Mathlib

/-!
# Poincaré connection encode torsion and curvature
Source: https://mathoverflow.net/questions/347921

The curvature of a Poincaré-valued connection is expanded algebraically after
splitting the Poincaré Lie algebra into its Lorentz and translation parts.
The translation part is abelian and the Lorentz part acts on it, so the
Lorentz component is `dω + 1/2 [ω ∧ ω]` and the translation component is
`de + [ω ∧ e]`.
-/

namespace OMA.S_mo_347921

/-- The wedge-bracket of two pointwise fields, evaluated on two arguments. -/
def wedge {A B C X : Type*} [AddGroup C]
    (br : A → B → C) (f : X → A) (g : X → B) (x y : X) : C :=
  br (f x) (g y) - br (f y) (g x)

/-- The semidirect-product bracket of a Lorentz and translation pair. -/
def poincareBracket {G V : Type*} [LieRing G]
    [AddCommGroup V] [LieRingModule G V] (a b : G × V) : G × V :=
  (⁅a.1, b.1⁆, ⁅a.1, b.2⁆ - ⁅b.1, a.2⁆)

def dPair {G V X : Type*} (dG : X → X → G) (dV : X → X → V)
    (x y : X) : G × V := (dG x y, dV x y)

theorem main :
    ∀ {G V X : Type*} [LieRing G] [LieAlgebra ℝ G]
      [AddCommGroup V] [Module ℝ V] [LieRingModule G V]
      (dG : X → X → G) (dV : X → X → V)
      (ω : X → G) (e : X → V) (x y : X),
      dPair dG dV x y +
          (1 / 2 : ℝ) •
            wedge (poincareBracket : (G × V) → (G × V) → (G × V))
              (fun z => (ω z, e z)) (fun z => (ω z, e z)) x y =
        (dG x y +
            (1 / 2 : ℝ) • wedge (fun a b : G => ⁅a, b⁆) ω ω x y,
          dV x y + wedge (fun a (v : V) => ⁅a, v⁆) ω e x y) := by
  sorry

end OMA.S_mo_347921
