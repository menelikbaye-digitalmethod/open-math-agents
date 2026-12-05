import Mathlib

/-! # Monodromy group action on de Rham cohomology
https://mathoverflow.net/questions/439114

Use the twisted cellular model of the twice-punctured affine line (a bouquet
of two circles). In a Legendre period basis the two free generators act by
opposite elementary unipotents of widths 2 and -2. A one-cochain is a pair
of periods, with no two-cell relations; cohomology identifies pairs differing
by a principal cocycle. Test coefficientwise action on these classes.
-/
namespace OMA.S_mo_439114
abbrev V := ℂ × ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def act (g : M) (v : V) : V :=
  (g 0 0 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 1 1 * v.2)
def A : M := !![1, 2; 0, 1]
def B : M := !![1, 0; -2, 1]
noncomputable def boundary (v : V) : V × V := (act A v - v, act B v - v)
def Cohomologous (p q : V × V) : Prop := ∃ v, p - q = boundary v
noncomputable def onPeriods (g : M) (p : V × V) := (act g p.1, act g p.2)
def Flat (g : M) : Prop := ∀ v, act g (act A v) = act A (act g v) ∧ act g (act B v) = act B (act g v)

theorem main : (∀ g : M, Flat g ↔ ∃ c : ℂ, ∀ v : V, act g v = c • v) ∧
    A.det = 1 ∧ ¬ (∀ p q, Cohomologous p q → Cohomologous (onPeriods A p) (onPeriods A q)) := by sorry
end OMA.S_mo_439114
