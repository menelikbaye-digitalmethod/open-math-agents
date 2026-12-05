import Mathlib

/-! # Adams operation on Q-construction of fields
Source: https://mathoverflow.net/questions/331136

Counterexample to the displayed identification of first-page groups, at
F = 𝔽₂, p = 2, q = 0. The rank-two building is discrete. Each line has a
unique nonzero vector; `point` lists these, in cyclic order. Its reduced
rational H₀ is the augmentation kernel. Group H₀ is the quotient by
coinvariance relations. On the split torus side H₀ with constant rational
coefficients is ℚ.
-/
namespace OMA.S_mo_331136
abbrev V := Fin 2 → ZMod 2

def point : Fin 3 → V := ![![1,0], ![0,1], ![1,1]]

def St : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (∑ i : Fin 3, LinearMap.proj i)

def rel : Submodule ℚ St := Submodule.span ℚ {d | ∃ (g : V ≃ₗ[ZMod 2] V) (e : Equiv.Perm (Fin 3)) (u v : St),
  (∀ i, g (point i) = point (e i)) ∧ (∀ i, v.val i = u.val (e i)) ∧ d = u - v}

theorem main : (Function.Injective point ∧ ∀ v : V, v ≠ 0 ↔ ∃ i, point i = v) ∧
  ¬ Nonempty ((St ⧸ rel) ≃ₗ[ℚ] ℚ) := by sorry
end OMA.S_mo_331136
