import Mathlib

/-! # Restriction of discrete series
https://mathoverflow.net/questions/306090

Concrete compact symmetric pair SU(2), U(1). In the standard two-parameter
matrix model the diagonal maximal torus is given by b = 0 (the fixed group
of conjugation by diag(i,-i)). For compact groups finite-dimensional unitary
representations are discrete series exactly when irreducible.
-/
namespace OMA.S_mo_306090
abbrev V := ℂ × ℂ
def special (a b : ℂ) : Prop := Complex.normSq a + Complex.normSq b = 1
def act (a b : ℂ) (v : V) : V :=
  (a*v.1 + b*v.2, - (star b)*v.1 + (star a)*v.2)
def irreducibleOn (S : ℂ → ℂ → Prop) : Prop :=
  ∀ W : Submodule ℂ V, (∀ a b, S a b → ∀ v ∈ W, act a b v ∈ W) → W = ⊥ ∨ W = ⊤
theorem main : irreducibleOn special → irreducibleOn (fun a b => special a b ∧ b = 0) := by sorry
end OMA.S_mo_306090
