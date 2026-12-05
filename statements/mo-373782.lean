import Mathlib
/-! # Non-commutative duality II: the two algebras of a groupoid
https://mathoverflow.net/questions/373782

A reconstruction obstruction among finite one-object groupoids: the cyclic and Klein four groups have isomorphic complex convolution star-algebras, even with the unit-space diagonal marked.
-/
namespace OMA.S_mo_373782
abbrev C := ZMod 4
abbrev V := ZMod 2 × ZMod 2
noncomputable def conv {G : Type} [Fintype G] [AddGroup G] (f g : G → ℂ) (x : G) := ∑ y, f y * g (x-y)
def adj {G : Type} [AddGroup G] (f : G → ℂ) (x : G) := star (f (-x))
def diag {G : Type} [Zero G] [DecidableEq G] (z : ℂ) (x : G) := if x = 0 then z else 0
theorem main : (¬ Nonempty (C ≃+ V)) ∧ ∃ e : (C → ℂ) ≃ₗ[ℂ] (V → ℂ),
  (∀ f g, e (conv f g) = conv (e f) (e g)) ∧ (∀ f, e (adj f) = adj (e f)) ∧ (∀ z, e (diag z) = diag z) := by sorry
end OMA.S_mo_373782
