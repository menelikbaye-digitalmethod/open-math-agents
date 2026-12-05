import Mathlib

/-! # Extensions of orthogonal groups of torsion quadratic forms
Source: https://mathoverflow.net/questions/106201 -/

namespace OMA.S_mo_106201

/-- Additive automorphisms preserving the form, with multiplication by composition. -/
def isometries {A T : Type*} [AddCommGroup A] (q : A → T) : Subgroup (Equiv.Perm A) where
  carrier := {g | (∀ x y, g (x + y) = g x + g y) ∧ ∀ x, q (g x) = q x}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun hg hh => ⟨fun x y => by
    change _ = _ -- composition of additive maps
    simpa only [Equiv.Perm.mul_apply, hh.1, hg.1],
    fun x => (hg.2 _).trans (hh.2 x)⟩
  inv_mem' := fun {g} hg => ⟨fun x y => by
    apply g.injective
    change g (g.symm (x + y)) = g (g.symm x + g.symm y)
    rw [hg.1]
    simp,
    fun x => by simpa using (hg.2 (g.symm x)).symm⟩

/-- Every normalized extension cocycle for the natural action is a coboundary.
In particular the split extension is the only class for an odd-order discriminant
form, whose quadratic form takes values in `ℚ/ℤ` and is invariant under negation. -/
theorem main : ∀ (A T : Type*) [AddCommGroup A] [Fintype A]
    (q : A → T), Odd (Fintype.card A) → (∀ x, q (-x) = q x) →
    ∀ f : isometries q → isometries q → A,
    (∀ g, f 1 g = 0 ∧ f g 1 = 0) →
    (∀ g h k, f g h + f (g * h) k = g.val (f h k) + f g (h * k)) →
    ∃ b : isometries q → A, b 1 = 0 ∧
      ∀ g h, f g h = b g + g.val (b h) - b (g * h) := by sorry

end OMA.S_mo_106201
