import Mathlib

/-!
# A stable radical invariant of alternating trilinear forms

Source: https://mathoverflow.net/questions/297417

For a finite module with an alternating trilinear form, count the vectors
whose contraction with the form is zero. This count is multiplicative under
orthogonal direct sum, and it distinguishes a nonzero form from the zero
form on the same module even after adding any common summand. This applies
to modules over the residue ring of a prime power.
-/

namespace OMA.S_mo_297417

abbrev Form (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  V [⋀^Fin 3]→ₗ[R] R

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def radical (f : Form R V) : Set V :=
  {x | ∀ y z : V, f ![x, y, z] = 0}

def directSumForm (f : Form R V) (g : Form R W) : Form R (V × W) :=
  f.compLinearMap (LinearMap.fst R V W) + g.compLinearMap (LinearMap.snd R V W)

theorem main : ∀ (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Finite V] [Finite W]
    (f : Form R V) (g : Form R W),
    Nat.card (radical (directSumForm f g)) =
      Nat.card (radical f) * Nat.card (radical g) ∧
    ∀ e : (V × W) ≃ₗ[R] (V × W),
      (∀ u : Fin 3 → V × W, directSumForm f g u = directSumForm (0 : Form R V) g ((⇑e) ∘ u)) →
      f = 0 := by
  sorry

end OMA.S_mo_297417
