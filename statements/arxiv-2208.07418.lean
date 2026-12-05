import Mathlib

/-!
# Identities with coefficients in simple compact Lie groups (type D case)

Source: https://arxiv.org/abs/2208.07418
Credit: Sudharsan Rajendiran

The abstract conjectures: if G is a simple compact Lie group with trivial center, then every
d-variable non-constant word map with coefficients in G defines a non-constant function on G^d.
It is proved there for types A_r, B_r, E_6 and G_2.

Mathlib has no general notion of a simple compact Lie group, so this file states the conjecture for
the centerless compact simple groups of type D_r (r at least 4), one of the families not covered by
the abstract: G = SO(2r) modulo its center (that is, modulo plus or minus the identity).

Conventions: a word with coefficients in G in d variables is an element of the free product
G * F_d (Monoid.Coprod G (FreeGroup (Fin d))); it is non-constant when it does not lie in the image
of G. Its word map sends x : Fin d → G to the image of w under the homomorphism that is the
identity on G and sends the i-th generator to x i.
-/

namespace OMA.S_arxiv_2208_07418

/-- The compact simple group of type D_r with trivial center: SO(2r) modulo its center. -/
abbrev PSO (r : ℕ) : Type :=
  Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ ⧸
    Subgroup.center (Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ)

/-- The word map of a word with coefficients in G, evaluated at x : Fin d → G. -/
def wordMap {G : Type} [Group G] {d : ℕ} (w : Monoid.Coprod G (FreeGroup (Fin d)))
    (x : Fin d → G) : G :=
  Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w

theorem main :
    ∀ (r d : ℕ), 4 ≤ r → ∀ w : Monoid.Coprod (PSO r) (FreeGroup (Fin d)),
      w ∉ Set.range (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) →
      ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y := by
  sorry

end OMA.S_arxiv_2208_07418
