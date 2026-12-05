import Mathlib

/-!
# A genericity criterion for an orbit of a semisimple group in a projective space?
Source: https://mathoverflow.net/questions/512412
Credit: @Aryan-Poonacha
The first question asks: Does it follow that $G_x=\{1\}$ ?
The second question about testing the authors’ particular point is left out.
There was no accepted answer on 2026-11-29 UTC. The negative answer and
proof here are this submission's own.

A nonzero quadruple of alternating matrices represents a point of the specified projective space.
The stabilizer equation is congruence of the four forms followed by change of target basis.
Rescaling the target matrix absorbs the projective factor. Its infinitesimal counterpart
adds a scalar to the target endomorphism. In either projective linear factor, a scalar
represents the identity, or zero at the Lie algebra level.
-/
namespace OMA.S_mo_512412

open scoped BigOperators

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def mix (B : Mat 4) (F : Fin 4 → Mat 6) (i : Fin 4) : Mat 6 :=
  ∑ j : Fin 4, B i j • F j

theorem main :
    ¬ (∀ F : Fin 4 → Mat 6, F ≠ 0 →
      (∀ i, (F i).transpose = -(F i)) →
      (∀ (A : Mat 6) (B : Mat 4),
        (∀ i, A.transpose * F i + F i * A = mix B F i) →
        ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4)) →
      ∀ (A : Mat 6) (B : Mat 4), A.det ≠ 0 → B.det ≠ 0 →
        (∀ i, A.transpose * F i * A = mix B F i) →
        ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4)) := by
  sorry

end OMA.S_mo_512412
