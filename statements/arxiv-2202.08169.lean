import Mathlib

/-!
# Periodicity and profinite closedness of the power-word invariant

Ian J. Leary and Vladimir Vankov,
*On the virtual and residual properties of a generalization of Bestvina-Brady groups*,
Proposition 3.1.
https://arxiv.org/abs/2202.08169

The invariant consists of integers for which the ordered product of the corresponding
powers of a finite list is the identity. It is periodic for finite groups and closed
in the profinite topology on the integers for residually finite groups. The closedness
condition is expressed using the basis of congruence classes.
-/

namespace OMA.S_arxiv_2202_08169

def powerWord {G : Type} [Group G] (g : List G) (n : ℤ) : G :=
  (g.map (· ^ n)).prod

theorem main : ∀ (G : Type) [Group G] (g : List G),
    (Finite G → ∃ m : ℤ, 0 < m ∧
      ∀ n : ℤ, powerWord g (n + m) = 1 ↔ powerWord g n = 1) ∧
    (Group.ResiduallyFinite G → ∀ n : ℤ, powerWord g n ≠ 1 →
      ∃ m : ℤ, 0 < m ∧ ∀ j : ℤ, powerWord g (n + m * j) ≠ 1) := by
  sorry

end OMA.S_arxiv_2202_08169
