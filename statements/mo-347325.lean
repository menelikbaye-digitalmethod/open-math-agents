import Mathlib

/-!
# Total integrated weight does not order the energy supremum

Source: https://mathoverflow.net/questions/347325

An unrestricted supremum of nonnegative degree-two homogeneous energy
is zero if the energy vanishes everywhere and infinite otherwise. This
reduces minimization of (2) to whether an admissible choice has zero
energy on every test function. The squared difference in the source
scales by the square of the scalar, and the conductance is independent of
the test function. The proposed implication from (3) to the comparison
of the suprema in (2) is false. Take both base spaces to be the same finite set, with counting measure on E
and uniform probability measure on E′. Use a singleton auxiliary index, the
identity transport, and uniform densities p = q = 1/n on E. Thus the
pushforward of the measure on E′ is q times counting measure as required.
The auxiliary weight is one. We write P for the stochastic matrix, so the
kernel density in the question is nP. Each row of P sums to one, and each
weight in (3) is min(P(x,y), P(y,x))/n.
In this specialization all real functions belong to the indicated L² space.
As in (2), the supremum ranges over all of L² without a norm restriction,
and it takes values in the extended nonnegative reals.
-/

namespace OMA.S_mo_347325

open scoped ENNReal

def IsKernel {n : ℕ} (r : Fin n → Fin n → ℝ) : Prop :=
  (∀ x y, 0 ≤ r x y) ∧ ∀ x, ∑ y, r x y = 1

noncomputable def weight {n : ℕ} (r : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  min ((n : ℝ)⁻¹ * r x y)
    ((n : ℝ)⁻¹ * r y x)

noncomputable def total {n : ℕ} (r : Fin n → Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, weight r x y

noncomputable def energy {n : ℕ} (r : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, weight r x y * (g x - g y) ^ 2

noncomputable def eta {n : ℕ} (r : Fin n → Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ g : Fin n → ℝ, ENNReal.ofReal (energy r g)

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : V → ℝ≥0∞),
      (∀ (c : ℝ) (g : V), E (c • g) = ENNReal.ofReal (c ^ 2) * E g) →
      ((⨆ g, E g) = 0 ↔ ∀ g, E g = 0) ∧
      ((⨆ g, E g) = ∞ ↔ ∃ g, E g ≠ 0)) ∧
    (∃ r s : Fin 2 → Fin 2 → ℝ,
      IsKernel r ∧ IsKernel s ∧ total r = 1 ∧ total s = 1 ∧ eta r = ∞ ∧ eta s = 0) := by
  sorry

end OMA.S_mo_347325
