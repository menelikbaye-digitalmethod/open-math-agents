import Mathlib

namespace OMA.S_mo_376703

noncomputable def histogram {p n : ℕ} [Fact p.Prime]
    (g : MvPolynomial (Fin n) (ZMod p)) (a : ZMod p) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin n → ZMod p => MvPolynomial.eval x g = a).card

def distance {p : ℕ} [Fact p.Prime] (u v : ZMod p → ℕ) : ℤ :=
  ∑ a, |(u a : ℤ) - (v a : ℤ)|

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 1 < n →
    IsGreatest {d : ℤ | ∃ g h : MvPolynomial (Fin n) (ZMod p),
      histogram g ≠ histogram h ∧ d = distance (histogram g) (histogram h)}
      (2 * (p : ℤ) ^ n) := by sorry

end OMA.S_mo_376703
