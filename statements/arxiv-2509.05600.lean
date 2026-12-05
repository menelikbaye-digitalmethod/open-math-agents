import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2509_05600

universe u

abbrev Cone (F : Type u) [Field F] :=
  {x : Fin 4 → F // x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 = x 2 ^ 2 + x 3 ^ 2}

noncomputable def convolutionEnergy (F : Type u) [Field F] [Fintype F]
    (f : Cone F → ℂ) : ℝ := by
  classical
  letI := Fintype.ofFinite (Cone F)
  exact ∑ x : Fin 4 → F,
    ‖∑ ab ∈ (Finset.univ.filter fun ab : Cone F × Cone F => ab.1.val + ab.2.val = x),
      f ab.1 * f ab.2‖ ^ 2

noncomputable def inputEnergy (F : Type u) [Field F] [Fintype F]
    (f : Cone F → ℂ) : ℝ := by
  classical
  letI := Fintype.ofFinite (Cone F)
  exact ∑ x : Cone F, ‖f x‖ ^ 2

/-- Theorem 1 in the equivalent convolution form of equation (1.4). -/
theorem main :
    ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
      let q : ℝ := Fintype.card F
      IsLeast
        {C : ℝ | ∀ f : Cone F → ℂ, convolutionEnergy F f ≤ C * (inputEnergy F f) ^ 2}
        ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
          ((q + 1) ^ 2 * (q - 1))) := by
  sorry

end OMA.S_arxiv_2509_05600
