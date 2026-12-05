import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1

/-! Reduction of the irrational-exponent step into the four-exponentials input, linear
independence of the exponent pairs, and algebraic elimination when both powers are natural. -/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1

/-- The four-exponentials conjecture. -/
def H1 : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

/-- For irrational `x`, the exponent pairs used in the specialization are linearly independent
over `ℚ`. -/
def H2 : Prop :=
  ∀ x : ℝ, Irrational x →
    LinearIndependent ℚ ![1, (x : ℂ)] ∧
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]

/-- If both real powers are natural numbers, then none of the four exponentials in the
specialization is transcendental. -/
def H3 : Prop :=
  ∀ x : ℝ,
    (∃ m : ℕ, (2 : ℝ) ^ x = m) →
    (∃ m : ℕ, (3 : ℝ) ^ x = m) →
    ∀ i j : Fin 2,
      ¬ Transcendental ℚ (Complex.exp
        ((![1, (x : ℂ)] i) * (![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] j)))

theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H2 := by
  intro hfour hlin helm x hi h2x h3x
  obtain ⟨hx, hy⟩ := hlin x hi
  obtain ⟨i, j, hij⟩ := hfour ![1, (x : ℂ)] ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] hx hy
  exact helm x h2x h3x i j hij

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
