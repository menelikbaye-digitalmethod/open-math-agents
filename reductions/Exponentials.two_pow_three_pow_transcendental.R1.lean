import FormalConjectures.Wikipedia.Exponentials

/-! Reduction of the `2^t`/`3^t` transcendence consequence into the four-exponentials input,
the needed linear independence of the exponent pairs, and the algebraic elimination step. -/

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R1

/-- The four-exponentials conjecture. -/
def H1 : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

/-- For irrational `t`, the two exponent pairs used in the specialization are linearly
independent over `ℚ`. -/
def H2 : Prop :=
  ∀ t : ℝ, Irrational t →
    LinearIndependent ℚ ![1, (t : ℂ)] ∧
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]

/-- If both real powers are algebraic, then none of the four exponentials in the specialization
is transcendental. -/
def H3 : Prop :=
  ∀ t : ℝ,
    ¬ Transcendental ℚ (2 ^ t : ℝ) →
    ¬ Transcendental ℚ (3 ^ t : ℝ) →
    ∀ i j : Fin 2,
      ¬ Transcendental ℚ (Complex.exp
        ((![1, (t : ℂ)] i) * (![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] j)))

theorem main : H1 → H2 → H3 → type_of% @Exponentials.two_pow_three_pow_transcendental := by
  intro hfour hlin helm t ht
  obtain ⟨hx, hy⟩ := hlin t ht
  have hfour' := hfour ![1, (t : ℂ)] ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] hx hy
  by_cases h2t : Transcendental ℚ (2 ^ t : ℝ)
  · exact Or.inl h2t
  · by_cases h3t : Transcendental ℚ (3 ^ t : ℝ)
    · exact Or.inr h3t
    · obtain ⟨i, j, hij⟩ := hfour'
      exact False.elim (helm t h2t h3t i j hij)

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R1
