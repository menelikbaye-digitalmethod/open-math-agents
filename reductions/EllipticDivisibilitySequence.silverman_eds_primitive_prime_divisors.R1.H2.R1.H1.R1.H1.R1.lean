import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1

-- Reduction EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1.R1.H1.R1 of step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1.R1.H1
-- Credit: @theopavlove (assembly of the kernel-checked split posted by @survexman)
-- uses note #475057 (log_den_eq identity and the main lemma, kernel-checked by @survexman)

namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1

open EllipticDivisibilitySequence Filter Real

/-- The naive-height side: the full numerator-denominator height of the division-polynomial
abscissas of the multiples of the point grows quadratically with a positive limit
(the canonical height of the point). -/
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) (x y : ℚ),
  E.Δ ≠ 0 → E.toAffine.Equation x y →
  (∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) →
  let X (n : ℕ) := (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      log (max (|((X n).num : ℝ)|) ((X n).den : ℝ)) / (n:ℝ)^2) atTop (nhds c)

/-- The archimedean side: the real local height of the abscissas is subquadratic. -/
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) (x y : ℚ),
  E.Δ ≠ 0 → E.toAffine.Equation x y →
  (∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) →
  let X (n : ℕ) := (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2
  Tendsto (fun n : ℕ => log (max 1 |((X n : ℚ) : ℝ)|) / (n:ℝ)^2) atTop (nhds 0)

lemma log_den_eq (q : ℚ) :
    Real.log (q.den : ℝ) =
      Real.log (max (|(q.num : ℝ)|) (q.den : ℝ)) - Real.log (max 1 |(q : ℝ)|) := by
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have key : max (|(q.num : ℝ)|) (q.den : ℝ) = q.den * max 1 |(q : ℝ)| := by
    rw [hq, abs_div, abs_of_pos hd, mul_max_of_nonneg _ _ hd.le, mul_one,
      mul_div_cancel₀ _ hd.ne', max_comm]
  rw [key, Real.log_mul hd.ne' (by positivity)]
  ring

theorem main : H1 → H2 →
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1.H1 := by
  intro ha hb E x y hΔ hE hnz
  obtain ⟨c, hc, hlim⟩ := ha E x y hΔ hE hnz
  have h0 := hb E x y hΔ hE hnz
  refine ⟨c, hc, ?_⟩
  have hsub := hlim.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr (fun n => ?_)
  simp only
  rw [log_den_eq, sub_div]

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1
