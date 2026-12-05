import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1
import Mathlib.RingTheory.Localization.Integer

-- Reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H4.R1 of step PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H4
-- Credit: @Alewawa

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1

open scoped nonZeroDivisors

/-- Artin's theorem for nonnegative polynomials in at least three variables. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) →
    IsSumSq (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) f)

/-- In each dimension at least three, there is a nonnegative polynomial whose nonzero
square multiples all fail to be sums of `2 ^ n - 1` polynomial squares. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) ∧
    ∀ d : MvPolynomial (Fin n) ℝ, d ≠ 0 → ¬ IsSumSqOfLength (2 ^ n - 1) (d ^ 2 * f)

private theorem clear_denominators {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {m : ℕ} {f : R}
    (hf : IsSumSqOfLength m (algebraMap R K f)) :
    ∃ d : R, d ≠ 0 ∧ IsSumSqOfLength m (d ^ 2 * f) := by
  classical
  obtain ⟨r, hr⟩ := hf
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ r
  choose g hg using hd
  simp only [Algebra.smul_def] at hg
  refine ⟨(d : R), nonZeroDivisors.coe_ne_zero d, g, ?_⟩
  apply IsFractionRing.injective R K
  simp only [map_mul, map_pow, map_sum, hg]
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H4 := by
  intro h1 h2 n hn p hp
  by_contra h
  have hle : p ≤ 2 ^ n - 1 := by omega
  obtain ⟨f, hf, hobstruction⟩ := h2 n hn
  have hrepresentation := (hp _ (h1 n hn f hf)).of_le hle
  obtain ⟨d, hd, hpoly⟩ := clear_denominators hrepresentation
  exact hobstruction d hd hpoly

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1
