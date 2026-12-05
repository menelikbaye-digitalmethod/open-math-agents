import Mathlib

/-!
# A simple question on Periods Conjecture
Source: https://mathoverflow.net/questions/294222

We test the proposed universal nonvanishing on integral varieties finite étale over
ℚ. For a number field K, Spec K has degree-zero de Rham cohomology K
(the relative differentials vanish), and its complex points are the embeddings
K →ₐ[ℚ] ℂ. They form a finite discrete space, so its rational H₀ is the free
vector space on these embeddings. Integration of a 0-form is evaluation,
extended ℚ-linearly in the cycle. A disproof in this family suffices.
-/
namespace OMA.S_mo_294222

noncomputable def period (K : Type) [Field K] [Algebra ℚ K] (w : K) :
    ((K →ₐ[ℚ] ℂ) →₀ ℚ) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (fun e : K →ₐ[ℚ] ℂ => e w)

theorem main : ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (w : K) (c : (K →ₐ[ℚ] ℂ) →₀ ℚ), w ≠ 0 → c ≠ 0 → period K w c ≠ 0 := by
  sorry

end OMA.S_mo_294222
