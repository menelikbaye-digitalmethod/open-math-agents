import Mathlib

/-!
# Bergman projection and Berezin transform under ball automorphisms

Formalizes MathOverflow question 472830 on the unit ball of `ℂ^n` (`n ≥ 1`):
for `f ∈ L^∞(Ω)` and an involutive automorphism `φ_λ` of `Ω = B_n` (`φ_λ(λ) = 0`,
`φ_λ ∘ φ_λ = id`), with Bergman projection `P` and Berezin transform `f̃(λ)`,

`‖P(f ∘ φ_λ) - f̃(λ)‖_p = ‖P(f ∘ φ_λ - conj(P(conj(f) ∘ φ_λ)))‖_p`.
-/

namespace OMA.S_mo_472830

noncomputable section

/-- Normalized volume measure on the open unit ball `B_n ⊂ ℂ^n`. -/
def normVol (n : ℕ) : MeasureTheory.Measure (EuclideanSpace ℂ (Fin n)) :=
  ProbabilityTheory.cond MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)

/-- The Bergman reproducing kernel `K(z, w) = (1 - ⟨z, w⟩)^{-(n + 1)}` on `B_n`.
Note that in Mathlib `inner ℂ w z = ∑ i, star (w i) * z i = ⟨z, w⟩` (linear in `z`). -/
def bergmanKernel (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (1 - inner ℂ w z) ^ (-(n + 1 : ℤ))

/-- The Bergman projection `P(g)(z) = ∫ w, g w * K(z, w) ∂(normVol n)`. -/
def bergmanProj (n : ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ w, g w * bergmanKernel n z w ∂(normVol n)

/-- Rudin's involutive automorphism `φ_λ` of the open unit ball `B_n ⊂ ℂ^n`
satisfying `φ_λ(λ) = 0`, `φ_λ(0) = λ`, and `φ_λ ∘ φ_λ = id` on `B_n`. -/
def mobiusBall (n : ℕ) (lam z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  if lam = 0 then -z
  else
    let Pz : EuclideanSpace ℂ (Fin n) := ((inner ℂ lam z) / ((‖lam‖ ^ 2 : ℝ) : ℂ)) • lam
    let Qz : EuclideanSpace ℂ (Fin n) := z - Pz
    (1 - inner ℂ lam z)⁻¹ • (lam - Pz - (Real.sqrt (1 - ‖lam‖ ^ 2) : ℂ) • Qz)

/-- The Berezin transform `f̃(λ) = k_λ(λ)⁻¹ ∫ z, f z * |k_λ(z)|^2 ∂(normVol n)`. -/
def berezinTransform (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (lam : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (bergmanKernel n lam lam)⁻¹ *
    ∫ z, f z * ((‖bergmanKernel n z lam‖ ^ 2 : ℝ) : ℂ) ∂(normVol n)

/-- For `n ≥ 1`, `λ ∈ B_n`, `p ∈ [0, ∞]`, and `f ∈ L^∞(B_n)`,
`‖P(f ∘ φ_λ) - f̃(λ)‖_p = ‖P(f ∘ φ_λ - conj(P(conj(f) ∘ φ_λ)))‖_p`. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (p : ENNReal) (lam : EuclideanSpace ℂ (Fin n)), ‖lam‖ < 1 →
      ∀ (f : EuclideanSpace ℂ (Fin n) → ℂ), MeasureTheory.MemLp f ⊤ (normVol n) →
        MeasureTheory.eLpNorm
            (fun z => bergmanProj n (fun w => f (mobiusBall n lam w)) z - berezinTransform n f lam)
            p (normVol n) =
          MeasureTheory.eLpNorm
            (fun z => bergmanProj n
              (fun w => f (mobiusBall n lam w) -
                star (bergmanProj n (fun ζ => star (f (mobiusBall n lam ζ))) w))
              z)
            p (normVol n) := by
  sorry

end

end OMA.S_mo_472830
