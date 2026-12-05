import Mathlib

/-! # Getting analytic center manifolds
Source: https://mathoverflow.net/questions/436058 -/

namespace OMA.S_mo_436058

/-- The complexification of a real linearization, in real coordinates. -/
def complexification {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Module.End ℂ (Fin n → ℂ) where
  toFun z i := ∑ j, (A (Pi.single j (1 : ℝ)) i : ℂ) * z j
  map_add' z w := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def IsCenterVector {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop :=
  (fun i => (x i : ℂ)) ∈
    (⨆ b : ℝ, LinearMap.ker ((complexification A -
      ((b : ℂ) * Complex.I) • (LinearMap.id : Module.End ℂ (Fin n → ℂ))) ^ n))

/-- A reflection whose fixed space is the center spectral space makes that
space an analytic invariant (linear) center manifold. -/
theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
      (S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (C : Submodule ℝ (Fin n → ℝ)),
      f 0 = 0 → AnalyticAt ℝ f 0 →
      (∀ x, S (S x) = x) →
      (∀ x, f (S x) = S (f x)) →
      (∀ x, x ∈ C ↔ IsCenterVector (fderiv ℝ f 0) x) →
      (∀ x, S x = x ↔ IsCenterVector (fderiv ℝ f 0) x) →
      ∃ (M : Submodule ℝ (Fin n → ℝ)),
        (∀ x, x ∈ M ↔ IsCenterVector (fderiv ℝ f 0) x) ∧
        (∀ x : M, AnalyticAt ℝ (fun y : M => (y : Fin n → ℝ)) x) ∧
        (∀ x : Fin n → ℝ, x ∈ M → f x ∈ M) := by
  sorry

end OMA.S_mo_436058
