import Mathlib

/-!
# MathOverflow 300975, the finite-second-moment dual

Source: https://mathoverflow.net/questions/300975

The question asks whether every continuous linear functional on the signed
Radon measures of finite second moment, with the indicated weak topology,
comes uniquely from integration against a continuous function of quadratic
growth.

On the real line the finite signed Borel measures are Radon. Finite second
moment is expressed by integrability, with respect to total variation, of
every continuous function bounded by a constant times 1 + x squared.
This is equivalent to integrability of 1 + x squared by domination and by
taking that function as a test. The linear pairing is signed integration,
and the weak topology is the coarsest one making all of its tests continuous.
The finite-second-moment question makes all these pairings well-defined.

MathOverflow status: Jochen Wengenroth answered the finite-second-moment question in a comment.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_300975

open MeasureTheory

/-- The continuous real functions of at most quadratic growth. -/
def growth : Submodule ℝ C(ℝ, ℝ) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * (1 + x ^ 2)}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    refine ⟨C + D, add_nonneg hC hD, fun x => ?_⟩
    change |f x + g x| ≤ (C + D) * (1 + x ^ 2)
    calc
      _ ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ C * (1 + x ^ 2) + D * (1 + x ^ 2) := add_le_add (hf x) (hg x)
      _ = _ := (add_mul _ _ _).symm
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x => ?_⟩
    change |c * f x| ≤ |c| * C * (1 + x ^ 2)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)

/-- Signed measures with finite second moment of their total variation. -/
def momentMeasures : Submodule ℝ (SignedMeasure ℝ) where
  carrier := {μ | ∀ f : growth, μ.Integrable (f.val : ℝ → ℝ)}
  zero_mem' := fun _ => VectorMeasure.Integrable.zero_vectorMeasure
  add_mem' := fun hμ hν f => (hμ f).add_vectorMeasure (hν f)
  smul_mem' := fun c _ hμ f => (hμ f).smul_vectorMeasure c

/-- Integration as a bilinear form on moment measures and test functions. -/
noncomputable def pairing : momentMeasures →ₗ[ℝ] growth →ₗ[ℝ] ℝ where
  toFun μ :=
    { toFun := fun f => μ.val.integral (f.val : ℝ → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      map_add' := by
        intro f g
        exact VectorMeasure.integral_add (μ.property f) (μ.property g)
      map_smul' := by
        intro c f
        exact VectorMeasure.integral_smul (f.val : ℝ → ℝ) μ.val
          (ContinuousLinearMap.lsmul ℝ ℝ) c }
  map_add' := by
    intro μ ν
    ext f
    exact VectorMeasure.integral_add_vectorMeasure (μ.property f) (ν.property f)
  map_smul' := by
    intro c μ
    ext f
    exact VectorMeasure.integral_smul_vectorMeasure (f.val : ℝ → ℝ) c

theorem main : Function.Bijective (WeakBilin.eval pairing) := by
  sorry

end OMA.S_mo_300975
