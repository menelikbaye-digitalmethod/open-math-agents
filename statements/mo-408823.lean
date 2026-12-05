import Mathlib

namespace OMA.S_mo_408823

/-- A bounded linear operator between real normed spaces is absolutely summing if it maps every
unconditionally convergent series to an absolutely convergent series. -/
def IsAbsolutelySumming {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, Summable x → Summable (fun i => ‖T (x i)‖)

/-- The bounded linear operator of coordinatewise multiplication `M_z : ℓ_p → ℓ_q`, `x ↦ z * x`,
for `z ∈ ℓ_q` with `1 ≤ p` and `1 ≤ q`. -/
noncomputable def mulOp (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (z : lp (fun _ : ℕ => ℝ) q) :
    lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) q :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => z n * x n, by
          have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
          refine (z.2.const_mul ‖x‖).mono' fun n => ?_
          rw [norm_mul, norm_mul, norm_norm, mul_comm ‖x‖]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x n) (norm_nonneg _)⟩
      map_add' := fun x y => by ext n; exact mul_add (z n) (x n) (y n)
      map_smul' := fun c x => by ext n; exact mul_left_comm (z n) c (x n) }
    ‖z‖
    fun x => by
      have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
      have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
      have hle :
          ‖(⟨fun n => z n * x n, by
            refine (z.2.const_mul ‖x‖).mono' fun n => ?_
            rw [norm_mul, norm_mul, norm_norm, mul_comm ‖x‖]
            exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x n) (norm_nonneg _)⟩ :
              lp (fun _ : ℕ => ℝ) q)‖ ≤
          ‖‖x‖ • z‖ := by
        refine lp.norm_mono hq0 fun n => ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_norm]
        rw [mul_comm ‖x‖]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x n) (norm_nonneg _)
      simpa [norm_smul, mul_comm] using hle

/-- Problem from MathOverflow 408823: Let `p ∈ (2, ∞)`, `p' ∈ (1, ∞)` with `1/p + 1/p' = 1`,
and `z ∈ ℓ_{p'}`. Is the coordinatewise multiplication operator `M_z : ℓ_p → ℓ_{p'}` absolutely
summing? -/
theorem main :
    ∀ (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      2 < p → p < ⊤ → 1 < q → q < ⊤ → 1 / p.toReal + 1 / q.toReal = 1 →
      ∀ (z : lp (fun _ : ℕ => ℝ) q), IsAbsolutelySumming (mulOp p q z) := by
  sorry

end OMA.S_mo_408823
