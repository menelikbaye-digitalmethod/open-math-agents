import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2
import Mathlib

-- Step Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H1: hypothesis H1 of reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2
-- Credit: @muhuuh
-- For real x ≥ N+1 let m = ⌊x⌋₊ ≥ N; the count up to x is the count up to m, and
-- (x^0.3389)^10000 = x^3389 < (m+1)^3389 < C(m)^10000; take 10000-th roots.

open Filter

namespace OMA.B1Erdos1057

theorem bridge (Q : ℕ → Prop) (N : ℕ)
    (hN : ∀ m : ℕ, N ≤ m → (m + 1) ^ 3389 < ({n : ℕ | Q n ∧ n ≤ m}.ncard) ^ 10000) :
    ∀ᶠ x in atTop, (({n : ℕ | Q n ∧ (n : ℝ) ≤ x}.ncard : ℕ) : ℝ) > x ^ (0.3389 : ℝ) := by
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hNm : N ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  have hxm : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hset : {n : ℕ | Q n ∧ (n : ℝ) ≤ x} = {n : ℕ | Q n ∧ n ≤ ⌊x⌋₊} := by
    ext n
    simp only [Set.mem_setOf_eq]
    rw [Nat.le_floor_iff hx0]
  rw [hset, gt_iff_lt]
  have key := hN ⌊x⌋₊ hNm
  have key' : (((⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 3389 <
      (({n : ℕ | Q n ∧ n ≤ ⌊x⌋₊}.ncard : ℕ) : ℝ) ^ 10000 := by
    exact_mod_cast key
  have h1 : x ^ (3389 : ℕ) < (((⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 3389 :=
    pow_lt_pow_left₀ hxm hx0 (by norm_num)
  have h2 : (x ^ (0.3389 : ℝ)) ^ (10000 : ℕ) = x ^ (3389 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (0.3389 : ℝ)) 10000, ← Real.rpow_mul hx0,
      ← Real.rpow_natCast x 3389]
    norm_num
  refine lt_of_pow_lt_pow_left₀ 10000 (Nat.cast_nonneg _) ?_
  rw [h2]
  exact h1.trans key'

end OMA.B1Erdos1057

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H1 := by
  rintro ⟨N, hN⟩
  exact OMA.B1Erdos1057.bridge _ N hN
