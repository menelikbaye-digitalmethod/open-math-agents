import OMAReductions.R_Erdos1029_erdos_1029_R2
import Mathlib

-- Reduction Erdos1029.erdos_1029.R2.H2.R2 of step Erdos1029.erdos_1029.R2.H2
-- Credit: @alpofreely

/-!
# One-Step Summable Multiplicative Deficit Reduction for `Erdos1029.erdos_1029.R2.H2`

Reduces `Erdos1029.erdos_1029.R2.H2` (all-pairs quasimonotonicity of
`f k = R(k) / (k * 2^(k/2))`) to a sharp one-step lower bound on the consecutive ratio
`R(k + 1) / R(k)` allowing a summable nonnegative multiplicative deficit `ε k`:

* `H1` (Summable Multiplicative Deficit Telescoping Theorem, standalone provable theorem):
  if `0 ≤ f j`, `0 ≤ ε j`, `f j ≤ exp (ε j) * f (j + 1)` for `j ≥ K`, and all partial sums
  `∑ j ∈ Ico K m, ε j ≤ S`, then `f k ≤ exp S * f m` for all `K ≤ k ≤ m`.
* `H2` (One-Step Diagonal Ramsey Growth up to Summable Deficit):
  existence of `ε ≥ 0` with uniformly bounded partial sums `≤ S` and `K ≥ 1` such that for all
  `k ≥ K`, `((k + 1) / k) * √2 * exp (-ε k) * R(k) ≤ R(k + 1)`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H2_R2

open Filter Finset SimpleGraph
open scoped BigOperators

/-- Summable Multiplicative Deficit Telescoping Theorem:
if `0 ≤ f j`, `0 ≤ ε j`, `f j ≤ Real.exp (ε j) * f (j + 1)` for all `j ≥ K`, and the partial
sums `∑ j ∈ Finset.Ico K m, ε j` are bounded above by `S`, then `f k ≤ Real.exp S * f m` for all
`K ≤ k ≤ m`. -/
def H1 : Prop :=
  ∀ (f ε : ℕ → ℝ) (K : ℕ) (S : ℝ),
    (∀ j : ℕ, K ≤ j → 0 ≤ f j ∧ 0 ≤ ε j ∧ f j ≤ Real.exp (ε j) * f (j + 1)) →
    (∀ m : ℕ, K ≤ m → ∑ j ∈ Finset.Ico K m, ε j ≤ S) →
    ∀ k m : ℕ, K ≤ k → k ≤ m → f k ≤ Real.exp S * f m

/-- One-Step Diagonal Ramsey Growth up to Summable Deficit:
there exist `ε : ℕ → ℝ`, `K ≥ 1`, and `S : ℝ` with `0 ≤ ε j` and uniformly bounded partial sums
`∑ j ∈ Finset.Ico K m, ε j ≤ S` such that for all `k ≥ K`,
`((k + 1) / k) * Real.sqrt 2 * Real.exp (-ε k) * R(k) ≤ R(k + 1)`. -/
def H2 : Prop :=
  ∃ (ε : ℕ → ℝ) (K : ℕ) (S : ℝ),
    1 ≤ K ∧
    (∀ j : ℕ, K ≤ j → 0 ≤ ε j) ∧
    (∀ m : ℕ, K ≤ m → ∑ j ∈ Finset.Ico K m, ε j ≤ S) ∧
    (∀ k : ℕ, K ≤ k →
      ((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.sqrt 2 * Real.exp (-ε k) *
        (SimpleGraph.diagonalRamsey k : ℝ) ≤ (SimpleGraph.diagonalRamsey (k + 1) : ℝ))

lemma two_rpow_succ_half (k : ℕ) :
    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt 2 := by
  have hsplit : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + (1 : ℝ) / 2 := by
    push_cast
    ring
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]

lemma ratio_step_of_ramsey_step {k : ℕ} {e : ℝ} (hk : 1 ≤ k)
    (hstep : ((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.sqrt 2 * Real.exp (-e) *
      (SimpleGraph.diagonalRamsey k : ℝ) ≤ (SimpleGraph.diagonalRamsey (k + 1) : ℝ)) :
    (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤
      Real.exp e *
        ((SimpleGraph.diagonalRamsey (k + 1) : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrtpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexppos : (0 : ℝ) < Real.exp e := Real.exp_pos e
  have hden1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [two_rpow_succ_half]
    positivity
  have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hexppos.le hden1.le)
  have hlhs :
      Real.exp e / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.sqrt 2 * Real.exp (-e) *
          (SimpleGraph.diagonalRamsey k : ℝ)) =
      (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
    rw [two_rpow_succ_half, Real.exp_neg]
    field_simp [hkpos.ne', hk1pos.ne', hpowpos.ne', hsqrtpos.ne', hexppos.ne']
  have hrhs :
      Real.exp e / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        (SimpleGraph.diagonalRamsey (k + 1) : ℝ) =
      Real.exp e *
        ((SimpleGraph.diagonalRamsey (k + 1) : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))) := by
    ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H2 := by
  rintro hTele ⟨ε, K, S, hK1, hε0, hsum, hstep⟩
  let f : ℕ → ℝ := fun k =>
    (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))
  refine ⟨Real.exp S, Real.exp_pos S, eventually_atTop.mpr ⟨K, fun k hk m hkm => ?_⟩⟩
  refine hTele f ε K S ?_ hsum k m hk hkm
  intro j hj
  refine ⟨?_, hε0 j hj, ?_⟩
  · dsimp [f]
    positivity
  · exact ratio_step_of_ramsey_step (le_trans hK1 hj) (hstep j hj)

end OMA.R_Erdos1029_erdos_1029_R2_H2_R2
