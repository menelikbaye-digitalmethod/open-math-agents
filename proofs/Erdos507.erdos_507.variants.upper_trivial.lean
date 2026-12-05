import FormalConjectures.ErdosProblems.«507»

/-!
SPDX-License-Identifier: Apache-2.0
Existing strip proof: Left to Solve contributors, most recently @jacklarmer.
This revision: @science-prince (WZMStudio), with Codex.
The complete pigeonhole and determinant argument is preserved.
-/

open Asymptotics Filter
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos507.erdos_507.variants.upper_trivial := by
  classical
  apply IsBigO.of_bound 12
  filter_upwards [eventually_ge_atTop (7 : ℕ)] with n hn
  have hnonneg : 0 ≤ Erdos507.α n :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ Real.sInf_nonneg fun _ ⟨_, _, _, h'⟩ => h' ▸ abs_nonneg _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨S, ⟨hS, hball, _⟩, rfl⟩
  have hcoord (p) (hp : p ∈ S) (i : Fin 2) : |p i| ≤ 1 :=
    (Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hball hp)
  let k := n / 3
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let sc (p : ℝ²) : ℝ := (p 0 + 1) * k / 2
  have hsc {p} (hp : p ∈ S) : 0 ≤ sc p ∧ sc p ≤ k := by
    have := abs_le.mp (hcoord p hp 0)
    dsimp [sc]; constructor <;> nlinarith
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 2)
    (t := Finset.range (k + 1)) (fun p hp => Finset.mem_range.mpr
      ((Nat.floor_lt (hsc hp).1).mpr (by push_cast; linarith [(hsc hp).2])))
    (by rw [Finset.card_range, hS]; omega)
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 3) (s := S.filter (⌊sc ·⌋₊ = j)) (by simpa using Nat.succ_le_of_lt hj)
  have hpF (i : Fin 3) := Finset.mem_filter.mp (hp (Set.mem_range_self i))
  have hst (i : Fin 3) := (Nat.floor_eq_iff (hsc (hpF i).1).1).mp (hpF i).2
  dsimp [sc] at hst
  have hx (i j : Fin 3) : |p i 0 - p j 0| ≤ 2 / k := by
    rw [abs_le, ← neg_div, div_le_iff₀ hk, le_div_iff₀ hk]
    constructor <;> linarith [hst i, hst j]
  refine (show Erdos507.minTriangleArea S ≤ _ from csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩ ⟨p, p.injective, fun i => (hpF i).1, rfl⟩).trans ?_
  rw [EuclideanGeometry.triangle_area_eq_det, Matrix.det_fin_three]
  simp
  have h (i j l : Fin 3) :=
    mul_le_mul (hx i j) (hcoord _ (hpF l).1 1) (abs_nonneg _) (by positivity)
  simp only [← abs_mul, mul_one, abs_le] at h
  have : 2 / (k : ℝ) * 3 ≤ 2 * (12 * (n : ℝ)⁻¹) := by
    field_simp
    exact_mod_cast (show 3 * n ≤ k * 12 by omega)
  rw [abs_le]
  constructor <;> linarith [h 0 2 1, h 1 0 2, h 2 1 0]
