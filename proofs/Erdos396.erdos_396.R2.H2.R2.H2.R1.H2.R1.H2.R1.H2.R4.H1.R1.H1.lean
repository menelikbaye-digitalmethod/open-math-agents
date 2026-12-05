import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1
import Mathlib.NumberTheory.Chebyshev

open Finset

theorem oma_pi_sublinear (K : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → K * Nat.primeCounting X ≤ X := by
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (K : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < x := Filter.eventually_gt_atTop 1
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  have hxX : x₀ ≤ (X : ℝ) := Nat.ceil_le.mp hX
  obtain ⟨hpi, hlog, hgt⟩ := hx₀ X hxX
  rw [Nat.floor_natCast] at hpi
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos hgt
  have hlogne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hreal : (K : ℝ) * (Nat.primeCounting X : ℝ) ≤ (X : ℝ) := by
    calc (K : ℝ) * (Nat.primeCounting X : ℝ)
        ≤ (K : ℝ) * ((Real.log 4 + 1) * X / Real.log X) :=
          mul_le_mul_of_nonneg_left hpi hK0
      _ = ((K : ℝ) * (Real.log 4 + 1)) * X / Real.log X := by ring
      _ ≤ Real.log X * X / Real.log X := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_right hlog hX0
      _ = X := by field_simp
  exact_mod_cast hreal

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1.H1
  intro K
  obtain ⟨X₀, hX₀⟩ := oma_pi_sublinear K
  refine ⟨X₀, fun X hX => ?_⟩
  have e : ((range (X + 1)).filter Nat.Prime).card = Nat.primeCounting X :=
    Nat.primesLE_card_eq_primeCounting X
  rw [e]
  exact hX₀ X hX
