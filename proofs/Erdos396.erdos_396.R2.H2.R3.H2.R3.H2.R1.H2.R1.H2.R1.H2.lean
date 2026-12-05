import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H2: the primes have density zero. By
-- Chebyshev's upper bound (Chebyshev.eventually_primeCounting_le with epsilon = 1), eventually
-- pi(x) <= (log 4 + 1) x / log x, and eventually log x >= A (log 4 + 1). For natural X beyond both
-- thresholds, the primes below X number at most pi(X), so A times their number is at most X.

namespace OMAStepE396PrimeDensity

open Filter

theorem density (A : ℕ) (_hA : 1 ≤ A) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((Finset.range X).filter Nat.Prime).card ≤ X := by
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in atTop, (A : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) < x := eventually_gt_atTop 1
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  have hXr : x₀ ≤ (X : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast hX)
  obtain ⟨hpi, hlog, hgt⟩ := hx₀ X hXr
  rw [Nat.floor_natCast] at hpi
  have hsub : (Finset.range X).filter Nat.Prime ⊆ Nat.primesBelow (X + 1) := by
    intro p hp
    obtain ⟨hpX, hpp⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_range] at hpX
    exact Nat.mem_primesBelow.mpr ⟨by omega, hpp⟩
  have hcard : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    have := Finset.card_le_card hsub
    rwa [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ] at this
  have hlogpos : 0 < Real.log X := Real.log_pos hgt
  have hcardR : (((Finset.range X).filter Nat.Prime).card : ℝ) ≤
      (Real.log 4 + 1) * X / Real.log X := by
    have : (((Finset.range X).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      exact_mod_cast hcard
    exact this.trans hpi
  have key : (A : ℝ) * (((Finset.range X).filter Nat.Prime).card : ℝ) ≤ X := by
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (A : ℝ) * (((Finset.range X).filter Nat.Prime).card : ℝ)
        ≤ A * ((Real.log 4 + 1) * X / Real.log X) := mul_le_mul_of_nonneg_left hcardR hA0
      _ = (A * (Real.log 4 + 1)) * X / Real.log X := by ring
      _ ≤ Real.log X * X / Real.log X := by gcongr
      _ = X := by field_simp
  exact_mod_cast key

end OMAStepE396PrimeDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H2 :=
  fun A hA => OMAStepE396PrimeDensity.density A hA
