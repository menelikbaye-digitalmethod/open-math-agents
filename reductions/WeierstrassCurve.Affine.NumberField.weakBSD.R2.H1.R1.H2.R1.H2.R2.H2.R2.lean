import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Detect time reflection from the parity of explicit Taylor coefficients at one
positive scale. No bilateral transform or decay at negative infinity is needed
for the local expansion. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2

open MeasureTheory Filter
open scoped BigOperators Topology

/-- The entire coefficient vector has one parity whenever all mixed products vanish. -/
private theorem choose_parity (a : ℕ → ℂ)
    (hmix : ∀ j k : ℕ, a (2*j) * a (2*k+1) = 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ m : ℕ, a m * (-1 : ℂ)^m = ε * a m := by
  classical
  by_cases he : ∀ j : ℕ, a (2*j) = 0
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro m
    by_cases h : m % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = 2*j := ⟨m/2, by omega⟩
      simp [he j]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = 2*j+1 := ⟨m/2, by omega⟩
      simp [pow_succ, pow_mul]
  · push_neg at he
    obtain ⟨j, hj⟩ := he
    have ho (k : ℕ) : a (2*k+1) = 0 := (mul_eq_zero.mp (hmix j k)).resolve_left hj
    refine ⟨1, Or.inl rfl, ?_⟩
    intro m
    by_cases h : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2*k := ⟨m/2, by omega⟩
      simp [pow_mul]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2*k+1 := ⟨m/2, by omega⟩
      simp [ho k]

/-- A local Taylor expansion with a single parity fixes the reflection on the real line. -/
private theorem reflection_from_coefficients {v : ℝ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ t : ℝ, AnalyticAt ℝ v t)
    (hs : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun m : ℕ => a m * (t : ℂ)^m) (v t))
    (hm : ∀ j k : ℕ, a (2*j) * a (2*k+1) = 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ, v (-t) = ε * v t := by
  obtain ⟨ε, hε, hcoeff⟩ := choose_parity a hm
  refine ⟨ε, hε, ?_⟩
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hsneg : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun m : ℕ => a m * ((-t : ℝ) : ℂ)^m) (v (-t)) :=
    hneg.eventually hs
  have hlocal : (fun t : ℝ => v (-t)) =ᶠ[𝓝 0] (fun t => ε * v t) := by
    filter_upwards [hs, hsneg] with t ht hn
    have heq : (fun m : ℕ => ε * (a m * (t : ℂ)^m)) =
        (fun m : ℕ => a m * ((-t : ℝ) : ℂ)^m) := by
      funext m
      calc
        ε * (a m * (t : ℂ)^m) = (ε * a m) * (t : ℂ)^m := (mul_assoc _ _ _).symm
        _ = (a m * (-1 : ℂ)^m) * (t : ℂ)^m := by rw [hcoeff m]
        _ = a m * ((-t : ℝ) : ℂ)^m := by
          rw [Complex.ofReal_neg, neg_eq_neg_one_mul (t : ℂ), mul_pow, mul_assoc]
    have hscaled := ht.mul_left ε
    rw [heq] at hscaled
    exact hn.unique hscaled
  have hl : AnalyticOnNhd ℝ (fun t : ℝ => v (-t)) Set.univ :=
    fun t _ => (ha (-t)).comp (by fun_prop)
  have hr : AnalyticOnNhd ℝ (fun t : ℝ => ε * v t) Set.univ :=
    fun t _ => analyticAt_const.mul (ha t)
  exact fun t => congrFun (hl.eq_of_eventuallyEq hr hlocal) t

/-- The kernel expansion at a positive scale and analytic continuation along the real time axis. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    let A := fun (c : ℝ) (m : ℕ) =>
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((∫ u : Fin (d-1) → ℝ,
          let y := c * n * Real.exp (-(∑ i, u i))
          Real.exp (-(y + ∑ i, Real.exp (u i))) *
            (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) /
          (m.factorial : ℂ)
    ∀ c : ℝ, 0 < c → (∀ t : ℝ, AnalyticAt ℝ (g c) t) ∧
      ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun m : ℕ => A c m * (t : ℂ)^m) (g c t)

/-- At one positive scale every product of an even and an odd arithmetic coefficient vanishes. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let A := fun (c : ℝ) (m : ℕ) =>
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((∫ u : Fin (d-1) → ℝ,
          let y := c * n * Real.exp (-(∑ i, u i))
          Real.exp (-(y + ∑ i, Real.exp (u i))) *
            (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) /
          (m.factorial : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∀ j k : ℕ, A c (2*j) * A c (2*k+1) = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro hreg hmixed K _ _ _ E _ hd
  obtain ⟨c, hc, hm⟩ := hmixed K E hd
  obtain ⟨ha, hs⟩ := hreg K E hd c hc
  obtain ⟨ε, hε, hreflect⟩ := reflection_from_coefficients ha hs hm
  exact ⟨c, hc, ε, hε, hreflect⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2
