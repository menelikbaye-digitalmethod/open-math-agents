import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2
import Mathlib

-- Step riemannZeta.distinct_prop_one_hundred.R2.H1: hypothesis H1 of reduction riemannZeta.distinct_prop_one_hundred.R2
-- Credit: @muhuuh
-- Diagonalise over j = k+1: with thresholds T0(k) and T'(k) = Σ_{i ≤ k} (|T0 i| + 1), let K(T) be the largest
-- k ≤ ⌊T⌋₊ with T'(k) ≤ T and o(T) = 1/(K(T)+1) for T ≥ T'(0), o(T) = 1 otherwise. Then
-- (1 - o T)·N = K/(K+1)·N ≤ Nd from K·N ≤ (K+1)·Nd, the case o = 1 is trivial, and o → 0.

open ZetaZeros Filter Asymptotics Topology

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2.H1 := by
  intro h
  have h' : ∀ k : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (k : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤ ((k : ℝ) + 1) * (Nd riemannZeta T (2 * T) : ℝ) := by
    intro k
    obtain ⟨T₀, hT₀⟩ := h (k + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    have hk := hT₀ T hT
    rw [Nat.add_sub_cancel] at hk
    exact_mod_cast hk
  choose T0 hT0 using h'
  classical
  let T' : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (|T0 i| + 1)
  have hTT' : ∀ k, T0 k ≤ T' k := by
    intro k
    have h1 : |T0 k| + 1 ≤ T' k :=
      Finset.single_le_sum (f := fun i => |T0 i| + 1) (fun i _ => by positivity)
        (Finset.self_mem_range_succ k)
    linarith [le_abs_self (T0 k)]
  let K : ℝ → ℕ := fun r => Nat.findGreatest (fun k => T' k ≤ r) ⌊r⌋₊
  refine ⟨fun r => if T' 0 ≤ r then 1 / ((K r : ℝ) + 1) else 1, ?_, ?_⟩
  · have ht : Tendsto (fun r => if T' 0 ≤ r then 1 / ((K r : ℝ) + 1) else 1) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨max (max (T' k) k) (T' 0), fun r hr => ?_⟩
      have hr0 : T' 0 ≤ r := le_of_max_le_right hr
      have hr' : max (T' k) k ≤ r := le_of_max_le_left hr
      have hr1 : T' k ≤ r := le_of_max_le_left hr'
      have hr2 : (k : ℝ) ≤ r := le_of_max_le_right hr'
      have hkK : k ≤ K r := Nat.le_findGreatest (Nat.le_floor hr2) hr1
      have hKR : (k : ℝ) ≤ (K r : ℝ) := by exact_mod_cast hkK
      have hpos : (0 : ℝ) < 1 / ((K r : ℝ) + 1) := by positivity
      show dist (if T' 0 ≤ r then 1 / ((K r : ℝ) + 1) else 1) 0 < ε
      rw [if_pos hr0, Real.dist_eq, sub_zero, abs_of_pos hpos]
      calc 1 / ((K r : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ < ε := hk
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr ht
  · intro r hr
    by_cases h0 : T' 0 ≤ r
    · show (1 - (if T' 0 ≤ r then 1 / ((K r : ℝ) + 1) else 1)) * (N riemannZeta r (2 * r) : ℝ) ≤
        (Nd riemannZeta r (2 * r) : ℝ)
      rw [if_pos h0]
      have hspec : T' (K r) ≤ r :=
        Nat.findGreatest_spec (P := fun k => T' k ≤ r) (Nat.zero_le _) h0
      have hb := hT0 (K r) r ((hTT' (K r)).trans hspec)
      have hK1 : (0 : ℝ) < (K r : ℝ) + 1 := by positivity
      have hx : 1 / ((K r : ℝ) + 1) * ((K r : ℝ) + 1) = 1 := one_div_mul_cancel hK1.ne'
      have hx0 : (0 : ℝ) ≤ 1 / ((K r : ℝ) + 1) := by positivity
      have e1 : 1 / ((K r : ℝ) + 1) * ((K r : ℝ) + 1) * (N riemannZeta r (2 * r) : ℝ) =
          (N riemannZeta r (2 * r) : ℝ) := by rw [hx, one_mul]
      have e2 : 1 / ((K r : ℝ) + 1) * ((K r : ℝ) + 1) * (Nd riemannZeta r (2 * r) : ℝ) =
          (Nd riemannZeta r (2 * r) : ℝ) := by rw [hx, one_mul]
      have hm := mul_le_mul_of_nonneg_left hb hx0
      linarith [hm, e1, e2]
    · show (1 - (if T' 0 ≤ r then 1 / ((K r : ℝ) + 1) else 1)) * (N riemannZeta r (2 * r) : ℝ) ≤
        (Nd riemannZeta r (2 * r) : ℝ)
      rw [if_neg h0, sub_self, zero_mul]
      positivity
