import OMAReductions.R_Erdos510_erdos_510_R1
import Mathlib

open Real Filter
open scoped Finset

theorem OMA.solution : OMA.R_Erdos510_erdos_510_R1.H1 := by
  intro h
  obtain ⟨k, N₀, hk, hN⟩ := h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN0 A hA0 hAc => ?_⟩
  obtain ⟨q, hq1, hq2, hneg, hbig⟩ := hN N hN0 A hA0 hAc
  refine ⟨Real.arccos q, ?_⟩
  have hq1' : (-1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2' : (q : ℝ) ≤ 1 := by exact_mod_cast hq2
  have hcos : ∀ n : ℕ, Real.cos (n * Real.arccos q) =
      (((Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q : ℚ) : ℝ) := by
    intro n
    have h1 := Polynomial.Chebyshev.T_real_cos (Real.arccos q) (n : ℤ)
    rw [Real.cos_arccos hq1' hq2'] at h1
    push_cast at h1
    rw [← h1]
    have hm := Polynomial.Chebyshev.map_T (Rat.castHom ℝ) (n : ℤ)
    rw [← hm, Polynomial.eval_map]
    exact Polynomial.eval₂_hom (Rat.castHom ℝ) q
  set S : ℚ := ∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q with hSdef
  have hsum : ∑ n ∈ A, Real.cos (n * Real.arccos q) = (S : ℝ) := by
    rw [hSdef, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun n _ => hcos n)
  rw [hsum]
  have hSneg : (S : ℝ) < 0 := by exact_mod_cast hneg
  have hbigR : (N : ℝ) < (k : ℝ) ^ 2 * (S : ℝ) ^ 2 := by exact_mod_cast hbig
  have hpos : 0 < -((k : ℝ) * S) := by nlinarith
  have hsq : Real.sqrt N < -((k : ℝ) * S) := by
    rw [Real.sqrt_lt' hpos]
    nlinarith
  have hrw : -(1 / (k : ℝ)) * Real.sqrt N = -(Real.sqrt N / k) := by ring
  rw [hrw, lt_neg, div_lt_iff₀ hkpos]
  linarith
