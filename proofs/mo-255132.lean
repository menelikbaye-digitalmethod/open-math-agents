import OMAStatements.S_mo_255132
import Mathlib

-- Problem: On Fourier coefficients of nonnegative function
-- Upstream: formal-conjectures statements/mo-255132.lean:0 (declaration OMA.S_mo_255132.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux255132

open MeasureTheory

theorem trig {ι : Type} (s : Finset ι) (u : ι → ℝ) (φ : ℝ) :
    ∑ k ∈ s, ∑ j ∈ s, Real.cos (u j - u k + φ) =
      Real.cos φ * ((∑ j ∈ s, Real.cos (u j)) ^ 2 + (∑ j ∈ s, Real.sin (u j)) ^ 2) := by
  have h : ∀ j k, Real.cos (u j - u k + φ) =
      Real.cos φ * (Real.cos (u j) * Real.cos (u k)) + Real.cos φ * (Real.sin (u j) * Real.sin (u k))
        - Real.sin φ * (Real.sin (u j) * Real.cos (u k)) + Real.sin φ * (Real.cos (u j) * Real.sin (u k)) := by
    intro j k
    rw [Real.cos_add, Real.cos_sub, Real.sin_sub]; ring
  have inner : ∀ k, ∑ j ∈ s, Real.cos (u j - u k + φ) =
      Real.cos φ * ((∑ j ∈ s, Real.cos (u j)) * Real.cos (u k))
        + Real.cos φ * ((∑ j ∈ s, Real.sin (u j)) * Real.sin (u k))
        - Real.sin φ * ((∑ j ∈ s, Real.sin (u j)) * Real.cos (u k))
        + Real.sin φ * ((∑ j ∈ s, Real.cos (u j)) * Real.sin (u k)) := by
    intro k
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  simp only [inner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem trig_le {ι : Type} (s : Finset ι) (u : ι → ℝ) (φ : ℝ) :
    ∑ k ∈ s, ∑ j ∈ s, Real.cos (u j - u k + φ) ≤ ∑ k ∈ s, ∑ j ∈ s, Real.cos (u j - u k + 0) := by
  rw [trig, trig, Real.cos_zero, one_mul]
  have hP : 0 ≤ (∑ j ∈ s, Real.cos (u j)) ^ 2 + (∑ j ∈ s, Real.sin (u j)) ^ 2 := by positivity
  nlinarith [Real.cos_le_one φ]

theorem range_shift (f : ℤ → ℝ) (M : ℕ) (b : ℤ) :
    ∑ j ∈ Finset.range M, f ((j : ℤ) + b) = ∑ x ∈ Finset.Ico b (b + M), f x := by
  refine Finset.sum_nbij' (fun j => (j : ℤ) + b) (fun x => (x - b).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
  · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
  · intro j hj; simp
  · intro x hx; simp only [Finset.mem_Ico] at hx; show ((x - b).toNat : ℤ) + b = x; omega
  · intro j hj; rfl

theorem key (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1) (hpos : ∀ x, 0 ≤ F x)
    (g : ℤ → ℝ) (hg : ∀ m : ℤ, g m = ∫ x in (0:ℝ)..1, F x * Real.cos (2 * Real.pi * m * x))
    (hg0 : ∀ m, 0 ≤ g m) (N : ℕ) (μ : ℤ) :
    ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤ 3 * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l := by
  set M : ℕ := N + 1 with hM
  have hint : ∀ m : ℤ, IntervalIntegrable (fun x => F x * Real.cos (2 * Real.pi * m * x)) volume 0 1 := by
    intro m
    exact hF.mul_continuousOn (by fun_prop)
  -- analytic inequality
  have hint2 : ∀ (a : ℤ) (k : ℕ), IntervalIntegrable (fun x => ∑ j ∈ Finset.range M,
      F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) volume 0 1 := by
    intro a k
    have h2 : (fun x => ∑ j ∈ Finset.range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) =
        ∑ j ∈ Finset.range M, (fun x => F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) := by
      ext x; rw [Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum _ (fun j _ => hint _)
  have hint3 : ∀ (a : ℤ), IntervalIntegrable (fun x => ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
      F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) volume 0 1 := by
    intro a
    have h2 : (fun x => ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) =
        ∑ k ∈ Finset.range M, (fun x => ∑ j ∈ Finset.range M,
          F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) := by
      ext x; rw [Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum _ (fun k _ => hint2 a k)
  have hU : ∀ a : ℤ, ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, g ((j:ℤ) - k + a) =
      ∫ x in (0:ℝ)..1, ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x) := by
    intro a
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint2 a k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint _)]
    exact Finset.sum_congr rfl (fun j _ => hg _)
  have hA : ∀ a : ℤ, ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, g ((j:ℤ) - k + a) ≤
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, g ((j:ℤ) - k + 0) := by
    intro a
    rw [hU, hU]
    refine intervalIntegral.integral_mono_on zero_le_one (hint3 a) (hint3 0) (fun x _ => ?_)
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hpos x)
    have t := trig_le (Finset.range M) (fun j : ℕ => 2 * Real.pi * (j:ℝ) * x) (2 * Real.pi * (a:ℝ) * x)
    have e1 : ∀ (k j : ℕ) (b : ℤ), Real.cos (2 * Real.pi * (((j:ℤ) - k + b : ℤ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (j:ℝ) * x - 2 * Real.pi * (k:ℝ) * x + 2 * Real.pi * (b:ℝ) * x) := by
      intro k j b; congr 1; push_cast; ring
    simp only [e1, Int.cast_zero, mul_zero, zero_mul]
    exact t
  have hsh : ∀ (k : ℕ) (a : ℤ), ∑ j ∈ Finset.range M, g ((j:ℤ) - k + a) =
      ∑ x ∈ Finset.Ico (a - k) (a - k + M), g x := by
    intro k a
    rw [← range_shift]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1; ring
  have hS : ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) = ∑ x ∈ Finset.Icc (μ - N) (μ + N), g x := by
    refine Finset.sum_nbij' (fun l => l + μ) (fun x => x - μ) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
    · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
    · intro l hl; simp
    · intro l hl; simp
    · intro l hl; rfl
  have hB : ∀ k ∈ Finset.range M, ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤
      ∑ j ∈ Finset.range M, g ((j:ℤ) - k + (μ - N)) + ∑ j ∈ Finset.range M, g ((j:ℤ) - k + (μ - N + M))
        + ∑ j ∈ Finset.range M, g ((j:ℤ) - k + (μ - N + 2 * M)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [hS, hsh, hsh, hsh, ← Finset.sum_union, ← Finset.sum_union]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hx ⊢
        omega
      · exact fun _ _ _ => hg0 _
    · refine Finset.disjoint_left.mpr ?_
      intro x
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    · refine Finset.disjoint_left.mpr ?_
      intro x
      simp only [Finset.mem_Ico]
      omega
  have hC : ∀ k ∈ Finset.range M, ∑ j ∈ Finset.range M, g ((j:ℤ) - k + 0) ≤
      ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l := by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [hsh]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
      omega
    · exact fun _ _ _ => hg0 _
  have h1 := Finset.sum_le_sum hB
  have h2 := Finset.sum_le_sum hC
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  simp only [Finset.sum_add_distrib] at h1
  have a1 := hA (μ - N)
  have a2 := hA (μ - N + M)
  have a3 := hA (μ - N + 2 * M)
  have hMpos : (0:ℝ) < (M:ℝ) := by rw [hM]; positivity
  have h3 : (M:ℝ) * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤
      (M:ℝ) * (3 * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l) := by linarith
  exact le_of_mul_le_mul_left h3 hMpos

end OMA.Aux255132

theorem OMA.solution : type_of% @OMA.S_mo_255132.main := by
  refine ⟨3, by norm_num, ?_⟩
  intro N μ F hF hpos hc
  have hF' : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hF
  have hre : ∀ m : ℤ, (OMA.S_mo_255132.c F m).re
      = ∫ x in (0:ℝ)..1, F x * Real.cos (2 * Real.pi * m * x) := by
    intro m
    unfold OMA.S_mo_255132.c
    have hi : IntervalIntegrable (fun x : ℝ => (F x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))) MeasureTheory.volume 0 1 := by
      exact IntervalIntegrable.mul_continuousOn (f := fun x : ℝ => (F x : ℂ)) ⟨hF'.1.ofReal, hF'.2.ofReal⟩ (by fun_prop)
    have := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    congr 1
    funext x
    rw [Complex.re_ofReal_mul, Complex.exp_re]
    simp
  exact OMA.Aux255132.key F hF' hpos (fun l => (OMA.S_mo_255132.c F l).re) hre (fun m => (hc m).2) N μ
