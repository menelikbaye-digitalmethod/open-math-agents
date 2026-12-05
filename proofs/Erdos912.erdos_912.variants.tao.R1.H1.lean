import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1

namespace A7E912

open Filter Topology

lemma h_eq (n : ℕ) : Erdos912.h n = (((Finset.Icc 1 n).filter Nat.Prime).image
    (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card := by
  unfold Erdos912.h Finsupp.frange
  rw [Nat.support_factorization]
  have hS : (Nat.factorial n).primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨hp.one_lt.le, (hp.dvd_factorial).mp hd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hpn, Nat.factorial_ne_zero n⟩
  rw [hS]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    rw [← hpx, Nat.factorization_factorial hp.2 (by omega : Nat.log p n < Nat.log p n + 1),
      Finset.Ico_add_one_right_eq_Icc]
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    rw [← hpx, Nat.factorization_factorial hp.2 (by omega : Nat.log p n < Nat.log p n + 1),
      Finset.Ico_add_one_right_eq_Icc]

end A7E912

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1.H1 := by
  intro hyp
  set a : ℕ → ℝ := fun n => ((((Finset.Icc 1 n).filter Nat.Prime).image
    (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card : ℕ) with ha
  have hh : ∀ n, (Erdos912.h n : ℝ) = a n := fun n => by
    rw [A7E912.h_eq]
  have hr : Tendsto (fun n : ℕ => a n ^ 2 * Real.log n / (2 * Real.pi * n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
    have hM1 : 1 ≤ M := by
      have : 0 < M := by exact_mod_cast hMpos
      omega
    have hεM : 1 < ε * M := by
      rw [div_lt_iff₀ hε] at hM
      linarith
    obtain ⟨N₀, hN₀⟩ := hyp M hM1
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hb := hN₀ n (le_of_max_le_left hn)
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hD : 0 < 2 * Real.pi * n := by positivity
    rw [Real.dist_eq]
    have hx : a n ^ 2 * Real.log n / (2 * Real.pi * n) - 1 =
        (a n ^ 2 * Real.log n - 2 * Real.pi * n) / (2 * Real.pi * n) := by
      field_simp
    rw [hx, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
    set X := |a n ^ 2 * Real.log n - 2 * Real.pi * n| with hX
    have hb' : X * M ≤ 2 * Real.pi * n := hb
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon hMpos.le, mul_lt_mul_of_pos_right hεM hD]
  have hratio : Tendsto (fun n : ℕ => (Erdos912.h n : ℝ) /
      (Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ))) atTop (𝓝 1) := by
    have hs := (Real.continuous_sqrt.tendsto 1).comp hr
    rw [Real.sqrt_one] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hL : 0 < Real.log n := Real.log_pos hn1
    have han : 0 ≤ a n := by positivity
    simp only [Function.comp_apply]
    rw [hh, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have he : a n ^ 2 * Real.log n / (2 * Real.pi * n) = a n ^ 2 / (2 * Real.pi * (n / Real.log n)) := by
      field_simp
    rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq han]
  exact Asymptotics.isEquivalent_of_tendsto_one hratio
