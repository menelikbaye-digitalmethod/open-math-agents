import OMAStatements.S_mo_312770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312770.main := by
  intro s hs
  have hs0 : 0 < s.re := by linarith
  have hgeom : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun i : ℕ => (1 : ℂ) * ((Real.exp (-((i : ℝ) + 1) * t) : ℝ) : ℂ))
      ((1 / (Real.exp t - 1) : ℝ) : ℂ) := by
    intro t ht
    simp only [one_mul]
    rw [Complex.hasSum_ofReal]
    have ht' : (0 : ℝ) < t := ht
    have h1 : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (Real.exp (-t))
    have hf : (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) =
        fun i : ℕ => Real.exp (-t) * Real.exp (-t) ^ i := by
      funext i
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have he : Real.exp t - 1 ≠ 0 := by
      have : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht'
      linarith
    have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hv : 1 / (Real.exp t - 1) = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
      rw [Real.exp_neg, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hpos, one_div]
    rw [hf, hv]
    exact hg
  have hsum : Summable fun i : ℕ => ‖(1 : ℂ)‖ / ((i : ℝ) + 1) ^ s.re := by
    simp only [norm_one]
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hm := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ)) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) (s := s)
    (fun i => Or.inr (by positivity)) hs0 hgeom hsum
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hm2 : mellin (fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta s := by
    rw [← hm.tsum_eq, hz, ← tsum_mul_left]
    congr 1; ext i
    push_cast
    ring
  have hint : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) / ((Real.exp t - 1 : ℝ) : ℂ)) =
      mellin (fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) s := by
    rw [mellin]
    congr 1; ext t
    rw [smul_eq_mul]
    push_cast
    ring
  rw [hint, hm2, ← mul_assoc, one_div_mul_cancel (Complex.Gamma_ne_zero_of_re_pos hs0), one_mul]

