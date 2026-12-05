import OMAStatements.S_oeis_a377401
import Mathlib

/-!
OEIS A377401. Analysis: by induction on `n`, `Γ(s - n) - (-1)^n/(n! s) → (-1)^n/n! (H_n - γ)` as
`s → 0`, `s ≠ 0`. The base case is the derivative `Γ'(1) = -γ` (Mathlib's
`Real.hasDerivAt_Gamma_one`) with `Γ(1 + t) = t Γ(t)`; the step uses
`Γ(s - n) = (s - n - 1) Γ(s - n - 1)`, which gives
`F_{n+1}(s) = F_n(s)/(s - n - 1) + c_n/((s - n - 1)(n + 1))`, `c_n = (-1)^n/n!`. So the non-Euler
term is `r = (-1)^n H_n/n!`, unique by uniqueness of limits.
Arithmetic: `frac n = y/2` with `y = H_n/n!`. For `n ≥ 1` the 2-adic valuation of `y` is
`-log_2 n - v_2(n!) ≤ 0` (Mathlib's `padicValRat_two_harmonic`), so the reduced numerator of `y` is
odd, hence coprime to `2 * den y`, and `num (y/2) = num y = |num r|`.
-/

namespace OMA.A377401

open OMA.S_oeis_a377401 Filter Topology

lemma lim (n : ℕ) :
    Tendsto (fun s : ℝ => Real.Gamma (s - n) - (-1 : ℝ) ^ n / ((n.factorial : ℝ) * s))
      (𝓝[≠] 0)
      (𝓝 ((-1 : ℝ) ^ n / n.factorial * ((harmonic n : ℝ) - Real.eulerMascheroniConstant))) := by
  induction n with
  | zero =>
    have h := Real.hasDerivAt_Gamma_one.tendsto_slope_zero
    have e : ((-1 : ℝ) ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) *
        ((harmonic 0 : ℝ) - Real.eulerMascheroniConstant)) = -Real.eulerMascheroniConstant := by
      simp
    rw [e]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [add_comm, Real.Gamma_add_one ht', Real.Gamma_one, smul_eq_mul]
    simp only [Nat.cast_zero, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht', one_mul, mul_one, one_div]
  | succ n ih =>
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1 : Tendsto (fun s : ℝ => s - ((n : ℝ) + 1)) (𝓝[≠] 0) (𝓝 (0 - ((n : ℝ) + 1))) :=
      ((continuous_id.sub continuous_const).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hne : (0 : ℝ) - ((n : ℝ) + 1) ≠ 0 := by linarith
    have hlim := (ih.div h1 hne).add
      ((tendsto_const_nhds (x := (-1 : ℝ) ^ n / n.factorial)).div
        (h1.mul (tendsto_const_nhds (x := (n : ℝ) + 1))) (mul_ne_zero hne hN.ne'))
    have e : (-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℕ) *
        ((harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant) =
        (-1 : ℝ) ^ n / n.factorial * ((harmonic n : ℝ) - Real.eulerMascheroniConstant) /
            (0 - ((n : ℝ) + 1)) +
          (-1 : ℝ) ^ n / n.factorial / ((0 - ((n : ℝ) + 1)) * ((n : ℝ) + 1)) := by
      rw [harmonic_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [e]
    refine hlim.congr' ?_
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ s ≠ (n : ℝ) + 1 := by
      have h0 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 := self_mem_nhdsWithin
      have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ (n : ℝ) + 1 :=
        (eventually_ne_nhds (by linarith : (0 : ℝ) ≠ (n : ℝ) + 1)).filter_mono nhdsWithin_le_nhds
      exact h0.and h2
    filter_upwards [hev] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hsub : s - ((n : ℝ) + 1) ≠ 0 := sub_ne_zero.mpr hs1
    have hG : Real.Gamma (s - (n : ℝ)) = (s - ((n : ℝ) + 1)) * Real.Gamma (s - ((n : ℝ) + 1)) := by
      rw [← Real.Gamma_add_one hsub]
      congr 1
      ring
    simp only [Pi.div_apply]
    push_cast
    rw [hG, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma frac_eq (n : ℕ) : frac n = harmonic n / (n.factorial : ℚ) / 2 := by
  simp only [frac, harmonic_eq_sum_Icc, one_div, mul_inv_rev, ← Finset.sum_mul]
  ring

lemma num_odd (n : ℕ) (hn : n ≠ 0) :
    Odd (harmonic n / (n.factorial : ℚ)).num.natAbs := by
  set y : ℚ := harmonic n / (n.factorial : ℚ) with hy
  have hH : harmonic n ≠ 0 := (harmonic_pos hn).ne'
  have hF : (n.factorial : ℚ) ≠ 0 := by positivity
  have hy0 : y ≠ 0 := div_ne_zero hH hF
  have hv : padicValRat 2 y ≤ 0 := by
    rw [hy, padicValRat.div hH hF, padicValRat_two_harmonic, padicValRat.of_nat]
    omega
  by_contra hodd
  have h2 : 2 ∣ y.num.natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
  have hden : ¬ 2 ∣ y.den := by
    intro hd
    have := Nat.dvd_gcd h2 hd
    rw [y.reduced] at this
    omega
  have h1 := one_le_padicValNat_of_dvd
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy0)) h2
  change (padicValNat 2 y.num.natAbs : ℤ) - padicValNat 2 y.den ≤ 0 at hv
  rw [padicValNat.eq_zero_of_not_dvd hden] at hv
  omega

lemma num_half (y : ℚ) (hodd : Odd y.num.natAbs) : (y / 2).num = y.num := by
  have e : y / 2 = (y.num : ℚ) / (((2 * y.den : ℕ) : ℤ) : ℚ) := by
    have := Rat.num_div_den y
    calc y / 2 = (y.num / y.den) / 2 := by rw [this]
      _ = _ := by push_cast; ring
  rw [e, Rat.num_div_eq_of_coprime (by positivity)]
  rw [Int.natAbs_natCast]
  exact Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hodd) y.reduced

end OMA.A377401

open OMA.S_oeis_a377401 OMA.A377401 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377401.main := by
  intro n
  have hnet : IsNonEulerTerm n ((-1) ^ n * harmonic n / (n.factorial : ℚ)) := by
    unfold IsNonEulerTerm
    convert lim n using 2
    push_cast
    ring
  refine ⟨⟨_, hnet⟩, fun r hr => ?_⟩
  have hrx : r = (-1) ^ n * harmonic n / (n.factorial : ℚ) := by
    have := tendsto_nhds_unique hr hnet
    have h2 : (r : ℝ) = (((-1) ^ n * harmonic n / (n.factorial : ℚ) : ℚ) : ℝ) := by linarith
    exact_mod_cast h2
  rw [hrx]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [frac]
  · rw [frac_eq, num_half _ (num_odd n hn.ne')]
    have hy : 0 ≤ (harmonic n / (n.factorial : ℚ)).num :=
      Rat.num_nonneg.mpr (div_nonneg (harmonic_pos hn.ne').le (by positivity))
    have hxy : (-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) =
        (-1) ^ n * (harmonic n / (n.factorial : ℚ)) := by ring
    rw [hxy]
    rcases neg_one_pow_eq_or ℚ n with h | h
    · rw [h, one_mul, abs_of_nonneg hy]
    · rw [h, neg_one_mul, Rat.num_neg_eq_neg_num, abs_neg, abs_of_nonneg hy]
