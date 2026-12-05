import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1

-- Credit: @LordMike
-- Port of reductions/ERH.extended_riemann_hypothesis.R2.H2.R1.H1.R1.lean by its author onto the identical hypothesis statement ERH.extended_riemann_hypothesis.R2.H3.R1.H2.R1.H1.

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# A one-sided prime-error estimate from a second scale

Regularity of the Laplace transforms gives a point in every sufficiently long window where
the weighted difference of the prime errors at levels `M` and `1` is small. Admissible
data fix a lift count and a ratio of place counts before that point is chosen. Evaluating
the covolume inequality there eliminates the error at the second scale.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter MeasureTheory
open scoped Classical

/-- The transform of the centered prime error at one level. Its exponential growth bound
controls the defining integral to the right of 2. Analyticity of the product with `s - 1`
on `Re s ≥ 1` gives a removable singularity at 1, since that product vanishes there. -/
def H1 : Prop :=
  ∀ (N d : ℕ) [NeZero N] [Fact d.Prime], d % 8 = 7 → N.Coprime d →
    let χK : DirichletCharacter ℤ d := quadraticChar (ZMod d)
    let twist (ξ : DirichletCharacter ℂ N) :=
      ξ.changeLevel (dvd_mul_right N d) *
        DirichletCharacter.changeLevel (dvd_mul_left d N) (χK.ringHomComp (Int.castRingHom ℂ))
    let L₀ {n : ℕ} [NeZero n] (ξ : DirichletCharacter ℂ n) :=
      if ξ = 1 then LFunctionTrivChar₁ n else ξ.LFunction
    let C := (((∑ ξ : DirichletCharacter ℂ N,
      (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χK n : ℝ))
    let S (r : ℕ) (x : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n / n * (n : ℝ) ^ r) / x ^ r
    let R (x : ℝ) := S 0 x - S 1 x - Real.log x / N.totient - C
    let E (v : ℝ) := R (Real.exp v)
    Measurable E ∧ ∃ (C₀ : ℝ) (Φ : ℂ → ℂ),
      (∀ v ≥ (0 : ℝ), |E v| ≤ C₀ * Real.exp v) ∧
      (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
      AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}

/-- A good second scale for two functions with regularized Laplace transforms. The threshold
for `t` works for every coefficient up to `exp t`. The point `u` may depend on the coefficient. -/
def H2 : Prop :=
  let regular (E : ℝ → ℝ) := Measurable E ∧ ∃ (C₀ : ℝ) (Φ : ℂ → ℂ),
    (∀ v ≥ (0 : ℝ), |E v| ≤ C₀ * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}
  ∀ E F : ℝ → ℝ, regular E → regular F → ∀ᶠ t : ℝ in atTop,
    ∀ c ∈ Set.Icc 0 (Real.exp t), ∃ u ∈ Set.Icc t (t ^ 2), E u - c * F u ≤ Real.exp (-t)

/-- The uniform two-scale inequality from admissible data. Here `m` counts the lifts,
`c = #tops / #thick` and `log b = x ^ ε`. Divide (⋆) by `a * #thick` and use
`f = φ(M) * #tops`. Replacing `log x₁` by any `u` in the window preserves the data bounds. -/
def H3 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    let χK : DirichletCharacter ℤ d := quadraticChar (ZMod d)
    let L₀ {n : ℕ} [NeZero n] (ξ : DirichletCharacter ℂ n) :=
      if ξ = 1 then LFunctionTrivChar₁ n else ξ.LFunction
    let C (N : ℕ) [NeZero N] :=
      let twist (ξ : DirichletCharacter ℂ N) :=
        ξ.changeLevel (dvd_mul_right N d) *
          DirichletCharacter.changeLevel (dvd_mul_left d N) (χK.ringHomComp (Int.castRingHom ℂ))
      (((∑ ξ : DirichletCharacter ℂ N,
        (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (N n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χK n : ℝ))
    let S (N r : ℕ) (x : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w N n / n * (n : ℝ) ^ r) / x ^ r
    let R (N : ℕ) [NeZero N] (x : ℝ) := S N 0 x - S N 1 x - Real.log x / N.totient - C N
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop,
      let t := 1e6 * Real.log x
      ∃ (m : ℕ) (c : ℝ), Real.sqrt x ≤ m ∧ c ∈ Set.Icc 0 (x ^ ε) ∧
        ∀ u ∈ Set.Icc t (t ^ 2),
          (m : ℝ) * (R M x - R M (Real.exp u) + c * R 1 (Real.exp u)) ≤
            (M.totient : ℝ) * c * (x ^ ε) ^ 5

/-- Subtracting the two partial sums gives the parent's triangular smoothing kernel. -/
theorem smoothing_identity (w : ℕ → ℝ) (x : ℝ) :
    let S (r : ℕ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n / n * (n : ℝ) ^ r) / x ^ r
    S 0 - S 1 = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * ((n : ℝ)⁻¹ - x⁻¹) := by
  dsimp only
  simp only [pow_zero, pow_one, mul_one, div_one, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [div_mul_cancel₀ _ hn0]
  ring

/-- The prime class gives exactly the divisibility conditions in the reference parameters. -/
theorem parameter_congruence {M d : ℕ} [NeZero M] (hM : 18480 ∣ M)
    (hc : d ≡ M / 2 - 1 [MOD M]) : M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1 := by
  have hpos := NeZero.pos M
  obtain ⟨q, rfl⟩ := hM
  have hadd : d + 1 ≡ 18480 * q / 2 [MOD 18480 * q] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 18480 * q / 2)] using hc.add_right 1
  have hdouble := hadd.mul_left 2
  rw [show 2 * (18480 * q / 2) = 18480 * q by omega] at hdouble
  refine ⟨Nat.modEq_zero_iff_dvd.mp (hdouble.trans Nat.modulus_modEq_zero), fun h ↦ ?_⟩
  have hsmall := Nat.modEq_zero_iff_dvd.mp (hadd.symm.trans h.modEq_zero_nat)
  have := Nat.le_of_dvd (by omega : 0 < 18480 * q / 2) hsmall
  omega

/-- Combine the two-scale inequality with the good window at `t = 10^6 log x`.
The ratio costs at most one power of `x^ε` and the lift count saves a square root. -/
theorem eventually_le_of_window {R E F : ℝ → ℝ} {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hsmall : ε < 1 / 100)
    (window : ∀ᶠ t : ℝ in atTop, ∀ c ∈ Set.Icc 0 (Real.exp t),
      ∃ u ∈ Set.Icc t (t ^ 2), E u - c * F u ≤ Real.exp (-t))
    (star : ∀ᶠ x : ℝ in atTop, let t := 1e6 * Real.log x
      ∃ (m : ℕ) (c : ℝ), Real.sqrt x ≤ m ∧ c ∈ Set.Icc 0 (x ^ ε) ∧
        ∀ u ∈ Set.Icc t (t ^ 2), (m : ℝ) * (R x - E u + c * F u) ≤ A * c * (x ^ ε) ^ 5) :
    ∀ᶠ x : ℝ in atTop, R x ≤ x ^ (8 * ε - 1 / 2) := by
  have ht : Tendsto (fun x : ℝ ↦ 1e6 * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hlarge := (tendsto_rpow_atTop (by linarith : 0 < 2 * ε)).eventually_ge_atTop (A + 1)
  filter_upwards [star, ht.eventually window, eventually_ge_atTop (1 : ℝ), hlarge]
    with x ⟨m, c, hm, hc, hstar⟩ hw hx hAε
  have hx0 := zero_lt_one.trans_le hx
  have hm0 := (Real.sqrt_pos.2 hx0).trans_le hm
  have hcoeff : x ^ ε ≤ Real.exp (1e6 * Real.log x) := calc
    x ^ ε ≤ x ^ (1e6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  obtain ⟨u, hu, hwin⟩ := hw c ⟨hc.1, hc.2.trans hcoeff⟩
  have hcost : R x - E u + c * F u ≤ A * x ^ (6 * ε - 1 / 2) := calc
    _ ≤ A * c * (x ^ ε) ^ 5 / m := (le_div_iff₀ hm0).2 (by rw [mul_comm]; exact hstar u hu)
    _ ≤ A * (x ^ ε) * (x ^ ε) ^ 5 / Real.sqrt x := by
      apply div_le_div₀ (by positivity) _ (Real.sqrt_pos.2 hx0) hm
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hA) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hx0, Real.sqrt_eq_rpow, show 6 * ε = ε * (6 : ℝ) by ring,
        Real.rpow_mul hx0.le, Real.rpow_ofNat]
      ring
  have htail : Real.exp (-(1e6 * Real.log x)) ≤ x ^ (6 * ε - 1 / 2) := calc
    _ = x ^ (-1e6 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc R x = (R x - E u + c * F u) + (E u - c * F u) := by ring
    _ ≤ A * x ^ (6 * ε - 1 / 2) + x ^ (6 * ε - 1 / 2) := add_le_add hcost (hwin.trans htail)
    _ = (A + 1) * x ^ (6 * ε - 1 / 2) := by ring
    _ ≤ x ^ (2 * ε) * x ^ (6 * ε - 1 / 2) :=
      mul_le_mul_of_nonneg_right hAε (Real.rpow_nonneg hx0.le _)
    _ = x ^ (8 * ε - 1 / 2) := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1.H1 := by
  intro hpolar hwindow hstar M d _ _ hM hc
  have ⟨hd8, hcop⟩ := OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1.prime_class_conditions hM hc
  have hw := hwindow _ _ (hpolar M d hd8 hcop) (hpolar 1 d hd8 (Nat.coprime_one_left d))
  dsimp only
  intro β hhalf hone
  let ε := (β - 1 / 2) / 64
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : ε < 1 / 100 := by dsimp [ε]; linarith
  have hexp : 8 * ε - 1 / 2 ≤ β - 1 := by dsimp [ε]; linarith
  have hs := hstar M d hM (parameter_congruence hM hc) ε (by linarith) he'
  have hbound := eventually_le_of_window (A := (M.totient : ℝ)) (by positivity) he he' hw hs
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x h hx
  have hχ (n : ℕ) : quadraticChar (ZMod d) (n : ZMod d) = legendreSym d n := by
    simp [legendreSym]
  simp only [smoothing_identity, hχ] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hx hexp)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1
