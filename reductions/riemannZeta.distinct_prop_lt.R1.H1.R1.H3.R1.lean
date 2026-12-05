import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Reduction of the prime-side Frobenius energy bound (`R1.H1.R1.H3`)

We split `riemannZeta.distinct_prop_lt.R1.H1.R1.H3` into the three canonical pillars of
Anthropic's `zeta23` Theorem D architecture:

1. `H1`: Weil explicit formula identity (`G_Z = G_P`) equating the global nontrivial-zero
   Gram matrix for the Montgomery–Taylor window `φ_D` to the prime-side integral matrix
   against the density `ν_X = μ + Π_X + P_X`.
2. `H2`: Off-window tail Frobenius bound (`‖A_Z - G_Z‖_F² ≤ ε * N(T, 2T)`) bounding the
   truncation from all nontrivial zeros to `(T, 2T]` unconditionally for `l ∈ (0, 1)`.
3. `H3`: Prime-side Montgomery–Vaughan Frobenius energy bound
   (`‖G_P‖_F² ≤ (c*(l)⁻¹ + ε) * N(T, 2T)`).

The reduction proves inline the `l → 1⁻` convergence `c*(l)⁻¹ → montgomeryTaylorConst⁻¹`
and the Frobenius perturbation inequality.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1

open ZetaZeros Filter Classical MeasureTheory
open scoped BigOperators Topology

/-- Weil explicit formula equating the global zero-side Gram matrix for `φ_D` to the
prime-side integral matrix against `ν_X = μ + Π_X + P_X`. -/
def H1 : Prop :=
  ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let m := analyticOrderNatAt riemannZeta
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    let X := Real.exp L
    let ν := fun τ : ℝ =>
      (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log Real.pi / (2 * Real.pi) +
      (1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) +
        (1 / Real.pi) * (((X : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * τ) - 1) / ((1 / 2 : ℂ) + Complex.I * τ)).re) -
      (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n)
    ∀ j k : Fin d,
      (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, (m z.1 : ℂ) * u z.1 j * u z.1 k).re =
        ∫ τ : ℝ, (u (1 / 2 + Complex.I * τ) j).re * (u (1 / 2 + Complex.I * τ) k).re * ν τ

/-- Off-window tail Frobenius energy bound between the dyadic zero-side matrix `A_Z` on
`(T, 2T]` and the global zero-side matrix `G_Z`. -/
def H2 : Prop :=
  ∀ ε > 0, ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
    let m := analyticOrderNatAt riemannZeta
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    ∑ j : Fin d, ∑ k : Fin d,
      ((∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re -
        (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, (m z.1 : ℂ) * u z.1 j * u z.1 k).re) ^ 2 ≤
      ε * N riemannZeta T (2 * T)

/-- Prime-side Montgomery–Vaughan Frobenius energy bound for the concrete Montgomery–Taylor
window `φ_D` at fixed `l ∈ (0, 1)`. -/
def H3 : Prop :=
  ∀ ε > 0, ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    let X := Real.exp L
    let ν := fun τ : ℝ =>
      (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log Real.pi / (2 * Real.pi) +
      (1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) +
        (1 / Real.pi) * (((X : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * τ) - 1) / ((1 / 2 : ℂ) + Complex.I * τ)).re) -
      (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n)
    ∑ j : Fin d, ∑ k : Fin d,
      (∫ τ : ℝ, (u (1 / 2 + Complex.I * τ) j).re * (u (1 / 2 + Complex.I * τ) k).re * ν τ) ^ 2 ≤
      ((Real.cos (l / Real.sqrt 2) + (l / Real.sqrt 2) * Real.sin (l / Real.sqrt 2)) /
        (Real.sqrt 2 * Real.sin (l / Real.sqrt 2)) + ε) * N riemannZeta T (2 * T)

lemma cStarInv_at_one :
    (Real.cos (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * Real.sin (1 / Real.sqrt 2)) /
      (Real.sqrt 2 * Real.sin (1 / Real.sqrt 2)) = montgomeryTaylorConst⁻¹ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 1 / Real.sqrt 2 < Real.pi / 2 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2).mpr h1
    linarith [Real.pi_gt_three]
  have hcos : Real.cos (1 / Real.sqrt 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos one_pos hs2], hlt⟩).ne'
  have hsin : Real.sin (1 / Real.sqrt 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos one_pos hs2) (by linarith [Real.pi_pos])).ne'
  unfold montgomeryTaylorConst
  rw [inv_div, Real.tan_eq_sin_div_cos]
  field_simp

lemma cStarInv_continuousAt_one :
    ContinuousAt (fun l : ℝ =>
      (Real.cos (l / Real.sqrt 2) + (l / Real.sqrt 2) * Real.sin (l / Real.sqrt 2)) /
        (Real.sqrt 2 * Real.sin (l / Real.sqrt 2))) 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 1 / Real.sqrt 2 < Real.pi / 2 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2).mpr h1
    linarith [Real.pi_gt_three]
  have hsin : Real.sin (1 / Real.sqrt 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos one_pos hs2) (by linarith [Real.pi_pos])).ne'
  have hdiv : Continuous (fun l : ℝ => l / Real.sqrt 2) := continuous_id.div_const _
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero hs2.ne' hsin)
  · exact ((Real.continuous_cos.comp hdiv).add (hdiv.mul (Real.continuous_sin.comp hdiv))).continuousAt
  · exact (continuous_const.mul (Real.continuous_sin.comp hdiv)).continuousAt

lemma sq_add_le_weighted {a b δ : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  have hident : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
    field_simp
    ring
  linarith

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1.H3 := by
  intro hEF hTail hPrime
  dsimp only [OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1.H3]
  intro ε hε
  have hMpos : 0 < montgomeryTaylorConst⁻¹ + ε := by
    have hle : (0 : ℝ) ≤ montgomeryTaylorConst⁻¹ := by
      rw [← cStarInv_at_one]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hlt : 1 / Real.sqrt 2 < Real.pi / 2 := by
        have h1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith [(div_lt_one hs2).mpr h1, Real.pi_gt_three]
      have hcos : 0 < Real.cos (1 / Real.sqrt 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos one_pos hs2], hlt⟩
      have hsin : 0 < Real.sin (1 / Real.sqrt 2) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos one_pos hs2) (by linarith [Real.pi_pos])
      positivity
    linarith
  have hcont := Metric.continuousAt_iff.mp cStarInv_continuousAt_one (ε / 4) (by linarith)
  obtain ⟨η, hη_pos, hη⟩ := hcont
  let l0 : ℝ := max (1 / 2) (1 - η / 2)
  have hl0_pos : 0 < l0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hl0_lt : l0 < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨l0, hl0_pos, hl0_lt, fun l hl0 hl1 => ?_⟩
  have hl_Ioo : l ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl0_pos.trans hl0, hl1⟩
  have hcl : (Real.cos (l / Real.sqrt 2) + (l / Real.sqrt 2) * Real.sin (l / Real.sqrt 2)) /
      (Real.sqrt 2 * Real.sin (l / Real.sqrt 2)) ≤ montgomeryTaylorConst⁻¹ + ε / 4 := by
    have hdist : dist l 1 < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      have h1 : 1 - η / 2 ≤ l0 := le_max_right _ _
      linarith
    have hclose := hη hdist
    rw [cStarInv_at_one, Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  let δ : ℝ := ε / (4 * (montgomeryTaylorConst⁻¹ + ε))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let ε2 : ℝ := ε / (4 * (1 + δ⁻¹))
  have hε2_pos : 0 < ε2 := div_pos hε (by positivity)
  filter_upwards [hEF l hl_Ioo, hTail ε2 hε2_pos l hl_Ioo, hPrime (ε / 4) (by linarith) l hl_Ioo]
    with T hEFT hTailT hPrimeT
  intro Z hZ
  have hTailT' := hTailT Z hZ
  dsimp only at hEFT hTailT' hPrimeT ⊢
  let m := analyticOrderNatAt riemannZeta
  let L := l * Real.log (T / (2 * Real.pi))
  let d := ⌊L * T / (2 * Real.pi)⌋₊
  let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
    Real.smoothTransition (L / 2 - |t|)
  let u := fun (z : ℂ) (k : Fin d) =>
    (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * (t : ℂ))) /
      (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
  let A : Fin d → Fin d → ℝ := fun j k => (∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re
  let G : Fin d → Fin d → ℝ := fun j k =>
    (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, (m z.1 : ℂ) * u z.1 j * u z.1 k).re
  have hStep : ∑ j : Fin d, ∑ k : Fin d, (A j k) ^ 2 ≤
      (1 + δ) * (∑ j : Fin d, ∑ k : Fin d, (G j k) ^ 2) +
      (1 + δ⁻¹) * (∑ j : Fin d, ∑ k : Fin d, (A j k - G j k) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := sq_add_le_weighted (a := G j k) (b := A j k - G j k) hδ_pos
    simpa [add_sub_cancel] using h
  have hG_le : ∑ j : Fin d, ∑ k : Fin d, (G j k) ^ 2 ≤
      (montgomeryTaylorConst⁻¹ + ε / 2) * (N riemannZeta T (2 * T) : ℝ) := by
    have hEq : ∑ j : Fin d, ∑ k : Fin d, (G j k) ^ 2 =
        ∑ j : Fin d, ∑ k : Fin d,
          (∫ τ : ℝ, (u (1 / 2 + Complex.I * τ) j).re * (u (1 / 2 + Complex.I * τ) k).re *
            ((1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log Real.pi / (2 * Real.pi) +
              (1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) +
                (1 / Real.pi) * (((Real.exp L : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * τ) - 1) /
                  ((1 / 2 : ℂ) + Complex.I * τ)).re) -
              (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊,
                ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n))) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· ^ 2) (hEFT j k)
    rw [hEq]
    refine hPrimeT.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hN0 : (0 : ℝ) ≤ (N riemannZeta T (2 * T) : ℝ) := Nat.cast_nonneg _
  have h1 : (1 + δ) * (∑ j : Fin d, ∑ k : Fin d, (G j k) ^ 2) ≤
      (1 + δ) * ((montgomeryTaylorConst⁻¹ + ε / 2) * (N riemannZeta T (2 * T) : ℝ)) :=
    mul_le_mul_of_nonneg_left hG_le (by linarith)
  have h2 : (1 + δ⁻¹) * (∑ j : Fin d, ∑ k : Fin d, (A j k - G j k) ^ 2) ≤
      (1 + δ⁻¹) * (ε2 * (N riemannZeta T (2 * T) : ℝ)) :=
    mul_le_mul_of_nonneg_left hTailT' (by positivity)
  have hδ_mul : δ * (montgomeryTaylorConst⁻¹ + ε / 2) ≤ ε / 4 := by
    have hlt : montgomeryTaylorConst⁻¹ + ε / 2 ≤ montgomeryTaylorConst⁻¹ + ε := by linarith
    have hmul : δ * (montgomeryTaylorConst⁻¹ + ε / 2) ≤ δ * (montgomeryTaylorConst⁻¹ + ε) :=
      mul_le_mul_of_nonneg_left hlt hδ_pos.le
    have heq : δ * (montgomeryTaylorConst⁻¹ + ε) = ε / 4 := by
      dsimp [δ]
      field_simp [hMpos.ne']
    linarith
  have hε2_mul : (1 + δ⁻¹) * ε2 = ε / 4 := by
    dsimp [ε2]
    have hpos : (0 : ℝ) < 1 + δ⁻¹ := by positivity
    field_simp [hpos.ne']
  calc ∑ j : Fin d, ∑ k : Fin d, (A j k) ^ 2
      ≤ (1 + δ) * (∑ j : Fin d, ∑ k : Fin d, (G j k) ^ 2) +
        (1 + δ⁻¹) * (∑ j : Fin d, ∑ k : Fin d, (A j k - G j k) ^ 2) := hStep
    _ ≤ (1 + δ) * ((montgomeryTaylorConst⁻¹ + ε / 2) * (N riemannZeta T (2 * T) : ℝ)) +
        (1 + δ⁻¹) * (ε2 * (N riemannZeta T (2 * T) : ℝ)) := add_le_add h1 h2
    _ = ((montgomeryTaylorConst⁻¹ + ε / 2) + δ * (montgomeryTaylorConst⁻¹ + ε / 2) +
          (1 + δ⁻¹) * ε2) * (N riemannZeta T (2 * T) : ℝ) := by ring
    _ ≤ (montgomeryTaylorConst⁻¹ + ε) * (N riemannZeta T (2 * T) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hN0
        linarith

end OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1
