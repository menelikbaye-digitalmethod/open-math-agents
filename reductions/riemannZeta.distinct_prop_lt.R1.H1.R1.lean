import OMAReductions.R_riemannZeta_distinct_prop_lt_R1
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Reduction of the Montgomery–Taylor dyadic energy budget with three-point pinching

We split `riemannZeta.distinct_prop_lt.R1.H1` into three self-contained components
following the architecture of Anthropic's `zeta23` (Theorem D) and D'Souza's `ZetaS`
stability rank-trace pinching:

1. `H1`: Pure finite-dimensional linear algebra — stability rank-trace inequality with
   convex `Ψ`-pinching on disjoint 3×3 principal blocks of `Vᵀ V`.
2. `H2`: Zero-side Montgomery–Taylor Gram frame & off-grid defect — constructing the
   grid matrices `V` (simple critical-line zeros) and `Q` (multiple on-line and off-line
   pairs) for the concrete smoothed cosine window `φ_D`, matching the total zero-side
   matrix, the clipped diagonal trace, and the 3×3 Gram approximation to `K`.
3. `H3`: Explicit-formula and prime-side Montgomery–Vaughan Frobenius energy bound for
   the concrete Montgomery–Taylor window `φ_D` as `λ → 1⁻`.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1

open ZetaZeros Filter Classical Matrix MeasureTheory
open scoped BigOperators Topology

/-- Pure finite-dimensional stability rank-trace inequality with disjoint 3×3 pinching. -/
def H1 : Prop :=
  ∀ (d r b : ℕ) (V : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsHermitian),
    (Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card ≤ b →
    (∀ c : Fin r, ∑ k : Fin d, V k c ^ 2 ≤ 1) →
    ∀ (n : ℕ) (idx : Fin n → Fin 3 → Fin r),
      Function.Injective (fun p : Fin n × Fin 3 => idx p.1 p.2) →
      2 * (V * Vᵀ).trace + 4 * Q.trace - 4 * (b : ℝ) - (r : ℝ) +
        ∑ i : Fin n,
          (((Vᵀ * V) (idx i 0) (idx i 1)) ^ 2 +
           ((Vᵀ * V) (idx i 1) (idx i 2)) ^ 2 +
           ((Vᵀ * V) (idx i 0) (idx i 2)) ^ 2) ≤
        ∑ j : Fin d, ∑ k : Fin d, ((V * Vᵀ + Q) j k) ^ 2

/-- Zero-side Montgomery–Taylor frame construction, clipped trace lower bound, and 3×3 Gram
approximation to the normalized cosine kernel `K` via Poisson summation and off-grid decay. -/
def H2 : Prop :=
  let K := fun x : ℝ =>
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ ε : ℝ, 0 < ε → ∃ l0 : ℝ, 0 < l0 ∧ l0 < 1 ∧
    ∀ l : ℝ, l0 < l → l < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let m := analyticOrderNatAt riemannZeta
      let S := Z.filter fun z => z.re = 1 / 2 ∧ m z = 1
      let L := l * Real.log (T / (2 * Real.pi))
      let d := ⌊L * T / (2 * Real.pi)⌋₊
      let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
        Real.smoothTransition (L / 2 - |t|)
      let u := fun (z : ℂ) (k : Fin d) =>
        (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * (t : ℂ))) /
          (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
      ∃ (b : ℕ) (V : Matrix (Fin d) (Fin S.card) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
        (hQ : Q.IsHermitian) (e : Fin S.card ≃ S),
        (Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card ≤ b ∧
        (∀ c : Fin S.card, ∑ k : Fin d, V k c ^ 2 ≤ 1) ∧
        (∀ j k : Fin d, (V * Vᵀ + Q) j k = (∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re) ∧
        (∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4)) - S.card - ε * N riemannZeta T (2 * T) ≤
          2 * (V * Vᵀ).trace + 4 * Q.trace - 4 * (b : ℝ) - S.card ∧
        let y := fun c : Fin S.card => (e c : ℂ).im * (Real.log T / (2 * Real.pi))
        ∀ (n : ℕ) (idx : Fin n → Fin 3 → Fin S.card),
          Function.Injective (fun p : Fin n × Fin 3 => idx p.1 p.2) →
          (∀ i a b', |y (idx i a) - y (idx i b')| ≤ 100) →
          (∑ i : Fin n, (K (y (idx i 0) - y (idx i 1)) ^ 2 + K (y (idx i 1) - y (idx i 2)) ^ 2 +
            K (y (idx i 0) - y (idx i 2)) ^ 2)) / 4 ≤
          ∑ i : Fin n, (((Vᵀ * V) (idx i 0) (idx i 1)) ^ 2 + ((Vᵀ * V) (idx i 1) (idx i 2)) ^ 2 +
            ((Vᵀ * V) (idx i 0) (idx i 2)) ^ 2) + ε * N riemannZeta T (2 * T)

/-- Frobenius energy upper bound for the concrete Montgomery–Taylor zero-side matrix, from the
explicit formula and the prime-side Montgomery–Vaughan trace estimate as `l → 1⁻`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l0 : ℝ, 0 < l0 ∧ l0 < 1 ∧
    ∀ l : ℝ, l0 < l → l < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let m := analyticOrderNatAt riemannZeta
      let L := l * Real.log (T / (2 * Real.pi))
      let d := ⌊L * T / (2 * Real.pi)⌋₊
      let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
        Real.smoothTransition (L / 2 - |t|)
      let u := fun (z : ℂ) (k : Fin d) =>
        (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * (t : ℂ))) /
          (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
      ∑ j : Fin d, ∑ k : Fin d, ((∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re) ^ 2 ≤
        (montgomeryTaylorConst⁻¹ + ε) * N riemannZeta T (2 * T)

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_distinct_prop_lt_R1.H1 := by
  intro hLin hFrame hEnergy
  dsimp only [OMA.R_riemannZeta_distinct_prop_lt_R1.H1]
  intro ε hε
  obtain ⟨l1, _, hl1_lt, hF⟩ := hFrame (ε / 3) (by linarith)
  obtain ⟨l2, _, hl2_lt, hE⟩ := hEnergy (ε / 3) (by linarith)
  let l : ℝ := (max l1 l2 + 1) / 2
  have hl1 : l1 < l := by
    dsimp [l]
    linarith [le_max_left l1 l2, max_lt hl1_lt hl2_lt]
  have hl2 : l2 < l := by
    dsimp [l]
    linarith [le_max_right l1 l2, max_lt hl1_lt hl2_lt]
  have hl_lt : l < 1 := by
    dsimp [l]
    linarith [max_lt hl1_lt hl2_lt]
  filter_upwards [hF l hl1 hl_lt, hE l hl2 hl_lt, eventually_gt_atTop (1 : ℝ)] with T hFT hET hT1
  intro Z hZ n x hxY hxInj hxClose
  have hFT' := hFT Z hZ
  have hEn := hET Z hZ
  dsimp only at hFT' hEn ⊢
  obtain ⟨b, V, Q, hQ, e, hb, hcol, hA, hTr, hGram⟩ := hFT'
  let s : ℝ := Real.log T / (2 * Real.pi)
  have hLift : ∀ p : Fin n × Fin 3,
      ∃ c : Fin (Z.filter fun z => z.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta z = 1).card,
        (e c : ℂ).im * s = x p.1 p.2 := by
    intro p
    obtain ⟨z, hzS, hzx⟩ := Finset.mem_image.mp (hxY p.1 p.2)
    refine ⟨e.symm ⟨z, hzS⟩, ?_⟩
    simpa [s] using hzx
  let idx : Fin n → Fin 3 →
      Fin (Z.filter fun z => z.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta z = 1).card :=
    fun i j => Classical.choose (hLift (i, j))
  have hidx_eq : ∀ i j, (e (idx i j) : ℂ).im * s = x i j := fun i j =>
    Classical.choose_spec (hLift (i, j))
  have hidx_inj : Function.Injective (fun p : Fin n × Fin 3 => idx p.1 p.2) := by
    intro p q hpq
    dsimp only at hpq
    apply hxInj
    calc x p.1 p.2 = (e (idx p.1 p.2) : ℂ).im * s := (hidx_eq p.1 p.2).symm
      _ = (e (idx q.1 q.2) : ℂ).im * s := by rw [hpq]
      _ = x q.1 q.2 := hidx_eq q.1 q.2
  have hidx_close : ∀ i a b',
      |(e (idx i a) : ℂ).im * s - (e (idx i b') : ℂ).im * s| ≤ 100 := by
    intro i a b'
    rw [hidx_eq i a, hidx_eq i b']
    exact hxClose i a b'
  have hG := hGram n idx hidx_inj hidx_close
  have hL := hLin _ _ b V Q hQ hb hcol n idx hidx_inj
  have hL' :
      2 * (V * Vᵀ).trace + 4 * Q.trace - 4 * (b : ℝ) -
        ({z ∈ Z | z.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta z = 1}.card : ℝ) +
        ∑ i : Fin n,
          (((Vᵀ * V) (idx i 0) (idx i 1)) ^ 2 +
           ((Vᵀ * V) (idx i 1) (idx i 2)) ^ 2 +
           ((Vᵀ * V) (idx i 0) (idx i 2)) ^ 2) ≤
      (montgomeryTaylorConst⁻¹ + ε / 3) * (N riemannZeta T (2 * T) : ℝ) := by
    refine hL.trans ?_
    refine le_trans (le_of_eq ?_) hEn
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA j k]
  have hG' :
      (∑ i : Fin n,
        (((Real.sinc (Real.pi * (x i 0 - x i 1) - 1 / Real.sqrt 2) +
            Real.sinc (Real.pi * (x i 0 - x i 1) + 1 / Real.sqrt 2)) /
            (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
         ((Real.sinc (Real.pi * (x i 1 - x i 2) - 1 / Real.sqrt 2) +
            Real.sinc (Real.pi * (x i 1 - x i 2) + 1 / Real.sqrt 2)) /
            (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2 +
         ((Real.sinc (Real.pi * (x i 0 - x i 2) - 1 / Real.sqrt 2) +
            Real.sinc (Real.pi * (x i 0 - x i 2) + 1 / Real.sqrt 2)) /
            (2 * Real.sinc (1 / Real.sqrt 2))) ^ 2)) / 4 ≤
      ∑ i : Fin n,
        (((Vᵀ * V) (idx i 0) (idx i 1)) ^ 2 +
         ((Vᵀ * V) (idx i 1) (idx i 2)) ^ 2 +
         ((Vᵀ * V) (idx i 0) (idx i 2)) ^ 2) +
      ε / 3 * (N riemannZeta T (2 * T) : ℝ) := by
    refine le_trans (le_of_eq ?_) hG
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hidx_eq i 0, hidx_eq i 1, hidx_eq i 2]
  linarith [hTr, hG', hL']

end OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1
