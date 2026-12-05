import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @carterleffen

/-!
# Small-sieve telescoping, inverse-box covering, and guarded-hard variance

Reduce the per-profile bad-count exclusion for regular prime boxes to three modular pillars:
1. `H1`: uniform small-sieve fundamental lemma on squarefree moduli coprime to primes up to `w`,
2. `H2`: inverse-box rational covering bound for witnessing bad edges across an isolated prime bin,
3. `H3`: per-cofactor guarded-hard bad aligning prime fraction bound in an isolated prime bin.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ K0 w0 : ℝ, 1 ≤ K0 ∧ 2 ≤ w0 ∧
 ∀ (w : ℝ) (Y d : ℕ) (a : ℕ → ℕ), w0 ≤ w → 0 < Y → Squarefree d →
  (∀ p ∈ d.primeFactors, w < (p : ℝ)) → K0 ≤ log ((Y : ℝ) / (d : ℝ)) / log w →
  let Q := Nat.primesLE ⌊w⌋₊
  let μ := (Y : ℝ) * (∏ p ∈ Q, (1 - (p : ℝ)⁻¹))
  |(((Icc 1 Y).filter fun n => (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧
    ∀ p ∈ Q, ¬(n ≡ a p [MOD p])).card : ℝ) / (μ / (d : ℝ)) - 1| ≤ ε

def H2 : Prop := ∀ C1 C2 K α δ σ : ℝ,
 0 ≤ C1 → 0 ≤ C2 → 0 ≤ K → 0 < α → α ≤ 1 / 100 → 0 < δ → 0 < σ → σ ≤ 1 →
 ∃ F : ℕ, ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ 1 ∧ ∀ x : ℝ, 0 < x → x ≤ x0 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2; let B := L / log w
  let Z := exp (L / log L); let Qs := Nat.primesLE ⌊w⌋₊
  let μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
  let J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  ∀ (m : Fin M → ℕ) (i j : Fin M), i ≠ j → m i = 0 → m j = 0 →
   ((∑ b, m b : ℕ) : ℝ) ≤ C1 * log B →
   let Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
   let S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
   let R := w * exp ((i.1 : ℝ) * δl); let U := w * exp ((j.1 : ℝ) * δl)
   z ^ α ≤ R → R ≤ z ^ ((1 : ℝ) / 100) → U ≤ w ^ K →
   (∀ q ∈ Q, ∀ p ∈ J i, log ((Y : ℝ) / ((p : ℝ) * q)) / log w ≤ C2) →
   (∀ q ∈ Q, ∀ p ∈ J i, ∀ u ∈ J j, (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w) →
   ∀ a : ℕ → ℕ,
   let al := fun (r : ℚ) (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
   let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
     (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
   ∃ V : Finset ℚ, V.card ≤ F ∧
    (∀ r ∈ V, |(r.num : ℝ)| ≤ S * R * Z ^ 10 ∧ (r.den : ℝ) ≤ R * Z ^ 10) ∧
    (∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter fun t =>
      (¬∃ r ∈ V, al r t.1.1 ∧
        ((r.den * ∏ ℓ ∈ t.1.2.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10) ∧
      δ * (μ / ((t.1.1 : ℝ) * t.1.2 * t.2)) <
        |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / t.2|,
      ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) ≤
    σ * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹)

def H3 : Prop := ∀ α ε σ Cmin : ℝ, 0 < α → 0 < ε → 0 < σ →
 ∃ Cs : ℝ, 0 < Cs ∧ Cmin ≤ Cs ∧ ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ 1 ∧
 ∀ x : ℝ, 0 < x → x ≤ x0 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2
  let Z := exp (L / log L); let Qs := Nat.primesLE ⌊w⌋₊
  let μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  ∀ (R θ : ℝ) (a : ℕ → ℕ) (qf : ℕ) (r : ℚ) (h : ℕ),
   Squarefree qf → z ^ α ≤ R → x / 4 ≤ θ → θ ≤ x →
   (∀ t ∈ qf.primeFactors, w < (t : ℝ)) →
   let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
   (∀ p ∈ P, qf.Coprime p ∧ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * qf)) / log w) →
   1 ≤ h → h ≤ qf → (∀ t ∈ qf.primeFactors, h ≡ a t [MOD t]) →
   let al := fun (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
   let qA := ∏ t ∈ qf.primeFactors.filter al, t
   let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
   let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
   let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
   (H : ℝ) ≤ R * Z ^ 11 → Seff / (H : ℝ) ≤ Z ^ 12 → w ^ Cs ≤ Seff →
   ((P.filter fun p => al p ∧ ε < |(((Icc 1 Y).filter fun n =>
     (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ∧
     ∀ t ∈ Qs, ¬(n ≡ a t [MOD t])).card : ℝ) / (μ / ((p : ℝ) * qf)) - 1|).card : ℝ) ≤
   σ * (P.card : ℝ)

section

private lemma log_le_rpow_div {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma tendsto_w_atTop :
    Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16] with z hz
  have hL : 0 < log z := by linarith
  have hlogL : 0 < log (log z) := log_pos (by linarith)
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : (log (log z)) ^ 2 ≤ 16 * (log z) ^ ((1 : ℝ) / 2) := by
    have h1 : (log (log z)) ^ 2 ≤ ((log z) ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogL.le hle 2
    calc (log (log z)) ^ 2 ≤ 16 * ((log z) ^ ((1 : ℝ) / 4)) ^ 2 := by linarith
      _ = 16 * (log z) ^ ((1 : ℝ) / 2) := by
        rw [← rpow_natCast ((log z) ^ ((1 : ℝ) / 4)) 2, ← rpow_mul hL.le]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos hlogL)]
  calc 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (log (log z)) ^ 2
      ≤ 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (16 * (log z) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = (log z) ^ ((1 : ℝ) / 2) * (log z) ^ ((1 : ℝ) / 2) := by ring
    _ = log z := by rw [← rpow_add hL]; norm_num

private lemma tendsto_B_atTop :
    Tendsto (fun z : ℝ => log z / log (log z / (log (log z)) ^ 2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16, tendsto_w_atTop.eventually_ge_atTop 2] with z hz hw2
  have hL : 0 < log z := by linarith
  have hlogL1 : 1 ≤ log (log z) := by
    have : exp 1 ≤ log z := by linarith [exp_one_lt_d9]
    simpa [log_exp] using log_le_log (exp_pos 1) this
  have hw_le : log z / (log (log z)) ^ 2 ≤ log z := div_le_self hL.le (by nlinarith)
  have hlogw_pos : 0 < log (log z / (log (log z)) ^ 2) := log_pos (by linarith)
  have hlogw_le : log (log z / (log (log z)) ^ 2) ≤ log (log z) := log_le_log (by linarith) hw_le
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 2)
  rw [le_div_iff₀ hlogw_pos]
  calc 1 / 2 * (log z) ^ ((1 : ℝ) / 2) * log (log z / (log (log z)) ^ 2)
      ≤ 1 / 2 * (log z) ^ ((1 : ℝ) / 2) * (2 * (log z) ^ ((1 : ℝ) / 2)) := by
        have : log (log z / (log (log z)) ^ 2) ≤ 2 * (log z) ^ ((1 : ℝ) / 2) := by linarith
        gcongr
    _ = (log z) ^ ((1 : ℝ) / 2) * (log z) ^ ((1 : ℝ) / 2) := by ring
    _ = log z := by rw [← rpow_add hL]; norm_num

private lemma tendsto_w4_div_B :
    Tendsto (fun z : ℝ => (log z / (log (log z)) ^ 2) ^ ((1 : ℝ) / 4) /
      (log z / log (log z / (log (log z)) ^ 2))) atTop (nhds 0) := by
  have h0 : Tendsto (fun z : ℝ => 2 * (log z) ^ (-((1 : ℝ) / 4))) atTop (nhds 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_log_atTop).const_mul 2
    simpa only [Function.comp_apply, mul_zero] using h1
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [tendsto_w_atTop.eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 16] with z hw2 hL
    have hlogw : 0 < log (log z / (log (log z)) ^ 2) := log_pos (by linarith)
    positivity
  · filter_upwards [tendsto_w_atTop.eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 16,
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with z hw2 hL hLL
    dsimp only [Function.comp_apply] at hLL
    have hLp : 0 < log z := by linarith
    have hw_le : log z / (log (log z)) ^ 2 ≤ log z := div_le_self hLp.le (by nlinarith)
    have hlogw_pos : 0 < log (log z / (log (log z)) ^ 2) := log_pos (by linarith)
    have hlogw_le : log (log z / (log (log z)) ^ 2) ≤ 2 * (log z) ^ ((1 : ℝ) / 2) := by
      have h1 := log_le_log (by linarith) hw_le
      have h2 := log_le_rpow_div hLp (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hw4 : (log z / (log (log z)) ^ 2) ^ ((1 : ℝ) / 4) ≤ (log z) ^ ((1 : ℝ) / 4) :=
      rpow_le_rpow (by linarith) hw_le (by norm_num)
    calc (log z / (log (log z)) ^ 2) ^ ((1 : ℝ) / 4) / (log z / log (log z / (log (log z)) ^ 2))
        = (log z / (log (log z)) ^ 2) ^ ((1 : ℝ) / 4) * log (log z / (log (log z)) ^ 2) / log z := by
          field_simp
      _ ≤ (log z) ^ ((1 : ℝ) / 4) * (2 * (log z) ^ ((1 : ℝ) / 2)) / log z := by gcongr
      _ = 2 * ((log z) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 2) / log z) := by
          rw [rpow_add hLp]; ring
      _ = 2 * (log z) ^ (-((1 : ℝ) / 4)) := by
          rw [← rpow_sub_one hLp.ne']
          norm_num

private lemma eventual_scales (Kstar w0 c α x : ℝ)
    (hKs : 0 ≤ Kstar) (hc : 1 ≤ c) (hα : 0 < α) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∀ᶠ z : ℝ in atTop,
      let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2
      let B := L / log w; let Z := exp (L / log L)
      let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
      2 ≤ w ∧ w0 ≤ w ∧ w < z ∧ 0 < Y ∧ 1 ≤ log w ∧ log B ≤ 2 * log w ∧
      1 ≤ M ∧ 0 < δl ∧ δl ≤ log (1 + x) ∧ x / 4 ≤ exp δl - 1 ∧ exp δl - 1 ≤ x ∧
      2 ≤ Z ∧ 1 ≤ z ^ α ∧ w ^ (2 * Kstar + 5) ≤ Z ∧
      exp (2 * c * x * log w) ≤ Z ∧ w ^ (2 * Kstar + 3) < z ^ α ∧
      w ^ ((1 : ℝ) / 4) ≤ α * B ∧ 2 * Kstar + 5 < log ((Y : ℝ) / z) / log w := by
  have htL : Tendsto log atTop atTop := tendsto_log_atTop
  have htLL : Tendsto (fun z : ℝ => log (log z)) atTop atTop := htL.comp htL
  have ht_L_div_LL : Tendsto (fun z : ℝ => log z / log (log z)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_w_atTop
    filter_upwards [htLL.eventually_ge_atTop 1, htL.eventually_ge_atTop 1] with z hLL hL
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)
  have ht_L_div_z : Tendsto (fun z : ℝ => (log z) ^ 2 / z) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp htL
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, exp_neg, exp_log hz, div_eq_mul_inv]
  have ht_LL2_div_L : Tendsto (fun z : ℝ => (log (log z)) ^ 2 / log z) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp htLL
    refine h0.congr' ?_
    filter_upwards [htL.eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, exp_neg, exp_log hz, div_eq_mul_inv]
  filter_upwards [
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.eventual_scale,
    eventually_ge_atTop (16 : ℝ),
    htL.eventually_ge_atTop (max 16 (4 * log (1 + x) + 4)),
    htLL.eventually_ge_atTop 2,
    tendsto_w_atTop.eventually_ge_atTop (max 2 w0),
    tendsto_B_atTop.eventually_ge_atTop (max ((2 * Kstar + 10) / α) (2 * (2 * Kstar + 10))),
    ht_L_div_LL.eventually_ge_atTop (log 2 + 1),
    tendsto_w4_div_B.eventually (eventually_le_nhds hα),
    ht_L_div_z.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    ht_LL2_div_L.eventually (eventually_le_nhds (by positivity : 0 < (1 : ℝ) / (2 * Kstar + 2 * c * x + 6)))
  ] with z hbase hz16 hL_ge hLL2 hw_ge hB_ge hZ_ge hw4B hLz hLL2L
  dsimp only at hbase ⊢
  set L := log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (log L) ^ 2
  set B := L / log w
  set Z := exp (L / log L)
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  have hz_pos : 0 < z := by linarith only [hz16]
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL16]
  have hLL_pos : 0 < log L := by linarith only [hLL2]
  have hw2 : 2 ≤ w := (le_max_left 2 w0).trans hw_ge
  have hw0 : w0 ≤ w := (le_max_right 2 w0).trans hw_ge
  have hw_pos : 0 < w := by linarith only [hw2]
  have hlogw1 : 1 ≤ log w := hbase.2.2.2.1
  have hlogw_pos : 0 < log w := by linarith only [hlogw1]
  have hw_le_L : w ≤ L := div_le_self hL_pos.le (by nlinarith only [hLL2])
  have hlogw_le_LL : log w ≤ log L := log_le_log hw_pos hw_le_L
  have hB_pos : 0 < B := div_pos hL_pos hlogw_pos
  have hLL2_bound : (2 * Kstar + 2 * c * x + 6) * (log L) ^ 2 ≤ L := by
    have h1 := (div_le_div_iff₀ hL_pos (by positivity : 0 < 2 * Kstar + 2 * c * x + 6)).mp hLL2L
    linarith only [h1]
  have h6LL2 : 6 * (log L) ^ 2 ≤ L := by
    have hcoeff : (6 : ℝ) ≤ 2 * Kstar + 2 * c * x + 6 := by
      have : 0 ≤ 2 * c * x := by positivity
      linarith only [hKs, this]
    have hsq : 0 ≤ (log L) ^ 2 := sq_nonneg (log L)
    exact (mul_le_mul_of_nonneg_right hcoeff hsq).trans hLL2_bound
  have h2LL_le_LL2 : 2 * log L ≤ (log L) ^ 2 := by nlinarith only [hLL2]
  have hlog1x_pos : 0 < log (1 + x) := log_pos (by linarith only [hx])
  have hlogzw_ge : log (1 + x) ≤ log (z / w) := by
    rw [log_div hz_pos.ne' hw_pos.ne']
    change log (1 + x) ≤ L - log w
    have hL4 : 4 * log (1 + x) + 4 ≤ L := (le_max_right _ _).trans hL_ge
    linarith only [hlogw_le_LL, h6LL2, h2LL_le_LL2, hL4, hlog1x_pos]
  have hratio_ge1 : 1 ≤ log (z / w) / log (1 + x) := (one_le_div hlog1x_pos).mpr hlogzw_ge
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := hratio_ge1.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ 2 * (log (z / w) / log (1 + x)) := by
    have hlt : (M : ℝ) < log (z / w) / log (1 + x) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hratio_ge1])
    linarith only [hlt, hratio_ge1]
  have hδl_pos : 0 < δl := div_pos (hlog1x_pos.trans_le hlogzw_ge) hM_pos
  have hδl_le : δl ≤ log (1 + x) := by
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ hlog1x_pos).mp (Nat.le_ceil (log (z / w) / log (1 + x)))
    linarith only [h1]
  have hδl_ge : log (1 + x) / 2 ≤ δl := by
    rw [le_div_iff₀ hM_pos]
    have h1 := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ log (1 + x) / 2)
    have h2 : log (1 + x) / 2 * (2 * (log (z / w) / log (1 + x))) = log (z / w) := by field_simp
    linarith only [h1, h2]
  have hexp_le : exp δl - 1 ≤ x := by
    have h1 : exp δl ≤ 1 + x := by
      simpa [exp_log (by linarith only [hx] : 0 < 1 + x)] using exp_le_exp.mpr hδl_le
    linarith only [h1]
  have hexp_ge : x / 4 ≤ exp δl - 1 := by
    have h1 : 1 - (1 + x)⁻¹ ≤ log (1 + x) := Real.one_sub_inv_le_log_of_pos (by linarith only [hx])
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have h1x : 0 < 1 + x := by linarith only [hx]
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hx.le h1x (by linarith only [hx1])
    have hadd := add_one_le_exp δl
    linarith only [h1, h2, hδl_ge, hadd]
  have hZ2 : 2 ≤ Z := by
    have h1 : log 2 ≤ L / log L := by linarith only [hZ_ge]
    simpa [exp_log (by norm_num : (0 : ℝ) < 2)] using exp_le_exp.mpr h1
  have hzα1 : 1 ≤ z ^ α := one_le_rpow (by linarith only [hz16]) hα.le
  have h_wK_le_Z : w ^ (2 * Kstar + 5) ≤ Z := by
    rw [rpow_def_of_pos hw_pos]
    apply exp_le_exp.mpr
    rw [le_div_iff₀ hLL_pos]
    have h1 : log w * log L ≤ (log L) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlogw_le_LL hLL_pos.le
      linarith only [this]
    have h2 : (2 * Kstar + 5) * (log w * log L) ≤ (2 * Kstar + 5) * (log L) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by linarith only [hKs])
    have h0 : 0 ≤ 2 * c * x := by positivity
    have h3 : (2 * Kstar + 5) * (log L) ^ 2 ≤ (2 * Kstar + 2 * c * x + 6) * (log L) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h0]) (sq_nonneg _)
    linarith only [h2, h3, hLL2_bound]
  have h_expcx_le_Z : exp (2 * c * x * log w) ≤ Z := by
    apply exp_le_exp.mpr
    rw [le_div_iff₀ hLL_pos]
    have h1 : log w * log L ≤ (log L) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlogw_le_LL hLL_pos.le
      linarith only [this]
    have h2 : (2 * c * x) * (log w * log L) ≤ (2 * c * x) * (log L) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (2 * c * x) * (log L) ^ 2 ≤ (2 * Kstar + 2 * c * x + 6) * (log L) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hKs]) (sq_nonneg _)
    linarith only [h2, h3, hLL2_bound]
  have h_wK_lt_zα : w ^ (2 * Kstar + 3) < z ^ α := by
    rw [rpow_def_of_pos hw_pos, rpow_def_of_pos hz_pos]
    apply exp_lt_exp.mpr
    have hBα : (2 * Kstar + 10) / α ≤ B := (le_max_left _ _).trans hB_ge
    have h1 : 2 * Kstar + 10 ≤ α * B := by
      have := (div_le_iff₀ hα).mp hBα; linarith only [this]
    have h2 : (2 * Kstar + 10) * log w ≤ α * L := by
      have hmul := mul_le_mul_of_nonneg_right h1 hlogw_pos.le
      have hBL : α * B * log w = α * L := by dsimp only [B]; field_simp [hlogw_pos.ne']
      linarith only [hmul, hBL]
    have h3 : (2 * Kstar + 3) * log w < (2 * Kstar + 10) * log w :=
      mul_lt_mul_of_pos_right (by linarith only [hKs]) hlogw_pos
    linarith only [h2, h3]
  have h_w4_le_αB : w ^ ((1 : ℝ) / 4) ≤ α * B := (div_le_iff₀ hB_pos).mp hw4B
  have h_Yz_gt : 2 * Kstar + 5 < log ((Y : ℝ) / z) / log w := by
    have hz_gt_4L2 : 4 * L ^ 2 ≤ z := by
      have := (div_le_iff₀ hz_pos).mp hLz; linarith only [this]
    have hY_ge : z ^ 2 / (2 * L ^ 2) ≤ (Y : ℝ) := by
      have h1 : z ^ 2 / L ^ 2 - 1 ≤ (Y : ℝ) := by linarith only [Nat.lt_floor_add_one (z ^ 2 / L ^ 2)]
      have h2 : 1 ≤ z ^ 2 / (2 * L ^ 2) := by
        rw [one_le_div (by positivity : 0 < 2 * L ^ 2)]
        have h2a : 2 * L ^ 2 ≤ z := by linarith only [hz_gt_4L2, sq_nonneg L]
        have h2b : z ≤ z ^ 2 := by nlinarith only [hz16]
        linarith only [h2a, h2b]
      have h3 : z ^ 2 / L ^ 2 - z ^ 2 / (2 * L ^ 2) = z ^ 2 / (2 * L ^ 2) := by ring
      linarith only [h1, h2, h3]
    have hlogYz : L / 2 ≤ log ((Y : ℝ) / z) := by
      have h1 : z / (2 * L ^ 2) ≤ (Y : ℝ) / z := by
        calc z / (2 * L ^ 2) = (z ^ 2 / (2 * L ^ 2)) / z := by field_simp [hz_pos.ne']
          _ ≤ (Y : ℝ) / z := div_le_div_of_nonneg_right hY_ge hz_pos.le
      have h2 := log_le_log (by positivity : 0 < z / (2 * L ^ 2)) h1
      rw [log_div hz_pos.ne' (by positivity : (2 * L ^ 2 : ℝ) ≠ 0),
          log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : L ^ 2 ≠ 0),
          log_pow] at h2
      have hlog2 : log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
        simpa [log_exp] using log_le_log (by norm_num) this
      simp only [Nat.cast_ofNat] at h2
      linarith only [h2, hlog2, h6LL2, h2LL_le_LL2, hL16]
    have hB_2 : 2 * (2 * Kstar + 10) ≤ B := (le_max_right _ _).trans hB_ge
    calc 2 * Kstar + 5 < B / 2 := by linarith only [hB_2]
      _ = (L / 2) / log w := by dsimp only [B]; ring
      _ ≤ log ((Y : ℝ) / z) / log w := div_le_div_of_nonneg_right hlogYz hlogw_pos.le
  exact ⟨hw2, hw0, hbase.2.1, hbase.2.2.1, hlogw1, hbase.2.2.2.2,
    hM1, hδl_pos, hδl_le, hexp_ge, hexp_le, hZ2, hzα1, h_wK_le_Z, h_expcx_le_Z,
    h_wK_lt_zα, h_w4_le_αB, h_Yz_gt⟩

private lemma crt_finset_hit (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℕ) :
    ∃ r : ℕ, ∀ p ∈ S, r ≡ a p [MOD p] := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨r0, hr0⟩ := ih hs
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun he => hps (he ▸ hq))
    let sol := Nat.chineseRemainder hcop (a p) r0
    refine ⟨sol.val, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hqs
    · exact sol.property.1
    · have hdvd : q ∣ ∏ t ∈ s, t := dvd_prod_of_mem _ hqs
      exact (sol.property.2.of_dvd hdvd).trans (hr0 q hqs)

private lemma crt_exists_hit (qf : ℕ) (hqf : Squarefree qf) (a : ℕ → ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ qf ∧ ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t] := by
  have hq0 : 0 < qf := Nat.pos_of_ne_zero hqf.ne_zero
  obtain ⟨r, hr⟩ := crt_finset_hit qf.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) a
  by_cases h0 : r % qf = 0
  · refine ⟨qf, hq0, le_rfl, ?_⟩
    intro t ht
    have htd : t ∣ qf := Nat.dvd_of_mem_primeFactors ht
    have h1 : qf ≡ 0 [MOD t] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd htd, Nat.zero_mod]
    have h2 : r ≡ 0 [MOD t] := by
      have hqd : qf ∣ r := Nat.dvd_of_mod_eq_zero h0
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (htd.trans hqd), Nat.zero_mod]
    exact (h1.trans h2.symm).trans (hr t ht)
  · refine ⟨r % qf, Nat.pos_of_ne_zero h0, le_of_lt (Nat.mod_lt r hq0), ?_⟩
    intro t ht
    have htd : t ∣ qf := Nat.dvd_of_mem_primeFactors ht
    have hmod : r % qf ≡ r [MOD qf] := Nat.mod_modEq r qf
    exact (hmod.of_dvd htd).trans (hr t ht)

private lemma prime_mem_primesLE_iff (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    p ∈ Nat.primesLE ⌊x⌋₊ ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [Nat.mem_primesLE, Nat.le_floor_iff hx, and_comm]

private lemma mem_P_iff {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (p : ℕ) :
    p ∈ (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊) ↔ p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z := by
  simp only [Finset.mem_sdiff, prime_mem_primesLE_iff z hz, prime_mem_primesLE_iff w hw]
  constructor
  · rintro ⟨⟨hp, hpz⟩, hnot⟩
    refine ⟨hp, ?_, hpz⟩
    by_contra hle; exact hnot ⟨hp, not_lt.mp hle⟩
  · rintro ⟨hp, hwp, hpz⟩
    exact ⟨⟨hp, hpz⟩, fun h => not_le.mpr hwp h.2⟩

private lemma mem_J_iff {w z x : ℝ} (hw : 1 < w) (hwz : w < z) (_hx : 0 < x)
    (hM1 : 1 ≤ ⌈log (z / w) / log (1 + x)⌉₊) (b : Fin ⌈log (z / w) / log (1 + x)⌉₊) (p : ℕ) :
    let M := ⌈log (z / w) / log (1 + x)⌉₊
    let δl := log (z / w) / (M : ℝ)
    let P := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    let lab := fun q : ℕ => min (M - 1) (⌈log ((q : ℝ) / w) / δl⌉₊ - 1)
    let Jb := Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \
      Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊
    p ∈ Jb ↔ p ∈ P ∧ lab p = b.1 := by
  dsimp only
  let M := ⌈log (z / w) / log (1 + x)⌉₊
  let δl := log (z / w) / (M : ℝ)
  have hb_lt : b.1 < M := b.2
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlogzw : 0 < log (z / w) := log_pos ((one_lt_div hw0).mpr hwz)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hδl : 0 < δl := div_pos hlogzw hMpos
  have hMδl : (M : ℝ) * δl = log (z / w) := by dsimp only [δl]; field_simp
  have hlo0 : 0 ≤ w * exp ((b.1 : ℝ) * δl) := by positivity
  have hhi0 : 0 ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) := by positivity
  have hlo_ge_w : w ≤ w * exp ((b.1 : ℝ) * δl) := by
    have : (1 : ℝ) ≤ exp ((b.1 : ℝ) * δl) := one_le_exp (by positivity)
    nlinarith
  have hhi_le_z : w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) ≤ z := by
    have hb1 : ((b.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hb_lt)
    have h1 : ((b.1 + 1 : ℕ) : ℝ) * δl ≤ log (z / w) := by
      calc ((b.1 + 1 : ℕ) : ℝ) * δl ≤ (M : ℝ) * δl := mul_le_mul_of_nonneg_right hb1 hδl.le
        _ = log (z / w) := hMδl
    calc w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp (log (z / w)) := by gcongr
      _ = w * (z / w) := by rw [exp_log (div_pos hz0 hw0)]
      _ = z := by field_simp
  rw [mem_P_iff hw0.le hz0.le]
  change p ∈ Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \
      Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊ ↔ _
  simp only [Finset.mem_sdiff, prime_mem_primesLE_iff _ hhi0, prime_mem_primesLE_iff _ hlo0]
  constructor
  · rintro ⟨⟨hp, hphi⟩, hnot⟩
    have hplo : w * exp ((b.1 : ℝ) * δl) < (p : ℝ) := by
      by_contra hle; exact hnot ⟨hp, not_lt.mp hle⟩
    have hpw : w < (p : ℝ) := hlo_ge_w.trans_lt hplo
    have hpz : (p : ℝ) ≤ z := hphi.trans hhi_le_z
    refine ⟨⟨hp, hpw, hpz⟩, ?_⟩
    have hp0 : (0 : ℝ) < p := by linarith
    have hr_lo : (b.1 : ℝ) < log ((p : ℝ) / w) / δl := by
      rw [lt_div_iff₀ hδl]
      have h1 : exp ((b.1 : ℝ) * δl) < (p : ℝ) / w := (lt_div_iff₀ hw0).mpr (by linarith)
      have h2 := log_lt_log (exp_pos _) h1
      rwa [log_exp] at h2
    have hr_hi : log ((p : ℝ) / w) / δl ≤ ((b.1 + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hδl]
      have h1 : (p : ℝ) / w ≤ exp (((b.1 + 1 : ℕ) : ℝ) * δl) := (div_le_iff₀ hw0).mpr (by linarith)
      have h2 := log_le_log (div_pos hp0 hw0) h1
      rwa [log_exp] at h2
    have hceil_eq : ⌈log ((p : ℝ) / w) / δl⌉₊ = b.1 + 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr hr_hi
      · have hgt : b.1 < ⌈log ((p : ℝ) / w) / δl⌉₊ := Nat.lt_ceil.mpr hr_lo
        omega
    change min (M - 1) (⌈log ((p : ℝ) / w) / δl⌉₊ - 1) = b.1
    rw [hceil_eq]
    have : b.1 ≤ M - 1 := by omega
    simp [min_eq_right this]
  · rintro ⟨⟨hp, hpw, hpz⟩, hlab⟩
    change min (M - 1) (⌈log ((p : ℝ) / w) / δl⌉₊ - 1) = b.1 at hlab
    have hp0 : (0 : ℝ) < p := by linarith
    have hr_pos : 0 < log ((p : ℝ) / w) / δl :=
      div_pos (log_pos ((one_lt_div hw0).mpr hpw)) hδl
    have hr_le_M : log ((p : ℝ) / w) / δl ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδl, hMδl]
      exact log_le_log (div_pos hp0 hw0) (div_le_div_of_nonneg_right hpz hw0.le)
    have hceil_ge1 : 1 ≤ ⌈log ((p : ℝ) / w) / δl⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr_pos).ne'
    have hceil_leM : ⌈log ((p : ℝ) / w) / δl⌉₊ ≤ M := Nat.ceil_le.mpr hr_le_M
    have hmin_eq : min (M - 1) (⌈log ((p : ℝ) / w) / δl⌉₊ - 1) = ⌈log ((p : ℝ) / w) / δl⌉₊ - 1 :=
      min_eq_right (by omega)
    rw [hmin_eq] at hlab
    have hceil_eq : ⌈log ((p : ℝ) / w) / δl⌉₊ = b.1 + 1 := by omega
    have hgt : (b.1 : ℝ) < log ((p : ℝ) / w) / δl := by
      have : b.1 < ⌈log ((p : ℝ) / w) / δl⌉₊ := by omega
      exact Nat.lt_ceil.mp this
    have hle : log ((p : ℝ) / w) / δl ≤ ((b.1 + 1 : ℕ) : ℝ) := by
      calc log ((p : ℝ) / w) / δl ≤ (⌈log ((p : ℝ) / w) / δl⌉₊ : ℝ) := Nat.le_ceil _
        _ = ((b.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hceil_eq
    have hplo : w * exp ((b.1 : ℝ) * δl) < (p : ℝ) := by
      have h1 : (b.1 : ℝ) * δl < log ((p : ℝ) / w) := (lt_div_iff₀ hδl).mp hgt
      have h2 := exp_lt_exp.mpr h1
      rw [exp_log (div_pos hp0 hw0)] at h2
      linarith [(lt_div_iff₀ hw0).mp h2]
    have hphi : (p : ℝ) ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) := by
      have h1 : log ((p : ℝ) / w) ≤ ((b.1 + 1 : ℕ) : ℝ) * δl := (div_le_iff₀ hδl).mp hle
      have h2 := exp_le_exp.mpr h1
      rw [exp_log (div_pos hp0 hw0)] at h2
      linarith [(div_le_iff₀ hw0).mp h2]
    exact ⟨⟨hp, hphi⟩, fun h => not_lt.mpr h.2 hplo⟩

private lemma J_eq_primeBin (w δl : ℝ) (b : ℕ) :
    Nat.primesLE ⌊w * exp (((b + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ =
    Nat.primesLE ⌊(1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))⌋₊ \
      Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ := by
  have heq : (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl)) = w * exp (((b + 1 : ℕ) : ℝ) * δl) := by
    calc (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))
        = w * (exp ((b : ℝ) * δl) * exp δl) := by ring
      _ = w * exp ((b : ℝ) * δl + δl) := by rw [← exp_add]
      _ = w * exp (((b + 1 : ℕ) : ℝ) * δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [heq]

private lemma piFinset_biUnion_inj {M : ℕ} (J : Fin M → Finset ℕ)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) :
    Set.InjOn (fun f : Fin M → Finset ℕ => Finset.univ.biUnion f)
      (Fintype.piFinset (fun b => (J b).powersetCard (m b)) : Set (Fin M → Finset ℕ)) := by
  intro f hf g hg heq
  dsimp only at heq
  funext b
  ext p
  have hf_sub : ∀ c, f c ⊆ J c := fun c =>
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp (mem_coe.mp hf)) c)).1
  have hg_sub : ∀ c, g c ⊆ J c := fun c =>
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp (mem_coe.mp hg)) c)).1
  constructor
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion g := by
      rw [← heq]; exact mem_biUnion.mpr ⟨b, mem_univ b, hp⟩
    obtain ⟨c, _, hpc⟩ := mem_biUnion.mp hmem
    by_cases hbc : b = c
    · rwa [hbc]
    · exact absurd (hg_sub c hpc) (Finset.disjoint_left.mp (hdisj hbc) (hf_sub b hp))
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion f := by
      rw [heq]; exact mem_biUnion.mpr ⟨b, mem_univ b, hp⟩
    obtain ⟨c, _, hpc⟩ := mem_biUnion.mp hmem
    by_cases hbc : b = c
    · rwa [hbc]
    · exact absurd (hf_sub c hpc) (Finset.disjoint_left.mp (hdisj hbc) (hg_sub b hp))

private lemma finset_primes_prod_sq_pf (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  have hsq : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Nat.squarefree_mul_iff]
      have hp : p.Prime := hS p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes hp (hs q hq)).mpr (fun he => hps (he ▸ hq))
      exact ⟨hcop, hp.squarefree, ih hs⟩
  have hpf : (∏ p ∈ S, p).primeFactors = S := by
    ext q
    rw [Nat.mem_primeFactors]
    have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
    constructor
    · rintro ⟨hq, hd, _⟩
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp
      rwa [this]
    · intro hq; exact ⟨hS q hq, dvd_prod_of_mem _ hq, hne⟩
  exact ⟨hsq, hpf⟩

private lemma cofactor_prod_primeFactors {M : ℕ} (J : Fin M → Finset ℕ)
    (hprime : ∀ b, ∀ p ∈ J b, p.Prime)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (f : Fin M → Finset ℕ) (hf : ∀ b, f b ⊆ J b) :
    Squarefree (∏ b : Fin M, ∏ p ∈ f b, p) ∧
    (∏ b : Fin M, ∏ p ∈ f b, p).primeFactors = Finset.univ.biUnion f := by
  have hprod_eq : (∏ b : Fin M, ∏ p ∈ f b, p) = ∏ p ∈ Finset.univ.biUnion f, p := by
    rw [Finset.prod_biUnion]
    intro a _ b _ hab
    exact (hdisj hab).mono (hf a) (hf b)
  rw [hprod_eq]
  apply finset_primes_prod_sq_pf
  intro p hp
  obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
  exact hprime b p (hf b hpb)

private lemma cofactor_prod_inj {M : ℕ} (J : Fin M → Finset ℕ)
    (hprime : ∀ b, ∀ p ∈ J b, p.Prime)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) :
    Set.InjOn (fun f : Fin M → Finset ℕ => ∏ b : Fin M, ∏ p ∈ f b, p)
      (Fintype.piFinset (fun b => (J b).powersetCard (m b)) : Set (Fin M → Finset ℕ)) := by
  intro f hf g hg heq
  dsimp only at heq
  have hf_sub : ∀ c, f c ⊆ J c := fun c =>
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp (mem_coe.mp hf)) c)).1
  have hg_sub : ∀ c, g c ⊆ J c := fun c =>
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp (mem_coe.mp hg)) c)).1
  have hpf := congrArg Nat.primeFactors heq
  rw [(cofactor_prod_primeFactors J hprime hdisj f hf_sub).2,
      (cofactor_prod_primeFactors J hprime hdisj g hg_sub).2] at hpf
  exact piFinset_biUnion_inj J hdisj m hf hg hpf

private lemma card_filter_eq_count_map (u : Finset ℕ) (lab : ℕ → ℕ) (k : ℕ) :
    (u.filter (fun q => lab q = k)).card = (u.val.map lab).count k := by
  induction u using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.filter_insert, Finset.insert_val_of_notMem hps, Multiset.map_cons, Multiset.count_cons]
    by_cases h : lab p = k
    · rw [if_pos h, Finset.card_insert_of_notMem (fun hm => hps (mem_filter.mp hm).1), ih, if_pos h.symm]
    · rw [if_neg h, ih, if_neg (Ne.symm h), add_zero]

private lemma multiset_card_eq_sum_count {M : ℕ} (t : Multiset ℕ) (ht : ∀ b ∈ t, b < M) :
    t.card = ∑ b : Fin M, t.count b.1 := by
  induction t using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha : a < M := ht a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, b < M := fun b hb => ht b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, ih hs]
    have hsum : (∑ b : Fin M, (a ::ₘ s).count b.1) =
        (∑ b : Fin M, s.count b.1) + (∑ b : Fin M, if a = b.1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [Multiset.count_cons]; simp only [eq_comm]
    have h1 : (∑ b : Fin M, if a = b.1 then 1 else 0) = 1 := by
      let b0 : Fin M := ⟨a, ha⟩
      rw [Finset.sum_eq_single b0]
      · simp [b0]
      · intro b _ hne
        have : a ≠ b.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ b0) h
    rw [hsum, h1, add_comm]

private lemma box_eq_image_piFinset {M : ℕ} (P : Finset ℕ) (lab : ℕ → ℕ)
    (J : Fin M → Finset ℕ)
    (hJ : ∀ b : Fin M, ∀ p, p ∈ J b ↔ p ∈ P ∧ lab p = b.1)
    (hP_lt : ∀ p ∈ P, lab p < M)
    (t : Multiset ℕ) (ht : ∀ b ∈ t, b < M) :
    let m : Fin M → ℕ := fun b => t.count b.1
    P.powerset.filter (fun v => v.val.map lab = t) =
      (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b)).image
        (fun f => Finset.univ.biUnion f) := by
  dsimp only
  ext v
  simp only [mem_filter, mem_powerset, mem_image, Fintype.mem_piFinset, mem_powersetCard]
  constructor
  · rintro ⟨hvP, hmap⟩
    refine ⟨fun b => v.filter (fun p => lab p = b.1), ?_, ?_⟩
    · intro b
      have hcard : (v.filter (fun p => lab p = b.1)).card = t.count b.1 := by
        rw [card_filter_eq_count_map, hmap]
      exact ⟨fun p hp => (hJ b p).mpr ⟨hvP (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩, hcard⟩
    · ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨b, hvp, _⟩; exact hvp
      · intro hvp; exact ⟨⟨lab p, hP_lt p (hvP hvp)⟩, hvp, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hvP : Finset.univ.biUnion f ⊆ P := by
      intro p hp
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
      exact ((hJ b p).mp ((hf b).1 hpb)).1
    refine ⟨hvP, ?_⟩
    ext k
    by_cases hk : k < M
    · let b : Fin M := ⟨k, hk⟩
      have hfilt : (Finset.univ.biUnion f).filter (fun p => lab p = k) = f b := by
        ext p
        simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨⟨c, hpc⟩, hlab⟩
          have hc : lab p = c.1 := ((hJ c p).mp ((hf c).1 hpc)).2
          have hcb : c = b := Fin.ext (hc.symm.trans hlab)
          rwa [← hcb]
        · intro hpb
          exact ⟨⟨b, hpb⟩, ((hJ b p).mp ((hf b).1 hpb)).2⟩
      have hc : ((Finset.univ.biUnion f).filter (fun p => lab p = k)).card =
          ((Finset.univ.biUnion f).val.map lab).count k := card_filter_eq_count_map _ lab k
      rw [← hc, hfilt, (hf b).2]
    · have h0t : t.count k = 0 := Multiset.count_eq_zero.mpr (fun h => hk (ht k h))
      have h0m : ((Finset.univ.biUnion f).val.map lab).count k = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨p, hp, hlab⟩ := Multiset.mem_map.mp hmem
        exact hk (hlab ▸ hP_lt p (hvP hp))
      rw [h0t, h0m]

private lemma piFinset_prod_inv_sum {M : ℕ} (J : Fin M → Finset ℕ)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) :
    (∑ f ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b)),
      (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹) =
    ∏ b : Fin M, (∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹) := by
  have hterm : ∀ f ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b)),
      (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹ = ∏ b : Fin M, (∏ p ∈ f b, (p : ℝ))⁻¹ := by
    intro f hf
    rw [Finset.prod_biUnion, Finset.prod_inv_distrib]
    intro a _ b _ hab
    exact (hdisj hab).mono
      (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) a)).1
      (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).1
  rw [Finset.sum_congr rfl hterm]
  exact (Finset.prod_univ_sum (fun b : Fin M => (J b).powersetCard (m b))
    (fun (_ : Fin M) (s : Finset ℕ) => (∏ p ∈ s, (p : ℝ))⁻¹)).symm

private lemma piFinset_cofactor_harmonic {M : ℕ} (J : Fin M → Finset ℕ)
    (hprime : ∀ b, ∀ p ∈ J b, p.Prime)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) :
    let Q : Finset ℕ := (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b)).image
      (fun f => ∏ b, ∏ p ∈ f b, p)
    (∑ q ∈ Q, (q : ℝ)⁻¹) =
      ∏ b : Fin M, (∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹) := by
  dsimp only
  rw [Finset.sum_image (cofactor_prod_inj J hprime hdisj m)]
  have hcast : ∀ f ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b)),
      ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ)⁻¹ =
        ∏ b : Fin M, (∏ p ∈ f b, (p : ℝ))⁻¹ := by
    intro f _
    push_cast
    rw [Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hcast]
  exact (Finset.prod_univ_sum (fun b : Fin M => (J b).powersetCard (m b))
    (fun (_ : Fin M) (s : Finset ℕ) => (∏ p ∈ s, (p : ℝ))⁻¹)).symm

private lemma powersetCard_one_inv_sum (S : Finset ℕ) :
    (∑ s ∈ S.powersetCard 1, (∏ p ∈ s, (p : ℝ))⁻¹) = ∑ p ∈ S, (p : ℝ)⁻¹ := by
  simp [Finset.powersetCard_one]

private lemma box_subset_prod_ratio {M : ℕ} {w δl : ℝ} (hw : 0 < w) (_hδl : 0 < δl)
    (J : Fin M → Finset ℕ)
    (hJ_bds : ∀ b : Fin M, ∀ p ∈ J b, w * exp ((b.1 : ℝ) * δl) < (p : ℝ) ∧
      (p : ℝ) ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl))
    (m : Fin M → ℕ) (f₁ f₂ : Fin M → Finset ℕ)
    (hf₁ : f₁ ∈ Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b))
    (hf₂ : f₂ ∈ Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b))
    (I : Finset (Fin M)) :
    (∏ b ∈ I, ∏ p ∈ f₂ b, (p : ℝ)) ≤
      (∏ b ∈ I, ∏ p ∈ f₁ b, (p : ℝ)) * exp (((∑ b ∈ I, m b : ℕ) : ℝ) * δl) := by
  have h1 : ∀ b ∈ I, (∏ p ∈ f₂ b, (p : ℝ)) ≤
      (∏ p ∈ f₁ b, (p : ℝ)) * exp ((m b : ℝ) * δl) := by
    intro b _
    have hsub1 := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf₁) b)).1
    have hcard1 := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf₁) b)).2
    have hsub2 := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf₂) b)).1
    have hcard2 := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf₂) b)).2
    have hhi : (∏ p ∈ f₂ b, (p : ℝ)) ≤ (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) := by
      calc (∏ p ∈ f₂ b, (p : ℝ)) ≤ ∏ _p ∈ f₂ b, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (hJ_bds b p (hsub2 hp)).2)
        _ = (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (f₂ b).card := Finset.prod_const _
        _ = _ := by rw [hcard2]
    have hlo : (w * exp ((b.1 : ℝ) * δl)) ^ (m b) ≤ ∏ p ∈ f₁ b, (p : ℝ) := by
      calc (w * exp ((b.1 : ℝ) * δl)) ^ (m b) = ∏ _p ∈ f₁ b, (w * exp ((b.1 : ℝ) * δl)) := by
            rw [Finset.prod_const, hcard1]
        _ ≤ ∏ p ∈ f₁ b, (p : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hJ_bds b p (hsub1 hp)).1.le)
    have hpow : (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) =
        (w * exp ((b.1 : ℝ) * δl)) ^ (m b) * exp ((m b : ℝ) * δl) := by
      rw [Real.exp_nat_mul δl (m b), ← mul_pow]
      congr 1
      calc w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)
          = w * exp ((b.1 : ℝ) * δl + δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = w * (exp ((b.1 : ℝ) * δl) * exp δl) := by rw [exp_add]
        _ = w * exp ((b.1 : ℝ) * δl) * exp δl := by ring
    rw [hpow] at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_right hlo (exp_pos _).le)
  calc (∏ b ∈ I, ∏ p ∈ f₂ b, (p : ℝ))
      ≤ ∏ b ∈ I, ((∏ p ∈ f₁ b, (p : ℝ)) * exp ((m b : ℝ) * δl)) :=
        Finset.prod_le_prod (fun b _ => Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) h1
    _ = (∏ b ∈ I, ∏ p ∈ f₁ b, (p : ℝ)) * ∏ b ∈ I, exp ((m b : ℝ) * δl) := Finset.prod_mul_distrib
    _ = (∏ b ∈ I, ∏ p ∈ f₁ b, (p : ℝ)) * exp (((∑ b ∈ I, m b : ℕ) : ℝ) * δl) := by
        congr 1
        rw [← exp_sum, Nat.cast_sum, Finset.sum_mul]

private lemma cofactor_scale_div_le {M : ℕ} {w δl : ℝ} (hw : 0 < w) (_hδl : 0 < δl)
    (J : Fin M → Finset ℕ)
    (hJ_bds : ∀ b : Fin M, ∀ p ∈ J b, w * exp ((b.1 : ℝ) * δl) < (p : ℝ) ∧
      (p : ℝ) ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl))
    (m : Fin M → ℕ) (q : ℕ)
    (hq : q ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b)).image
      (fun f => ∏ b, ∏ p ∈ f b, p)) :
    (∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)) / (q : ℝ) ≤
      exp (((∑ b : Fin M, m b : ℕ) : ℝ) * δl) := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hq
  have hq_pos : (0 : ℝ) < (∏ b : Fin M, ∏ p ∈ f b, p : ℕ) := by
    push_cast
    apply Finset.prod_pos
    intro b _
    apply Finset.prod_pos
    intro p hp
    have hsub := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).1
    exact lt_trans (by positivity) (hJ_bds b p (hsub hp)).1
  rw [div_le_iff₀ hq_pos]
  have h1 : ∀ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) ≤
      (∏ p ∈ f b, (p : ℝ)) * exp ((m b : ℝ) * δl) := by
    intro b
    have hsub := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).1
    have hcard := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).2
    have hlo : (w * exp ((b.1 : ℝ) * δl)) ^ (m b) ≤ ∏ p ∈ f b, (p : ℝ) := by
      calc (w * exp ((b.1 : ℝ) * δl)) ^ (m b) = ∏ _p ∈ f b, (w * exp ((b.1 : ℝ) * δl)) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ p ∈ f b, (p : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hJ_bds b p (hsub hp)).1.le)
    have hpow : (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) =
        (w * exp ((b.1 : ℝ) * δl)) ^ (m b) * exp ((m b : ℝ) * δl) := by
      rw [Real.exp_nat_mul δl (m b), ← mul_pow]
      congr 1
      calc w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)
          = w * exp ((b.1 : ℝ) * δl + δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = w * (exp ((b.1 : ℝ) * δl) * exp δl) := by rw [exp_add]
        _ = w * exp ((b.1 : ℝ) * δl) * exp δl := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hlo (exp_pos _).le
  calc (∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b))
      ≤ ∏ b : Fin M, ((∏ p ∈ f b, (p : ℝ)) * exp ((m b : ℝ) * δl)) :=
        Finset.prod_le_prod (fun b _ => by positivity) (fun b _ => h1 b)
    _ = (∏ b : Fin M, ∏ p ∈ f b, (p : ℝ)) * ∏ b : Fin M, exp ((m b : ℝ) * δl) := Finset.prod_mul_distrib
    _ = exp (((∑ b : Fin M, m b : ℕ) : ℝ) * δl) * ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ) := by
        rw [← exp_sum, Nat.cast_sum, Finset.sum_mul, mul_comm]
        push_cast; rfl

private lemma reg_log_gap_lower {w z c x : ℝ} {Y : ℕ}
    (hw : 1 < w) (hwz : w < z) (hY : 0 < Y) (_hc : 1 ≤ c) (_hx : 0 < x) (hcx : 800 * c * x ≤ 1)
    (hYz : 5 < log ((Y : ℝ) / z) / log w)
    (u : Finset ℕ) (huP : ∀ p ∈ u, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (hu_ne : u.Nonempty)
    (hu_even : ∀ p ∈ u, Even (u.filter (p ≤ ·)).card →
      max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) + 20 * c * x <
        log ((Y : ℝ) / ∏ q ∈ u.filter (p ≤ ·), (q : ℝ)) / log w + 2 - 1 / 100) :
    (1 : ℝ) / 100 + 20 * c * x < log ((Y : ℝ) / ∏ q ∈ u, (q : ℝ)) / log w := by
  have hlogw : 0 < log w := log_pos hw
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  by_cases hev : Even u.card
  · let p := u.min' hu_ne
    have hp : p ∈ u := Finset.min'_mem u hu_ne
    have hfilt : u.filter (p ≤ ·) = u := by
      ext q; simp only [mem_filter, and_iff_left_iff_imp]
      intro hq; exact Finset.min'_le u q hq
    have h1 := hu_even p hp (by rwa [hfilt])
    rw [hfilt] at h1
    have hep : 1 < log (p : ℝ) / log w :=
      (one_lt_div hlogw).mpr (log_lt_log (by linarith) (huP p hp).2.1)
    have hmax : log (p : ℝ) / log w + 2 ≤ max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) :=
      le_max_right _ _
    linarith
  · by_cases hcard1 : u.card = 1
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hp := huP p (mem_singleton_self p)
      have hp0 : (0 : ℝ) < p := by linarith
      have hle : log ((Y : ℝ) / z) / log w ≤ log ((Y : ℝ) / (p : ℝ)) / log w := by
        apply div_le_div_of_nonneg_right _ hlogw.le
        exact log_le_log (div_pos hYpos (by linarith)) (div_le_div_of_nonneg_left hYpos.le hp0 hp.2.2)
      simp only [Finset.prod_singleton]
      linarith
    · let q := u.min' hu_ne
      have hq : q ∈ u := Finset.min'_mem u hu_ne
      have hne_er : (u.erase q).Nonempty := by
        have : 1 < u.card := by have := Finset.card_pos.mpr hu_ne; omega
        rw [← Finset.card_pos, Finset.card_erase_of_mem hq]; omega
      let p := (u.erase q).min' hne_er
      have hp_er : p ∈ u.erase q := Finset.min'_mem _ hne_er
      have hp : p ∈ u := mem_of_mem_erase hp_er
      have hqp : q < p := lt_of_le_of_ne (Finset.min'_le u p hp) (mem_erase.mp hp_er).1.symm
      have hfilt : u.filter (p ≤ ·) = u.erase q := by
        ext r; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hr, hpr⟩ => ⟨fun h => by subst h; omega, hr⟩,
               fun ⟨hrq, hr⟩ => ⟨hr, Finset.min'_le _ r (mem_erase.mpr ⟨hrq, hr⟩)⟩⟩
      have hev_er : Even (u.filter (p ≤ ·)).card := by
        rw [hfilt, Finset.card_erase_of_mem hq]
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨k, by omega⟩
      have h1 := hu_even p hp hev_er
      rw [hfilt] at h1
      have hprod_u : (∏ r ∈ u, (r : ℝ)) = (∏ r ∈ u.erase q, (r : ℝ)) * (q : ℝ) :=
        (Finset.mul_prod_erase u (fun r => (r : ℝ)) hq).symm.trans (mul_comm _ _)
      have hq0 : (0 : ℝ) < q := by linarith [(huP q hq).2.1]
      have hDer_pos : 0 < ∏ r ∈ u.erase q, (r : ℝ) :=
        Finset.prod_pos (fun r hr => by linarith [(huP r (mem_of_mem_erase hr)).2.1])
      have hlog_eq : log ((Y : ℝ) / ∏ r ∈ u, (r : ℝ)) / log w =
          log ((Y : ℝ) / ∏ r ∈ u.erase q, (r : ℝ)) / log w - log (q : ℝ) / log w := by
        rw [hprod_u, div_mul_eq_div_div, log_div (div_pos hYpos hDer_pos).ne' hq0.ne', sub_div]
      have hq_lt_p : log (q : ℝ) / log w < log (p : ℝ) / log w :=
        div_lt_div_of_pos_right (log_lt_log hq0 (by exact_mod_cast hqp)) hlogw
      have hmax : log (p : ℝ) / log w + 2 ≤ max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) :=
        le_max_right _ _
      linarith

private lemma telescoping_step (f : ℕ → ℝ) (m0 r : ℕ) (hm0 : m0 < r) (ε : ℝ)
    (hf0 : |f m0| ≤ ε / 2) (hfr : ε < |f r|) :
    ∃ m, m0 ≤ m ∧ m < r ∧ ε / (2 * ((r - m0 : ℕ) : ℝ)) < |f (m + 1) - f m| := by
  have hdiff : ε / 2 < |f r - f m0| := by
    have htri : |f r| ≤ |f r - f m0| + |f m0| := by
      have := abs_add_le (f r - f m0) (f m0); simpa using this
    linarith
  have htele : f r - f m0 = ∑ k ∈ Finset.range (r - m0), (f (m0 + k + 1) - f (m0 + k)) := by
    have h := Finset.sum_range_sub (fun k => f (m0 + k)) (r - m0)
    have hr : m0 + (r - m0) = r := by omega
    rw [hr, add_zero] at h
    exact h.symm
  by_contra hall
  push Not at hall
  have hsum : |f r - f m0| ≤ ∑ k ∈ Finset.range (r - m0), |f (m0 + k + 1) - f (m0 + k)| := by
    rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
  have hle : (∑ k ∈ Finset.range (r - m0), |f (m0 + k + 1) - f (m0 + k)|) ≤
      ∑ _k ∈ Finset.range (r - m0), (ε / (2 * ((r - m0 : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact hall (m0 + k) (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hrm0 : (0 : ℝ) < ((r - m0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - m0)
  have hsimp : ((r - m0 : ℕ) : ℝ) * (ε / (2 * ((r - m0 : ℕ) : ℝ))) = ε / 2 := by field_simp
  linarith

private lemma effective_guards_and_soft (Y : ℕ) (w R Z Cs : ℝ) (a : ℕ → ℕ) (r : ℚ)
    (p q_par e_rem h : ℕ)
    (hw : 2 ≤ w) (hR1 : 1 ≤ R) (hZ2 : 2 ≤ Z) (hp_prime : p.Prime) (hRp : R ≤ (p : ℝ))
    (hq_par_pos : 0 < q_par) (he_pos : 0 < e_rem) (hqf : Squarefree (q_par * e_rem))
    (hp_qf_cop : (q_par * e_rem).Coprime p) (hY_le : p * (q_par * e_rem) ≤ Y)
    (hh1 : 1 ≤ h) (hh2 : h ≤ q_par * e_rem)
    (hh_mod : ∀ t ∈ (q_par * e_rem).primeFactors, h ≡ a t [MOD t])
    (hS : ℝ) (hS_ratio : hS / (q_par : ℝ) ≤ Z) (he_le_Z : (e_rem : ℝ) ≤ Z)
    (hnum_bd : |(r.num : ℝ)| ≤ hS * R * Z ^ 10)
    (hpar_bd : ((r.den * ∏ ℓ ∈ q_par.primeFactors.filter
      (fun ℓ => ¬((r.den : ZMod ℓ) * (a ℓ : ZMod ℓ) = (r.num : ZMod ℓ))), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10)
    (hal_p : (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)) :
    let qf := q_par * e_rem
    let al := fun (t : ℕ) => (r.den : ZMod t) * (a t : ZMod t) = (r.num : ZMod t)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
    (H : ℝ) ≤ R * Z ^ 11 ∧ Seff / (H : ℝ) ≤ Z ^ 12 ∧
    (Seff < w ^ Cs →
      (r.den : ℝ) ≤ w ^ Cs ∧ |(r.num : ℝ)| ≤ (Y : ℝ) * w ^ (Cs + 2) ∧
      ∀ ℓ ∈ (p * qf).primeFactors, Cs < log (ℓ : ℝ) / log w → al ℓ) := by
  dsimp only
  set qf := q_par * e_rem
  set al := fun (t : ℕ) => (r.den : ZMod t) * (a t : ZMod t) = (r.num : ZMod t)
  set qA := ∏ t ∈ qf.primeFactors.filter al, t
  set qB := ∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t
  set H := r.den * qB
  set hitN : ℤ := (r.den : ℤ) * (h : ℤ) - r.num
  set C0 : ℤ := hitN / (qA : ℤ)
  set Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
  have hRpos : 0 < R := by linarith only [hR1]
  have hZpos : 0 < Z := by linarith only [hZ2]
  have hqf_eq : qf = qA * qB := by
    have h1 := (Nat.prod_primeFactors_of_squarefree hqf).symm
    rw [h1]
    exact (Finset.prod_filter_mul_prod_filter_not qf.primeFactors al id).symm
  have hqA_pos : 0 < qA := Finset.prod_pos (fun t ht => (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).pos)
  have hqB_pos : 0 < qB := Finset.prod_pos (fun t ht => (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).pos)
  have hH_pos : 0 < H := Nat.mul_pos r.pos hqB_pos
  have hqA_dvd_hitN : (qA : ℤ) ∣ hitN := by
    have hd1 : ∀ t ∈ qf.primeFactors.filter al, (t : ℤ) ∣ hitN := by
      intro t ht
      obtain ⟨htf, htal⟩ := mem_filter.mp ht
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hclass : (h : ZMod t) = (a t : ZMod t) :=
        (ZMod.natCast_eq_natCast_iff h (a t) t).mpr (hh_mod t htf)
      simp only [hitN, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hclass, sub_eq_zero]
      exact htal
    have hnat : qA ∣ hitN.natAbs := by
      apply Finset.prod_primes_dvd
      · intro t ht; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).prime
      · intro t ht; exact Int.natCast_dvd.mp (hd1 t ht)
    exact Int.natCast_dvd.mpr hnat
  have hC0_eq : (qA : ℝ) * (C0 : ℝ) = (hitN : ℝ) := by
    have hZ : (qA : ℤ) * C0 = hitN := Int.mul_ediv_cancel' hqA_dvd_hitN
    exact_mod_cast hZ
  have hden_qf : (r.den : ℝ) * (qf : ℝ) = (qA : ℝ) * (H : ℝ) := by
    have hN : r.den * qf = qA * H := by
      calc r.den * qf = r.den * (qA * qB) := by rw [hqf_eq]
        _ = qA * (r.den * qB) := by ring
    exact_mod_cast hN
  have hqB_le : qB ≤ (∏ ℓ ∈ q_par.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) * e_rem := by
    have hpf_union : qf.primeFactors = q_par.primeFactors ∪ e_rem.primeFactors :=
      Nat.primeFactors_mul hq_par_pos.ne' he_pos.ne'
    have hdisj_pe : Disjoint q_par.primeFactors e_rem.primeFactors := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have hp_t := Nat.prime_of_mem_primeFactors ht1
      have hsq2 : t * t ∣ q_par * e_rem := mul_dvd_mul (Nat.dvd_of_mem_primeFactors ht1) (Nat.dvd_of_mem_primeFactors ht2)
      exact hp_t.not_isUnit (hqf t hsq2)
    have hsplit : qB = (∏ ℓ ∈ q_par.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) *
        (∏ ℓ ∈ e_rem.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) := by
      dsimp only [qB]
      rw [hpf_union, Finset.filter_union, Finset.prod_union (hdisj_pe.mono (filter_subset _ _) (filter_subset _ _))]
    have he_sq : Squarefree e_rem := hqf.squarefree_of_dvd (dvd_mul_left e_rem q_par)
    have he_part_le : (∏ ℓ ∈ e_rem.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ≤ e_rem := by
      have hdvd : (∏ ℓ ∈ e_rem.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ∣
          ∏ ℓ ∈ e_rem.primeFactors, ℓ := Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
      rw [Nat.prod_primeFactors_of_squarefree he_sq] at hdvd
      exact Nat.le_of_dvd he_pos hdvd
    rw [hsplit]
    exact Nat.mul_le_mul_left _ he_part_le
  have hH_le : (H : ℝ) ≤ R * Z ^ 11 := by
    have h1 : (H : ℝ) ≤ ((r.den * ∏ ℓ ∈ q_par.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ : ℕ) : ℝ) * (e_rem : ℝ) := by
      have hnat : H ≤ (r.den * ∏ ℓ ∈ q_par.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) * e_rem := by
        dsimp only [H]; rw [mul_assoc]; exact Nat.mul_le_mul_left r.den hqB_le
      exact_mod_cast hnat
    calc (H : ℝ) ≤ (R * Z ^ 10) * Z :=
          h1.trans (mul_le_mul hpar_bd he_le_Z (Nat.cast_nonneg _) (by positivity))
      _ = R * Z ^ 11 := by ring
  have hratio_le : Seff / (H : ℝ) ≤ Z ^ 12 := by
    have hHposR : (0 : ℝ) < H := by exact_mod_cast hH_pos
    have hqAposR : (0 : ℝ) < qA := by exact_mod_cast hqA_pos
    have hC0_ratio : |(C0 : ℝ)| / (R * (H : ℝ)) = |(hitN : ℝ)| / (R * (r.den : ℝ) * (qf : ℝ)) := by
      have hnum : |(hitN : ℝ)| = (qA : ℝ) * |(C0 : ℝ)| := by
        rw [← hC0_eq, abs_mul, abs_of_pos hqAposR]
      have hden : R * (r.den : ℝ) * (qf : ℝ) = (qA : ℝ) * (R * (H : ℝ)) := by
        linear_combination R * hden_qf
      rw [hnum, hden]
      exact (mul_div_mul_left _ _ hqAposR.ne').symm
    have hhit_le : |(hitN : ℝ)| ≤ (r.den : ℝ) * (qf : ℝ) + |(r.num : ℝ)| := by
      have hh : (h : ℝ) ≤ (qf : ℝ) := by exact_mod_cast hh2
      have htri := abs_sub ((r.den : ℝ) * (h : ℝ)) (r.num : ℝ)
      rw [abs_of_nonneg (by positivity : 0 ≤ (r.den : ℝ) * (h : ℝ))] at htri
      have hdh := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den)
      simpa only [hitN, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using htri.trans (add_le_add hdh le_rfl)
    have hqpar_le_qf : (q_par : ℝ) ≤ (qf : ℝ) := by
      have : q_par ≤ q_par * e_rem := Nat.le_mul_of_pos_right q_par he_pos
      exact_mod_cast this
    have hrden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hqpar_posR : (0 : ℝ) < q_par := by exact_mod_cast hq_par_pos
    have hnum_term : |(r.num : ℝ)| / (R * (r.den : ℝ) * (qf : ℝ)) ≤ Z ^ 11 := by
      have hden_le : R * (q_par : ℝ) ≤ R * (r.den : ℝ) * (qf : ℝ) := by
        have h1 : (q_par : ℝ) ≤ (r.den : ℝ) * (qf : ℝ) := by
          have := mul_le_mul hrden1 hqpar_le_qf hqpar_posR.le (by positivity)
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_left h1 hRpos.le
        linarith only [h2]
      calc |(r.num : ℝ)| / (R * (r.den : ℝ) * (qf : ℝ))
          ≤ |(r.num : ℝ)| / (R * (q_par : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hRpos hqpar_posR) hden_le
        _ ≤ (hS * R * Z ^ 10) / (R * (q_par : ℝ)) :=
            div_le_div_of_nonneg_right hnum_bd (by positivity)
        _ = (hS / (q_par : ℝ)) * Z ^ 10 := by field_simp
        _ ≤ Z * Z ^ 10 := mul_le_mul_of_nonneg_right hS_ratio (by positivity)
        _ = Z ^ 11 := by ring
    have hC0_bd : |(C0 : ℝ)| / (R * (H : ℝ)) ≤ Z ^ 12 := by
      have hqf_posR : (0 : ℝ) < qf := by exact_mod_cast Nat.mul_pos hq_par_pos he_pos
      have hrden_posR : (0 : ℝ) < r.den := by exact_mod_cast r.pos
      rw [hC0_ratio]
      calc |(hitN : ℝ)| / (R * (r.den : ℝ) * (qf : ℝ))
          ≤ ((r.den : ℝ) * (qf : ℝ) + |(r.num : ℝ)|) / (R * (r.den : ℝ) * (qf : ℝ)) :=
            div_le_div_of_nonneg_right hhit_le (by positivity)
        _ = 1 / R + |(r.num : ℝ)| / (R * (r.den : ℝ) * (qf : ℝ)) := by
            field_simp [hRpos.ne', hrden_posR.ne', hqf_posR.ne']
        _ ≤ 1 + Z ^ 11 := add_le_add (div_le_self (by norm_num) hR1) hnum_term
        _ ≤ Z ^ 12 := by
            have h1 : (1 : ℝ) ≤ Z ^ 11 := one_le_pow₀ (by linarith only [hZ2])
            calc 1 + Z ^ 11 ≤ 2 * Z ^ 11 := by linarith only [h1]
              _ ≤ Z * Z ^ 11 := mul_le_mul_of_nonneg_right hZ2 (by positivity)
              _ = Z ^ 12 := by ring
    rw [div_le_iff₀ hHposR]
    apply max_le
    · have hZ12 : (1 : ℝ) ≤ Z ^ 12 := one_le_pow₀ (by linarith only [hZ2])
      nlinarith only [hZ12, hHposR]
    · rw [div_le_iff₀ hRpos]
      have := (div_le_iff₀ (mul_pos hRpos hHposR)).mp hC0_bd
      linarith only [this]
  refine ⟨hH_le, hratio_le, ?_⟩
  intro hsoft
  have hsoft_le : Seff ≤ w ^ Cs := hsoft.le
  have hH_soft : (H : ℝ) ≤ w ^ Cs := (le_max_left _ _).trans hsoft_le
  have hC0_soft : |(C0 : ℝ)| ≤ R * w ^ Cs := by
    have := (div_le_iff₀ hRpos).mp ((le_max_right _ _).trans hsoft_le)
    linarith only [this]
  have hrden_le : (r.den : ℝ) ≤ w ^ Cs := by
    have : (r.den : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r.den hqB_pos
    exact this.trans hH_soft
  have hqB_le_soft : (qB : ℝ) ≤ w ^ Cs := by
    have : (qB : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left qB r.pos
    exact this.trans hH_soft
  have hrnum_le : |(r.num : ℝ)| ≤ (Y : ℝ) * w ^ (Cs + 2) := by
    have hqA_le_qf : (qA : ℝ) ≤ (qf : ℝ) := by
      have : qA ≤ qf := by rw [hqf_eq]; exact Nat.le_mul_of_pos_right qA hqB_pos
      exact_mod_cast this
    have hh_le_qf : (h : ℝ) ≤ (qf : ℝ) := by exact_mod_cast hh2
    have hA_eq : (r.num : ℝ) = (r.den : ℝ) * (h : ℝ) - (qA : ℝ) * (C0 : ℝ) := by
      have : (hitN : ℝ) = (r.den : ℝ) * (h : ℝ) - (r.num : ℝ) := by
        simp only [hitN, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linarith only [hC0_eq, this]
    have htri : |(r.num : ℝ)| ≤ (r.den : ℝ) * (qf : ℝ) + (qf : ℝ) * |(C0 : ℝ)| := by
      rw [hA_eq]
      calc |(r.den : ℝ) * (h : ℝ) - (qA : ℝ) * (C0 : ℝ)|
          ≤ |(r.den : ℝ) * (h : ℝ)| + |(qA : ℝ) * (C0 : ℝ)| := abs_sub _ _
        _ = (r.den : ℝ) * (h : ℝ) + (qA : ℝ) * |(C0 : ℝ)| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ (r.den : ℝ) * (qf : ℝ) + (qf : ℝ) * |(C0 : ℝ)| :=
            add_le_add (mul_le_mul_of_nonneg_left hh_le_qf (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right hqA_le_qf (abs_nonneg _))
    have hqf_le_Y : (qf : ℝ) ≤ (Y : ℝ) := by
      have : qf ≤ Y := (Nat.le_mul_of_pos_left qf hp_prime.pos).trans hY_le
      exact_mod_cast this
    have hRqf_le_Y : R * (qf : ℝ) ≤ (Y : ℝ) := by
      have hpqf : (p : ℝ) * (qf : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_le
      have h1 := mul_le_mul_of_nonneg_right hRp (Nat.cast_nonneg qf : (0 : ℝ) ≤ qf)
      linarith only [h1, hpqf]
    have hwpos : 0 < w := by linarith only [hw]
    have hwCs0 : 0 ≤ w ^ Cs := rpow_nonneg hwpos.le Cs
    have h1 : |(r.num : ℝ)| ≤ 2 * ((Y : ℝ) * w ^ Cs) := by
      have h2 : (r.den : ℝ) * (qf : ℝ) ≤ w ^ Cs * (Y : ℝ) :=
        mul_le_mul hrden_le hqf_le_Y (Nat.cast_nonneg _) hwCs0
      have h3 : (qf : ℝ) * |(C0 : ℝ)| ≤ (Y : ℝ) * w ^ Cs := by
        calc (qf : ℝ) * |(C0 : ℝ)| ≤ (qf : ℝ) * (R * w ^ Cs) :=
              mul_le_mul_of_nonneg_left hC0_soft (Nat.cast_nonneg _)
          _ = (R * (qf : ℝ)) * w ^ Cs := by ring
          _ ≤ (Y : ℝ) * w ^ Cs := mul_le_mul_of_nonneg_right hRqf_le_Y hwCs0
      linarith only [htri, h2, h3]
    have hw2 : (2 : ℝ) ≤ w ^ (2 : ℝ) := by rw [rpow_two]; nlinarith only [hw]
    calc |(r.num : ℝ)| ≤ 2 * ((Y : ℝ) * w ^ Cs) := h1
      _ ≤ w ^ (2 : ℝ) * ((Y : ℝ) * w ^ Cs) := mul_le_mul_of_nonneg_right hw2 (by positivity)
      _ = (Y : ℝ) * (w ^ Cs * w ^ (2 : ℝ)) := by ring
      _ = (Y : ℝ) * w ^ (Cs + 2) := by rw [← rpow_add hwpos]
  refine ⟨hrden_le, hrnum_le, ?_⟩
  intro ℓ hℓ hlarge
  have hlogw : 0 < log w := log_pos (by linarith only [hw])
  have hℓ_gt : w ^ Cs < (ℓ : ℝ) := by
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).pos
    have h1 : Cs * log w < log (ℓ : ℝ) := (lt_div_iff₀ hlogw).mp hlarge
    rw [rpow_def_of_pos (by linarith only [hw])]
    calc exp (log w * Cs) = exp (Cs * log w) := by ring_nf
      _ < exp (log (ℓ : ℝ)) := exp_lt_exp.mpr h1
      _ = (ℓ : ℝ) := exp_log hℓ_pos
  have hpf_mul : (p * qf).primeFactors = p.primeFactors ∪ qf.primeFactors :=
    Nat.primeFactors_mul hp_prime.ne_zero (Nat.mul_pos hq_par_pos he_pos).ne'
  rw [hpf_mul, mem_union, hp_prime.primeFactors, mem_singleton] at hℓ
  rcases hℓ with rfl | hℓ_qf
  · exact hal_p
  · by_contra hnot
    have hmem : ℓ ∈ qf.primeFactors.filter (fun t => ¬al t) := mem_filter.mpr ⟨hℓ_qf, hnot⟩
    have hdvd : ℓ ∣ qB := dvd_prod_of_mem _ hmem
    have hle : (ℓ : ℝ) ≤ (qB : ℝ) := by exact_mod_cast Nat.le_of_dvd hqB_pos hdvd
    linarith only [hℓ_gt, hle, hqB_le_soft]

private lemma singleton_box_mass_bound {M : ℕ} (J : Fin M → Finset ℕ)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) (i : Fin M) (hmi : m i = 1)
    (E : (Fin M → Finset ℕ) → Prop) (ρ : ℝ) (_hρ : 0 ≤ ρ)
    (hfibre : ∀ g ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (if b = i then 0 else m b)),
      (∑ p ∈ (J i).filter (fun p => E (Function.update g i {p})), (p : ℝ)⁻¹) ≤
        ρ * (∑ p ∈ J i, (p : ℝ)⁻¹)) :
    (∑ f ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b)).filter E,
      (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹) ≤
    ρ * (∑ f ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b)),
      (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹) := by
  let S := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b))
  let m' : Fin M → ℕ := fun b => if b = i then 0 else m b
  let S' := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m' b))
  let φ : ℕ × (Fin M → Finset ℕ) → (Fin M → Finset ℕ) := fun x => Function.update x.2 i {x.1}
  have hbij : S = (J i ×ˢ S').image φ := by
    ext f
    simp only [S, S', φ, mem_image, mem_product, Fintype.mem_piFinset, mem_powersetCard]
    constructor
    · intro hf
      obtain ⟨p, hfp⟩ := Finset.card_eq_one.mp ((hf i).2.trans hmi)
      have hp : p ∈ J i := (hf i).1 (by rw [hfp]; exact mem_singleton_self p)
      refine ⟨(p, Function.update f i ∅), ⟨hp, ?_⟩, ?_⟩
      · intro b
        by_cases hbi : b = i
        · subst hbi; simp [m']
        · simp [m', hbi, hf b]
      · funext b
        by_cases hbi : b = i
        · subst hbi; simp [hfp]
        · simp [hbi]
    · rintro ⟨⟨p, g⟩, ⟨hp, hg⟩, rfl⟩
      intro b
      by_cases hbi : b = i
      · subst hbi; simp [hmi, hp]
      · simpa [m', hbi] using hg b
  have hinj : Set.InjOn φ (((J i ×ˢ S' : Finset (ℕ × (Fin M → Finset ℕ))) : Set (ℕ × (Fin M → Finset ℕ)))) := by
    intro ⟨p1, g1⟩ h1 ⟨p2, g2⟩ h2 heq
    have h1' := Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp h1)).2
    have h2' := Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp h2)).2
    have hp_eq : p1 = p2 := by
      have h := congrFun heq i
      simp only [φ, Function.update_self] at h
      exact Finset.singleton_injective h
    have hg_eq : g1 = g2 := by
      funext b
      by_cases hbi : b = i
      · subst hbi
        have h10 : g1 b = ∅ := Finset.card_eq_zero.mp (by simpa [m'] using (mem_powersetCard.mp (h1' b)).2)
        have h20 : g2 b = ∅ := Finset.card_eq_zero.mp (by simpa [m'] using (mem_powersetCard.mp (h2' b)).2)
        rw [h10, h20]
      · have h := congrFun heq b
        simpa [φ, hbi] using h
    exact Prod.ext hp_eq hg_eq
  have hwt : ∀ p ∈ J i, ∀ g ∈ S',
      (∏ q ∈ Finset.univ.biUnion (φ (p, g)), (q : ℝ))⁻¹ =
        (p : ℝ)⁻¹ * (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹ := by
    intro p hp g hg
    have hg_sub : ∀ b, g b ⊆ J b := fun b =>
      (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) b)).1
    have hgi : g i = ∅ := Finset.card_eq_zero.mp (by simpa [m'] using (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) i)).2)
    have hφ_sub : ∀ b, φ (p, g) b ⊆ J b := by
      intro b
      by_cases hbi : b = i
      · subst hbi; simp [φ, Finset.singleton_subset_iff, hp]
      · simp [φ, hbi, hg_sub b]
    rw [Finset.prod_biUnion, Finset.prod_biUnion]
    · rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
      simp only [φ, Function.update_self, Finset.prod_singleton, hgi, Finset.prod_empty, inv_one, one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro b hb
      simp [Function.update_of_ne (mem_erase.mp hb).1]
    · intro a _ b _ hab; exact (hdisj hab).mono (hg_sub a) (hg_sub b)
    · intro a _ b _ hab; exact (hdisj hab).mono (hφ_sub a) (hφ_sub b)
  have hfilt : S.filter E = ((J i ×ˢ S').filter (fun x => E (φ x))).image φ := by
    rw [hbij, Finset.filter_image]
  rw [hfilt, Finset.sum_image (hinj.mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).1))]
  have hRHS_eq : (∑ f ∈ S, (∏ q ∈ Finset.univ.biUnion f, (q : ℝ))⁻¹) =
      (∑ g ∈ S', (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹) * (∑ p ∈ J i, (p : ℝ)⁻¹) := by
    rw [hbij, Finset.sum_image hinj, Finset.sum_product_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hwt p hp g hg, mul_comm]
  rw [hRHS_eq]
  have hLHS_eq : (∑ x ∈ (J i ×ˢ S').filter (fun x => E (φ x)),
      (∏ q ∈ Finset.univ.biUnion (φ x), (q : ℝ))⁻¹) =
      ∑ g ∈ S', (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹ *
        (∑ p ∈ (J i).filter (fun p => E (φ (p, g))), (p : ℝ)⁻¹) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hE : E (φ (p, g))
    · simp [hE, hwt p hp g hg, mul_comm]
    · simp [hE]
  rw [hLHS_eq]
  calc (∑ g ∈ S', (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹ *
        (∑ p ∈ (J i).filter (fun p => E (φ (p, g))), (p : ℝ)⁻¹))
      ≤ ∑ g ∈ S', (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹ * (ρ * ∑ p ∈ J i, (p : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro g hg
        apply mul_le_mul_of_nonneg_left (hfibre g hg)
        exact inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    _ = ρ * ((∑ g ∈ S', (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹) * ∑ p ∈ J i, (p : ℝ)⁻¹) := by
        rw [← Finset.sum_mul]; ring

private lemma pair_box_mass_bound {M : ℕ} (J : Fin M → Finset ℕ)
    (hprime : ∀ b, ∀ p ∈ J b, p.Prime)
    (hdisj : Pairwise (fun a b => Disjoint (J a) (J b)))
    (m : Fin M → ℕ) (i j : Fin M) (hji : j < i) (hmi : m i = 1) (hmj : m j = 1)
    (W : (ℕ × ℕ) × ℕ → Prop) (σ : ℝ) (_hσ : 0 ≤ σ)
    (m_par : Fin M → ℕ) (hm_par : m_par = fun b => if j < b ∧ b ≠ i then m b else 0)
    (hW_bd :
      let Q : Finset ℕ := (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m_par b)).image
        (fun f => ∏ b, ∏ p ∈ f b, p)
      (∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) ≤
        σ * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹)) :
    let E : (Fin M → Finset ℕ) → Prop := fun f =>
      ∃ p ∈ f i, ∃ u ∈ f j, W ((p, ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1), u)
    (∑ f ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b)).filter E,
      (∏ q ∈ Finset.univ.biUnion f, (q : ℝ))⁻¹) ≤
    σ * (∑ f ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b)),
      (∏ q ∈ Finset.univ.biUnion f, (q : ℝ))⁻¹) := by
  dsimp only at hW_bd ⊢
  let S := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b))
  let S_par := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m_par b))
  let Q : Finset ℕ := S_par.image (fun f => ∏ b, ∏ p ∈ f b, p)
  let m_bel : Fin M → ℕ := fun b => if b < j then m b else 0
  let S_bel := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m_bel b))
  let E : (Fin M → Finset ℕ) → Prop := fun f =>
    ∃ p ∈ f i, ∃ u ∈ f j, W ((p, ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1), u)
  let combine : (((ℕ × (Fin M → Finset ℕ)) × ℕ) × (Fin M → Finset ℕ)) → (Fin M → Finset ℕ) :=
    fun x b =>
      if b = i then {x.1.1.1}
      else if b = j then {x.1.2}
      else if j < b then x.1.1.2 b
      else x.2 b
  have hcombine_mem : ∀ x ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel), combine x ∈ S := by
    intro ⟨⟨⟨p, gpar⟩, u⟩, gbel⟩ hx
    have hp := (mem_product.mp (mem_product.mp (mem_product.mp hx).1).1).1
    have hpar := Fintype.mem_piFinset.mp (mem_product.mp (mem_product.mp (mem_product.mp hx).1).1).2
    have hu := (mem_product.mp (mem_product.mp hx).1).2
    have hbel := Fintype.mem_piFinset.mp (mem_product.mp hx).2
    rw [Fintype.mem_piFinset]; intro b
    by_cases hbi : b = i
    · subst hbi; simp [combine, hmi, hp]
    · by_cases hbj : b = j
      · subst hbj; simp [combine, hbi, hmj, hu]
      · by_cases hjb : j < b
        · simpa [combine, hbi, hbj, hjb, hm_par] using hpar b
        · have hbj_lt : b < j := lt_of_le_of_ne (not_lt.mp hjb) hbj
          simpa [combine, hbi, hbj, hjb, m_bel, hbj_lt] using hbel b
  have hcombine_surj : ∀ f ∈ S, ∃ x ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel), combine x = f := by
    intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    obtain ⟨p, hfi⟩ := Finset.card_eq_one.mp ((mem_powersetCard.mp (hf' i)).2.trans hmi)
    obtain ⟨u, hfj⟩ := Finset.card_eq_one.mp ((mem_powersetCard.mp (hf' j)).2.trans hmj)
    have hp : p ∈ J i := (mem_powersetCard.mp (hf' i)).1 (by rw [hfi]; exact mem_singleton_self p)
    have hu : u ∈ J j := (mem_powersetCard.mp (hf' j)).1 (by rw [hfj]; exact mem_singleton_self u)
    let gpar : Fin M → Finset ℕ := fun b => if j < b ∧ b ≠ i then f b else ∅
    let gbel : Fin M → Finset ℕ := fun b => if b < j then f b else ∅
    refine ⟨(((p, gpar), u), gbel), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp, ?_⟩, hu⟩, ?_⟩
      · rw [Fintype.mem_piFinset]; intro b
        by_cases h : j < b ∧ b ≠ i
        · simpa [gpar, hm_par, h] using hf' b
        · simp [gpar, hm_par, h]
      · rw [Fintype.mem_piFinset]; intro b
        by_cases h : b < j
        · simpa [gbel, m_bel, h] using hf' b
        · simp [gbel, m_bel, h]
    · funext b
      by_cases hbi : b = i
      · subst hbi; simp [combine, hfi]
      · by_cases hbj : b = j
        · subst hbj; simp [combine, hbi, hfj]
        · by_cases hjb : j < b
          · simp [combine, hbi, hbj, hjb, gpar]
          · have hbj_lt : b < j := lt_of_le_of_ne (not_lt.mp hjb) hbj
            simp [combine, hbi, hbj, hjb, gbel, hbj_lt]
  have hcombine_inj : Set.InjOn combine ((((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel : Finset _) : Set _) := by
    intro ⟨⟨⟨p1, gpar1⟩, u1⟩, gbel1⟩ h1 ⟨⟨⟨p2, gpar2⟩, u2⟩, gbel2⟩ h2 heq
    have h1m := mem_coe.mp h1
    have h2m := mem_coe.mp h2
    have hpar1 := Fintype.mem_piFinset.mp (mem_product.mp (mem_product.mp (mem_product.mp h1m).1).1).2
    have hpar2 := Fintype.mem_piFinset.mp (mem_product.mp (mem_product.mp (mem_product.mp h2m).1).1).2
    have hbel1 := Fintype.mem_piFinset.mp (mem_product.mp h1m).2
    have hbel2 := Fintype.mem_piFinset.mp (mem_product.mp h2m).2
    have hp : p1 = p2 := by
      have h := congrFun heq i; simp only [combine, ↓reduceIte] at h
      exact Finset.singleton_injective h
    have hu : u1 = u2 := by
      have h := congrFun heq j; simp only [combine, ne_of_lt hji, ↓reduceIte] at h
      exact Finset.singleton_injective h
    have hgpar : gpar1 = gpar2 := by
      funext b
      by_cases h : j < b ∧ b ≠ i
      · have hbj : b ≠ j := ne_of_gt h.1
        have he := congrFun heq b
        simpa [combine, h.2, hbj, h.1] using he
      · have h10 : gpar1 b = ∅ := Finset.card_eq_zero.mp (by simpa [hm_par, h] using (mem_powersetCard.mp (hpar1 b)).2)
        have h20 : gpar2 b = ∅ := Finset.card_eq_zero.mp (by simpa [hm_par, h] using (mem_powersetCard.mp (hpar2 b)).2)
        rw [h10, h20]
    have hgbel : gbel1 = gbel2 := by
      funext b
      by_cases h : b < j
      · have hbi : b ≠ i := ne_of_lt (h.trans hji)
        have hbj : b ≠ j := ne_of_lt h
        have hjb : ¬(j < b) := not_lt_of_gt h
        have he := congrFun heq b
        simpa [combine, hbi, hbj, hjb] using he
      · have h10 : gbel1 b = ∅ := Finset.card_eq_zero.mp (by simpa [m_bel, h] using (mem_powersetCard.mp (hbel1 b)).2)
        have h20 : gbel2 b = ∅ := Finset.card_eq_zero.mp (by simpa [m_bel, h] using (mem_powersetCard.mp (hbel2 b)).2)
        rw [h10, h20]
    subst hp; subst hu; subst hgpar; subst hgbel; rfl
  have hS_eq : S = ((((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel)).image combine := by
    ext f; simp only [mem_image]
    exact ⟨hcombine_surj f, fun ⟨x, hx, h⟩ => h ▸ hcombine_mem x hx⟩
  have hE_iff : ∀ x ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel),
      E (combine x) ↔ W ((x.1.1.1, ∏ b : Fin M, ∏ q ∈ x.1.1.2 b, q), x.1.2) := by
    intro ⟨⟨⟨p, gpar⟩, u⟩, gbel⟩ hx
    have hpar := Fintype.mem_piFinset.mp (mem_product.mp (mem_product.mp (mem_product.mp hx).1).1).2
    have hprod : (∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ combine (((p, gpar), u), gbel) b, q else 1) =
        ∏ b : Fin M, ∏ q ∈ gpar b, q := by
      apply Finset.prod_congr rfl; intro b _
      by_cases h : j < b ∧ b ≠ i
      · have hbj : b ≠ j := ne_of_gt h.1
        simp [combine, h, hbj]
      · have h0 : gpar b = ∅ := Finset.card_eq_zero.mp (by simpa [hm_par, h] using (mem_powersetCard.mp (hpar b)).2)
        simp [h, h0]
    simp only [E, combine, ↓reduceIte, ne_of_lt hji, mem_singleton, exists_eq_left]
    rw [hprod]
  have hwt : ∀ x ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel),
      (∏ q ∈ Finset.univ.biUnion (combine x), (q : ℝ))⁻¹ =
        ((x.1.1.1 : ℝ) * (∏ b : Fin M, ∏ q ∈ x.1.1.2 b, q : ℕ) * x.1.2)⁻¹ *
        (∏ q ∈ Finset.univ.biUnion x.2, (q : ℝ))⁻¹ := by
    intro ⟨⟨⟨p, gpar⟩, u⟩, gbel⟩ hx
    have hcomb_mem := hcombine_mem _ hx
    have hcomb_sub : ∀ b, combine (((p, gpar), u), gbel) b ⊆ J b := fun b =>
      (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hcomb_mem) b)).1
    have hpar := Fintype.mem_piFinset.mp (mem_product.mp (mem_product.mp (mem_product.mp hx).1).1).2
    have hbel := Fintype.mem_piFinset.mp (mem_product.mp hx).2
    have hbel_sub : ∀ b, gbel b ⊆ J b := fun b => (mem_powersetCard.mp (hbel b)).1
    rw [Finset.prod_biUnion (fun a _ b _ hab => (hdisj hab).mono (hcomb_sub a) (hcomb_sub b)),
        Finset.prod_biUnion (fun a _ b _ hab => (hdisj hab).mono (hbel_sub a) (hbel_sub b))]
    have hprod_split : (∏ b : Fin M, ∏ q ∈ combine (((p, gpar), u), gbel) b, (q : ℝ)) =
        ((p : ℝ) * (∏ b : Fin M, ∏ q ∈ gpar b, (q : ℝ)) * (u : ℝ)) *
        (∏ b : Fin M, ∏ q ∈ gbel b, (q : ℝ)) := by
      have h1 : (∏ b : Fin M, ∏ q ∈ combine (((p, gpar), u), gbel) b, (q : ℝ)) =
          (∏ b : Fin M, if b = i then (p : ℝ) else 1) *
          (∏ b : Fin M, if b = j then (u : ℝ) else 1) *
          (∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ gpar b, (q : ℝ) else 1) *
          (∏ b : Fin M, if b < j then ∏ q ∈ gbel b, (q : ℝ) else 1) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro b _
        by_cases hbi : b = i
        · subst hbi; simp [combine, ne_of_gt hji, not_lt_of_gt hji]
        · by_cases hbj : b = j
          · subst hbj; simp [combine, hbi]
          · by_cases hjb : j < b
            · simp [combine, hbi, hbj, hjb, not_lt_of_gt hjb]
            · have hlt : b < j := lt_of_le_of_ne (not_lt.mp hjb) hbj
              simp [combine, hbi, hbj, hjb, hlt]
      have hp_f : (∏ b : Fin M, if b = i then (p : ℝ) else 1) = (p : ℝ) := by simp
      have hu_f : (∏ b : Fin M, if b = j then (u : ℝ) else 1) = (u : ℝ) := by simp
      have hpar_f : (∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ gpar b, (q : ℝ) else 1) =
          ∏ b : Fin M, ∏ q ∈ gpar b, (q : ℝ) := by
        apply Finset.prod_congr rfl; intro b _
        by_cases h : j < b ∧ b ≠ i
        · simp [h]
        · have h0 : gpar b = ∅ := Finset.card_eq_zero.mp (by simpa [hm_par, h] using (mem_powersetCard.mp (hpar b)).2)
          simp [h, h0]
      have hbel_f : (∏ b : Fin M, if b < j then ∏ q ∈ gbel b, (q : ℝ) else 1) =
          ∏ b : Fin M, ∏ q ∈ gbel b, (q : ℝ) := by
        apply Finset.prod_congr rfl; intro b _
        by_cases h : b < j
        · simp [h]
        · have h0 : gbel b = ∅ := Finset.card_eq_zero.mp (by simpa [m_bel, h] using (mem_powersetCard.mp (hbel b)).2)
          simp [h, h0]
      rw [h1, hp_f, hu_f, hpar_f, hbel_f]; ring
    rw [hprod_split, mul_inv]
    push_cast; rfl
  have hmap_Q_sum : (∑ t ∈ ((J i ×ˢ S_par) ×ˢ J j).filter
      (fun t => W ((t.1.1, ∏ b : Fin M, ∏ q ∈ t.1.2 b, q), t.2)),
      ((t.1.1 : ℝ) * (∏ b : Fin M, ∏ q ∈ t.1.2 b, q : ℕ) * t.2)⁻¹) =
      ∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹ := by
    let ψ : (ℕ × (Fin M → Finset ℕ)) × ℕ → (ℕ × ℕ) × ℕ :=
      fun t => ((t.1.1, ∏ b : Fin M, ∏ q ∈ t.1.2 b, q), t.2)
    have hψ_inj : Set.InjOn ψ ((((J i ×ˢ S_par) ×ˢ J j) : Finset _) : Set _) := by
      intro ⟨⟨p1, g1⟩, u1⟩ h1 ⟨⟨p2, g2⟩, u2⟩ h2 heq
      have hg1 := (mem_product.mp (mem_product.mp (mem_coe.mp h1)).1).2
      have hg2 := (mem_product.mp (mem_product.mp (mem_coe.mp h2)).1).2
      have hp : p1 = p2 := congrArg (fun z => z.1.1) heq
      have hu : u1 = u2 := congrArg (fun z => z.2) heq
      have hq : (∏ b : Fin M, ∏ q ∈ g1 b, q) = (∏ b : Fin M, ∏ q ∈ g2 b, q) :=
        congrArg (fun z => z.1.2) heq
      have hg : g1 = g2 := cofactor_prod_inj J hprime hdisj m_par (mem_coe.mpr hg1) (mem_coe.mpr hg2) hq
      subst hp; subst hu; subst hg; rfl
    have him : ((J i ×ˢ Q) ×ˢ J j).filter W =
        (((J i ×ˢ S_par) ×ˢ J j).filter (fun t => W (ψ t))).image ψ := by
      ext ⟨⟨p, q⟩, u⟩
      simp only [mem_filter, mem_product, mem_image, Q, ψ]
      constructor
      · rintro ⟨⟨⟨hp, ⟨g, hg, rfl⟩⟩, hu⟩, hW⟩
        exact ⟨((p, g), u), ⟨⟨⟨hp, hg⟩, hu⟩, hW⟩, rfl⟩
      · rintro ⟨⟨⟨p', g⟩, u'⟩, ⟨⟨⟨hp, hg⟩, hu⟩, hW⟩, heq⟩
        have h1 : p' = p := congrArg (fun z => z.1.1) heq
        have h2 : (∏ b : Fin M, ∏ r ∈ g b, r) = q := congrArg (fun z => z.1.2) heq
        have h3 : u' = u := congrArg (fun z => z.2) heq
        subst h1; subst h3
        exact ⟨⟨⟨hp, ⟨g, hg, h2⟩⟩, hu⟩, by rwa [← h2]⟩
    rw [him, Finset.sum_image (hψ_inj.mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).1))]
  have hLHS : (∑ f ∈ S.filter E, (∏ q ∈ Finset.univ.biUnion f, (q : ℝ))⁻¹) =
      (∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) *
      (∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹) := by
    rw [hS_eq, Finset.filter_image, Finset.sum_image (hcombine_inj.mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).1))]
    rw [← hmap_Q_sum, Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro t ht
    by_cases hWt : W ((t.1.1, ∏ b : Fin M, ∏ q ∈ t.1.2 b, q), t.2)
    · rw [if_pos hWt, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g hg
      have htg : (t, g) ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel) := mem_product.mpr ⟨ht, hg⟩
      rw [if_pos ((hE_iff (t, g) htg).mpr hWt)]
      exact hwt (t, g) htg
    · rw [if_neg hWt]
      apply Finset.sum_eq_zero; intro g hg
      have htg : (t, g) ∈ (((J i ×ˢ S_par) ×ˢ J j) ×ˢ S_bel) := mem_product.mpr ⟨ht, hg⟩
      rw [if_neg (fun h => hWt ((hE_iff (t, g) htg).mp h))]
  have hRHS : (∑ f ∈ S, (∏ q ∈ Finset.univ.biUnion f, (q : ℝ))⁻¹) =
      (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹) *
      (∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹) := by
    rw [piFinset_prod_inv_sum J hdisj m, piFinset_cofactor_harmonic J hprime hdisj m_par,
        piFinset_prod_inv_sum J hdisj m_bel]
    have hsplit : (∏ b : Fin M, ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹) =
        (∏ b : Fin M, if b = i then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) *
        (∏ b : Fin M, if j < b ∧ b ≠ i then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) *
        (∏ b : Fin M, if b = j then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) *
        (∏ b : Fin M, if b < j then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro b _
      by_cases hbi : b = i
      · subst hbi; simp [ne_of_gt hji, not_lt_of_gt hji]
      · by_cases hbj : b = j
        · subst hbj; simp [hbi]
        · by_cases hjb : j < b
          · simp [hbi, hbj, hjb, not_lt_of_gt hjb]
          · have hlt : b < j := lt_of_le_of_ne (not_lt.mp hjb) hbj
            simp [hbi, hbj, hjb, hlt]
    rw [hsplit]
    have h1 : (∏ b : Fin M, if b = i then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) =
        ∑ p ∈ J i, (p : ℝ)⁻¹ := by simp [hmi, powersetCard_one_inv_sum]
    have h2 : (∏ b : Fin M, if j < b ∧ b ≠ i then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) =
        ∏ b : Fin M, ∑ s ∈ (J b).powersetCard (m_par b), (∏ p ∈ s, (p : ℝ))⁻¹ := by
      apply Finset.prod_congr rfl; intro b _
      by_cases h : j < b ∧ b ≠ i <;> simp [hm_par, h]
    have h3 : (∏ b : Fin M, if b = j then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) =
        ∑ u ∈ J j, (u : ℝ)⁻¹ := by simp [hmj, powersetCard_one_inv_sum]
    have h4 : (∏ b : Fin M, if b < j then ∑ s ∈ (J b).powersetCard (m b), (∏ p ∈ s, (p : ℝ))⁻¹ else 1) =
        ∏ b : Fin M, ∑ s ∈ (J b).powersetCard (m_bel b), (∏ p ∈ s, (p : ℝ))⁻¹ := by
      apply Finset.prod_congr rfl; intro b _
      by_cases h : b < j <;> simp [m_bel, h]
    rw [h1, h2, h3, h4]
  rw [hLHS, hRHS]
  have hbel_nn : 0 ≤ ∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹ :=
    Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
  calc (∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) *
        (∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹)
      ≤ (σ * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹)) *
        (∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hW_bd hbel_nn
    _ = σ * ((∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹) *
        (∑ g ∈ S_bel, (∏ q ∈ Finset.univ.biUnion g, (q : ℝ))⁻¹)) := by ring

private lemma prod_le_prod_of_subset_of_one_le_real {α : Type*} {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ t, a ∉ s → 1 ≤ f a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ t, f a := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ a ∈ t \ s, f a :=
    Finset.one_le_prod (fun a ha => hf1 a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2)
  have h0 : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg hf0
  nlinarith

-- Standalone telescoping lemma extracting a witnessing bad edge in a candidate bin j ∈ Jcand!
private lemma reg_telescoping_edge {M Y : ℕ} {w z δl k Kstar ε c x : ℝ}
    (hw1 : 1 < w) (hwz : w < z) (hYpos : 0 < Y) (hδl : 0 < δl) (hε : 0 < ε)
    (hKs_k : k + 11 ≤ Kstar) (hKs0 : 0 ≤ Kstar) (hYz_gt : 2 * Kstar + 5 < log ((Y : ℝ) / z) / log w)
    (hcx : 800 * c * x ≤ 1) (_hc : 1 ≤ c) (_hx : 0 < x)
    (Qs P : Finset ℕ) (lab : ℕ → ℕ) (J : Fin M → Finset ℕ) (m : Fin M → ℕ)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (hJ_iff : ∀ b : Fin M, ∀ p, p ∈ J b ↔ p ∈ P ∧ lab p = b.1)
    (hP_lt : ∀ p ∈ P, lab p < M)
    (hJ_disj : Pairwise (fun a b : Fin M => Disjoint (J a) (J b)))
    (hJ_bds : ∀ b : Fin M, ∀ p ∈ J b, w * exp ((b.1 : ℝ) * δl) < (p : ℝ) ∧
      (p : ℝ) ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl))
    (hbox_cx : ((∑ b : Fin M, m b : ℕ) : ℝ) * δl ≤ 2 * c * x * log w)
    (i : Fin M) (hmi : m i = 1) (hwK_lt_lo_i : w ^ (2 * Kstar + 3) < w * exp ((i.1 : ℝ) * δl))
    (a : ℕ → ℕ) (μ : ℝ) (hμ_pos : 0 < μ)
    (hSmall_K : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, w < (p : ℝ)) →
      Kstar ≤ log ((Y : ℝ) / (d : ℝ)) / log w →
      |(((Icc 1 Y).filter fun n => (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧
        ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card : ℝ) / (μ / (d : ℝ)) - 1| ≤ ε / 2)
    (f0 f : Fin M → Finset ℕ)
    (hf0 : f0 ∈ Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b))
    (hf : f ∈ Fintype.piFinset fun b : Fin M => (J b).powersetCard (m b))
    (hu_gap_pos : 0 < log ((Y : ℝ) / ∏ p ∈ Finset.univ.biUnion f, (p : ℝ)) / log w)
    (hu_g_le : log ((Y : ℝ) / ∏ p ∈ Finset.univ.biUnion f, (p : ℝ)) / log w + 2 - 1 / 100 ≤ k)
    (hu_T : ∀ p ∈ Finset.univ.biUnion f, Even ((Finset.univ.biUnion f).filter (p ≤ ·)).card →
      max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) ≤
        log ((Y : ℝ) / ∏ q ∈ (Finset.univ.biUnion f).filter (p ≤ ·), (q : ℝ)) / log w + 2 - 1 / 100)
    (hu_sing : ∀ p ∈ Finset.univ.biUnion f,
      log (p : ℝ) / log w ≤ 2 * Kstar + 5 →
      log ((Y : ℝ) / ∏ q ∈ (Finset.univ.biUnion f).filter (p < ·), (q : ℝ)) / log w + 2 - 1 / 100 ≤ 2 * Kstar + 7 →
      ((Finset.univ.biUnion f).filter (fun q => lab q = lab p)).card = 1)
    (hu_err : ε < |(((Icc 1 Y).filter fun n =>
      (∀ p ∈ Finset.univ.biUnion f, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card : ℝ) /
      (μ / ∏ p ∈ Finset.univ.biUnion f, (p : ℝ)) - 1|) :
    let u0 := Finset.univ.biUnion f0
    let Hsteps := ⌈2 * Kstar + 10⌉₊
    let δ_edge := ε / (2 * (Hsteps : ℝ))
    let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
      (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
    ∃ j : Fin M,
      m j = 1 ∧ w * exp ((j.1 : ℝ) * δl) ≤ w ^ (2 * Kstar + 3) ∧
      log ((Y : ℝ) / ∏ q ∈ u0.filter (fun q => j.1 < lab q), (q : ℝ)) / log w ≤ 2 * Kstar + 4 ∧
      j < i ∧
      ∃ pi ∈ f i, ∃ pj ∈ f j,
        let q_par := ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1
        log ((Y : ℝ) / ((pi : ℝ) * q_par)) / log w ≤ 2 * Kstar + 5 ∧
        δ_edge * (μ / ((pi : ℝ) * q_par * pj)) <
          |(cnt (pi * q_par * pj) : ℝ) - (cnt (pi * q_par) : ℝ) / pj| := by
  dsimp only
  set u := Finset.univ.biUnion f
  set u0 := Finset.univ.biUnion f0
  set D := fun s : Finset ℕ => ∏ p ∈ s, (p : ℝ)
  set g := fun s : Finset ℕ => log ((Y : ℝ) / D s) / log w + 2 - 1 / 100
  set e := fun p : ℕ => log (p : ℝ) / log w
  set Hsteps := ⌈2 * Kstar + 10⌉₊
  set δ_edge := ε / (2 * (Hsteps : ℝ))
  set cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
  have hw0_pos : 0 < w := by linarith only [hw1]
  have hz_pos : 0 < z := by linarith only [hw1, hwz]
  have hlogw_pos : 0 < log w := log_pos hw1
  have hYposR : (0 : ℝ) < Y := by exact_mod_cast hYpos
  have hf_sub : ∀ b, f b ⊆ J b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).1
  have hf_card : ∀ b, (f b).card = m b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).2
  have hf0_sub : ∀ b, f0 b ⊆ J b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) b)).1
  have huP : u ⊆ P := by
    intro p hp; obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp; exact ((hJ_iff b p).mp (hf_sub b hpb)).1
  have hu0P : u0 ⊆ P := by
    intro p hp; obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp; exact ((hJ_iff b p).mp (hf0_sub b hpb)).1
  let l := u.sort (· ≥ ·)
  have hl_nodup : l.Nodup := u.sort_nodup (· ≥ ·)
  have hl_len : l.length = u.card := Finset.length_sort _
  have hl_mem : ∀ q, q ∈ l ↔ q ∈ u := fun q => Finset.mem_sort _
  have hl_strict : ∀ a b, (ha : a < l.length) → (hb : b < l.length) → a < b → l[b] < l[a] := by
    intro idx1 idx2 h1 h2 hlt
    have hge := List.pairwise_iff_getElem.mp (Finset.pairwise_sort u (· ≥ ·)) idx1 idx2 h1 h2 hlt
    have hne := List.pairwise_iff_getElem.mp hl_nodup idx1 idx2 h1 h2 hlt
    exact lt_of_le_of_ne hge (Ne.symm hne)
  let pre : ℕ → Finset ℕ := fun s => (l.take s).toFinset
  have hpre_sub : ∀ s, pre s ⊆ u := fun s q hq =>
    (hl_mem q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))
  have hpre_card : ∀ s, s ≤ l.length → (pre s).card = s := by
    intro s hs; rw [List.toFinset_card_of_nodup hl_nodup.take, List.length_take, Nat.min_eq_left hs]
  have hpre_full : pre l.length = u := by ext q; simp [pre, hl_mem]
  have hpre_step : ∀ s, (hs : s < l.length) → pre (s + 1) = insert l[s] (pre s) ∧ l[s] ∉ pre s := by
    intro s hs
    have htake : l.take (s + 1) = l.take s ++ [l[s]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some]
    have hnot : l[s] ∉ l.take s := by
      intro hmem
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      have hidx_s : idx < s := by rw [List.length_take] at hidx; omega
      have heq2 : l[idx] = l[s] := by rwa [List.getElem_take] at heq
      exact ne_of_gt (hl_strict idx s (hidx_s.trans hs) hs hidx_s) heq2
    refine ⟨?_, by simpa [pre] using hnot⟩
    ext q
    simp only [pre, htake, List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert]
    tauto
  have hpre_filter_ge : ∀ s, (hs : s < l.length) → pre (s + 1) = u.filter (l[s] ≤ ·) := by
    intro s hs; ext q; simp only [pre, List.mem_toFinset, mem_filter]
    constructor
    · intro hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx_le : idx ≤ s := by rw [List.length_take] at hidx; omega
      have hidx_len : idx < l.length := by omega
      rw [List.getElem_take]
      refine ⟨(hl_mem _).mp (List.getElem_mem hidx_len), ?_⟩
      rcases eq_or_lt_of_le hidx_le with rfl | hlt
      · exact le_rfl
      · exact (hl_strict idx s hidx_len hs hlt).le
    · rintro ⟨hqu, hle⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hl_mem q).mpr hqu)
      have hidx_le : idx ≤ s := by
        by_contra hgt; exact not_lt.mpr hle (hl_strict s idx hs hidx (by omega))
      have hlt_take : idx < (l.take (s + 1)).length := by rw [List.length_take]; omega
      have hget : (l.take (s + 1))[idx] = l[idx] := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hlt_take
  have hpre_filter_gt : ∀ s, (hs : s < l.length) → pre s = u.filter (l[s] < ·) := by
    intro s hs; ext q; simp only [pre, List.mem_toFinset, mem_filter]
    constructor
    · intro hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx_lt : idx < s := by rw [List.length_take] at hidx; omega
      rw [List.getElem_take]
      exact ⟨(hl_mem _).mp (List.getElem_mem (hidx_lt.trans hs)), hl_strict idx s (hidx_lt.trans hs) hs hidx_lt⟩
    · rintro ⟨hqu, hlt⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hl_mem q).mpr hqu)
      have hidx_lt : idx < s := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hl_strict s idx hs hidx hgt)
      have hlt_take : idx < (l.take s).length := by rw [List.length_take]; omega
      have hget : (l.take s)[idx] = l[idx] := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hlt_take
  have hl_pos : 0 < l.length := by
    rw [hl_len]; exact Finset.card_pos.mpr (by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hf_card i, hmi]; norm_num : 0 < (f i).card)
      exact ⟨p, mem_biUnion.mpr ⟨i, mem_univ i, hp⟩⟩)
  let highSet := (Finset.range l.length).filter (fun s => Kstar ≤ log ((Y : ℝ) / D (pre s)) / log w)
  have h0_high : 0 ∈ highSet := by
    refine mem_filter.mpr ⟨mem_range.mpr hl_pos, ?_⟩
    have hD0 : D (pre 0) = 1 := by simp [pre, D]
    rw [hD0, div_one]
    have h1 : log ((Y : ℝ) / z) / log w ≤ log (Y : ℝ) / log w :=
      div_le_div_of_nonneg_right (log_le_log (div_pos hYposR hz_pos)
        (div_le_self hYposR.le (by linarith only [hw1, hwz]))) hlogw_pos.le
    linarith only [hYz_gt, h1, hKs0]
  let m0 := highSet.max' ⟨0, h0_high⟩
  have hm0_mem := mem_filter.mp (Finset.max'_mem highSet ⟨0, h0_high⟩)
  have hm0_lt : m0 < l.length := mem_range.mp hm0_mem.1
  have hm0_high : Kstar ≤ log ((Y : ℝ) / D (pre m0)) / log w := hm0_mem.2
  have hm0_next_lt : log ((Y : ℝ) / D (pre (m0 + 1))) / log w < Kstar := by
    by_cases hlast : m0 + 1 = l.length
    · rw [hlast, hpre_full]; dsimp only [D]; linarith only [hu_g_le, hKs_k]
    · have hlt : m0 + 1 < l.length := by omega
      by_contra hge
      have hle := Finset.le_max' highSet (m0 + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, not_lt.mp hge⟩)
      omega
  have hm0_ge1 : 1 ≤ m0 := by
    by_contra h0
    have hm0_eq0 : m0 = 0 := by omega
    have hpre1 : pre 1 = {l[0]} := by simpa [pre] using (hpre_step 0 hl_pos).1
    rw [hm0_eq0, zero_add, hpre1] at hm0_next_lt
    have hl0_P := hP_prop l[0] (huP ((hl_mem _).mp (List.getElem_mem hl_pos)))
    have hl0_pos : (0 : ℝ) < l[0] := by linarith only [hw1, hl0_P.2.1]
    have hD1 : D {l[0]} = (l[0] : ℝ) := by simp [D]
    rw [hD1] at hm0_next_lt
    have hle : log ((Y : ℝ) / z) / log w ≤ log ((Y : ℝ) / (l[0] : ℝ)) / log w :=
      div_le_div_of_nonneg_right (log_le_log (div_pos hYposR hz_pos)
        (div_le_div_of_nonneg_left hYposR.le hl0_pos hl0_P.2.2)) hlogw_pos.le
    linarith only [hYz_gt, hle, hm0_next_lt, hKs0]
  have hgm0_lt : g (pre m0) < 2 * Kstar + 4 := by
    have hstep := hpre_step m0 hm0_lt
    have hDm0_pos : 0 < D (pre m0) := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (hpre_sub m0 hq))).2.1])
    have hlm0_pos : (0 : ℝ) < l[m0] := by linarith [(hP_prop l[m0] (huP ((hl_mem _).mp (List.getElem_mem hm0_lt)))).2.1]
    have hDnext : D (pre (m0 + 1)) = D (pre m0) * (l[m0] : ℝ) := by
      dsimp only [D]; rw [hstep.1, Finset.prod_insert hstep.2, mul_comm]
    have hg_rel : g (pre (m0 + 1)) = g (pre m0) - e l[m0] := by
      dsimp only [g, e]
      rw [hDnext, div_mul_eq_div_div, log_div (div_pos hYposR hDm0_pos).ne' hlm0_pos.ne', sub_div]
      ring
    have hg_next_lt : g (pre (m0 + 1)) < Kstar + 2 := by dsimp only [g]; linarith only [hm0_next_lt]
    by_cases hev_next : Even (m0 + 1)
    · have hcard_next : Even (u.filter (l[m0] ≤ ·)).card := by
        rw [← hpre_filter_ge m0 hm0_lt, hpre_card (m0 + 1) (by omega)]; exact hev_next
      have hT := hu_T l[m0] ((hl_mem _).mp (List.getElem_mem hm0_lt)) hcard_next
      rw [← hpre_filter_ge m0 hm0_lt] at hT
      have h2e : 2 * e l[m0] ≤ g (pre (m0 + 1)) := (le_max_left _ _).trans hT
      linarith only [hg_rel, hg_next_lt, h2e, hKs0]
    · have hev_m0 : Even m0 := by
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev_next; exact ⟨r, by omega⟩
      have hm0_sub_lt : m0 - 1 < l.length := by omega
      have hpre_m0_eq : pre m0 = u.filter (l[m0 - 1] ≤ ·) := by
        have := hpre_filter_ge (m0 - 1) hm0_sub_lt
        rwa [Nat.sub_add_cancel hm0_ge1] at this
      have hcard_m0 : Even (u.filter (l[m0 - 1] ≤ ·)).card := by
        rw [← hpre_m0_eq, hpre_card m0 hm0_lt.le]; exact hev_m0
      have hT := hu_T l[m0 - 1] ((hl_mem _).mp (List.getElem_mem hm0_sub_lt)) hcard_m0
      rw [← hpre_m0_eq] at hT
      have h2e : 2 * e l[m0 - 1] ≤ g (pre m0) := (le_max_left _ _).trans hT
      have hlt_lm : l[m0] < l[m0 - 1] := hl_strict (m0 - 1) m0 hm0_sub_lt hm0_lt (by omega)
      have he_lt : e l[m0] < e l[m0 - 1] :=
        div_lt_div_of_pos_right (log_lt_log hlm0_pos (by exact_mod_cast hlt_lm)) hlogw_pos
      linarith only [hg_rel, hg_next_lt, h2e, he_lt]
  have hsteps_le : l.length - m0 ≤ Hsteps := by
    have hdiff_lt : ((l.length - (m0 + 1) : ℕ) : ℝ) < Kstar := by
      let S_tail := u \ pre (m0 + 1)
      have hcard_tail : S_tail.card = l.length - (m0 + 1) := by
        have hdisj : Disjoint S_tail (pre (m0 + 1)) := disjoint_sdiff_self_left
        have hunion : S_tail ∪ pre (m0 + 1) = u := Finset.sdiff_union_of_subset (hpre_sub (m0 + 1))
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, ← hl_len, hpre_card (m0 + 1) (by omega)] at hsum
        omega
      have hprod_u : D u = D (pre (m0 + 1)) * D S_tail := by
        dsimp only [D, S_tail]; exact (Finset.prod_sdiff (hpre_sub (m0 + 1))).symm.trans (mul_comm _ _)
      have hDnext_pos : 0 < D (pre (m0 + 1)) :=
        Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (hpre_sub (m0 + 1) hq))).2.1])
      have hDtail_pos : 0 < D S_tail :=
        Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (mem_sdiff.mp hq).1)).2.1])
      have hcard_le_sum : (S_tail.card : ℝ) ≤ ∑ q ∈ S_tail, e q := by
        calc (S_tail.card : ℝ) = ∑ _q ∈ S_tail, (1 : ℝ) := by simp
          _ ≤ ∑ q ∈ S_tail, e q := Finset.sum_le_sum (fun q hq =>
            ((one_lt_div hlogw_pos).mpr (log_lt_log hw0_pos (hP_prop q (huP (mem_sdiff.mp hq).1)).2.1)).le)
      have hsum_eq : (∑ q ∈ S_tail, e q) = log (D S_tail) / log w := by
        dsimp only [e, D]
        rw [← Finset.sum_div, ← Real.log_prod (f := fun q : ℕ => (q : ℝ)) (fun q hq => (by linarith [(hP_prop q (huP (mem_sdiff.mp hq).1)).2.1] : (q : ℝ) ≠ 0))]
      have hlog_eq : log (D S_tail) / log w =
          log ((Y : ℝ) / D (pre (m0 + 1))) / log w - log ((Y : ℝ) / D u) / log w := by
        rw [hprod_u, log_div hYposR.ne' hDnext_pos.ne', log_div hYposR.ne' (mul_pos hDnext_pos hDtail_pos).ne',
            log_mul hDnext_pos.ne' hDtail_pos.ne']
        ring
      rw [← hcard_tail]; linarith only [hcard_le_sum, hsum_eq, hlog_eq, hm0_next_lt, hu_gap_pos]
    have hreal : ((l.length - m0 : ℕ) : ℝ) ≤ (Hsteps : ℝ) := by
      have h1 : ((l.length - m0 : ℕ) : ℝ) = ((l.length - (m0 + 1) : ℕ) : ℝ) + 1 := by
        have : l.length - m0 = (l.length - (m0 + 1)) + 1 := by omega
        exact_mod_cast this
      have hceil := Nat.le_ceil (2 * Kstar + 10)
      linarith only [h1, hdiff_lt, hceil, hKs0]
    exact_mod_cast hreal
  let errVal : ℕ → ℝ := fun s => (cnt (∏ q ∈ pre s, q) : ℝ) / (μ / D (pre s)) - 1
  have hpre_prod_pf : ∀ s, Squarefree (∏ q ∈ pre s, q) ∧ (∏ q ∈ pre s, q).primeFactors = pre s :=
    fun s => finset_primes_prod_sq_pf (pre s) (fun q hq => (hP_prop q (huP (hpre_sub s hq))).1)
  have herr_m0 : |errVal m0| ≤ ε / 2 := by
    have hpf := hpre_prod_pf m0
    have hcast : ((∏ q ∈ pre m0, q : ℕ) : ℝ) = D (pre m0) := by dsimp only [D]; push_cast; rfl
    have hS1 := hSmall_K (∏ q ∈ pre m0, q) hpf.1
      (fun q hq => (hP_prop q (huP (hpre_sub m0 (hpf.2 ▸ hq)))).2.1) (by rw [hcast]; exact hm0_high)
    simpa only [errVal, cnt, hcast] using hS1
  have herr_end : ε < |errVal l.length| := by
    have hpf := hpre_prod_pf l.length
    rw [hpre_full] at hpf
    dsimp only [errVal, cnt]
    rw [hpre_full, hpf.2]
    dsimp only [D]
    convert hu_err
  obtain ⟨s, hm0s, hslen, hstep_err⟩ := telescoping_step errVal m0 l.length hm0_lt ε herr_m0 herr_end
  let pj := l[s]
  have hpj_u : pj ∈ u := (hl_mem pj).mp (List.getElem_mem hslen)
  have hpre_s_gt : pre s = u.filter (pj < ·) := hpre_filter_gt s hslen
  have hpre_s_sub_m0 : pre m0 ⊆ pre s := by
    intro q hq; simp only [pre, List.mem_toFinset] at hq ⊢
    exact List.mem_of_mem_take (by
      have : l.take m0 = (l.take s).take m0 := by rw [List.take_take, Nat.min_eq_left hm0s]
      rwa [this] at hq)
  have hD_mono : D (pre m0) ≤ D (pre s) := by
    dsimp only [D]
    exact prod_le_prod_of_subset_of_one_le_real hpre_s_sub_m0
      (fun q _ => Nat.cast_nonneg q)
      (fun q hq _ => by linarith [(hP_prop q (huP (hpre_sub s hq))).2.1])
  have hDm0_pos : 0 < D (pre m0) := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (hpre_sub m0 hq))).2.1])
  have hDs_pos : 0 < D (pre s) := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (hpre_sub s hq))).2.1])
  have hgs_le : g (pre s) ≤ g (pre m0) := by
    dsimp only [g]
    have h1 : log ((Y : ℝ) / D (pre s)) / log w ≤ log ((Y : ℝ) / D (pre m0)) / log w :=
      div_le_div_of_nonneg_right (log_le_log (div_pos hYposR hDs_pos)
        (div_le_div_of_nonneg_left hYposR.le hDm0_pos hD_mono)) hlogw_pos.le
    linarith only [h1]
  have hlog_pres_lt : log ((Y : ℝ) / D (pre s)) / log w < 2 * Kstar + 3 := by
    dsimp only [g] at hgm0_lt hgs_le; linarith only [hgm0_lt, hgs_le]
  have hpj_pos : (0 : ℝ) < pj := by linarith [(hP_prop pj (huP hpj_u)).2.1]
  have hepj_lt : e pj < 2 * Kstar + 3 := by
    have hstep := hpre_step s hslen
    have hDnext : D (pre (s + 1)) = D (pre s) * (pj : ℝ) := by
      dsimp only [D]; rw [hstep.1, Finset.prod_insert hstep.2, mul_comm]
    have hDu_le : D (pre (s + 1)) ≤ D u := by
      dsimp only [D]
      exact prod_le_prod_of_subset_of_one_le_real (hpre_sub (s + 1))
        (fun q _ => Nat.cast_nonneg q)
        (fun q hq _ => by linarith [(hP_prop q (huP hq)).2.1])
    have hDnext_pos : 0 < D (pre (s + 1)) := by rw [hDnext]; exact mul_pos hDs_pos hpj_pos
    have hDu_pos : 0 < D u := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP hq)).2.1])
    have hnext_pos : 0 < log ((Y : ℝ) / D (pre (s + 1))) / log w := by
      have h1 : log ((Y : ℝ) / D u) / log w ≤ log ((Y : ℝ) / D (pre (s + 1))) / log w :=
        div_le_div_of_nonneg_right (log_le_log (div_pos hYposR hDu_pos)
          (div_le_div_of_nonneg_left hYposR.le hDnext_pos hDu_le)) hlogw_pos.le
      linarith only [h1, hu_gap_pos]
    have hrel : log ((Y : ℝ) / D (pre (s + 1))) / log w =
        log ((Y : ℝ) / D (pre s)) / log w - e pj := by
      dsimp only [e]
      rw [hDnext, div_mul_eq_div_div, log_div (div_pos hYposR hDs_pos).ne' hpj_pos.ne', sub_div]
    linarith only [hlog_pres_lt, hnext_pos, hrel]
  let j : Fin M := ⟨lab pj, hP_lt pj (huP hpj_u)⟩
  have hsing_j : (u.filter (fun q => lab q = j.1)).card = 1 :=
    hu_sing pj hpj_u (by dsimp only [e] at hepj_lt; linarith only [hepj_lt])
      (by rw [← hpre_s_gt]; dsimp only [g, D] at hgs_le hgm0_lt; linarith only [hgs_le, hgm0_lt])
  have hmj1 : m j = 1 := by
    have hfilt_eq : u.filter (fun q => lab q = j.1) = f j := by
      ext q; simp only [u, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨b, hqb⟩, hlb⟩
        have hb : b = j := Fin.ext (((hJ_iff b q).mp (hf_sub b hqb)).2.symm.trans hlb)
        rwa [← hb]
      · intro hqj; exact ⟨⟨j, hqj⟩, ((hJ_iff j q).mp (hf_sub j hqj)).2⟩
    rw [← hf_card j, ← hfilt_eq, hsing_j]
  have hj_lo_le : w * exp ((j.1 : ℝ) * δl) ≤ w ^ (2 * Kstar + 3) := by
    have h1 := (hJ_bds j pj ((hJ_iff j pj).mpr ⟨huP hpj_u, rfl⟩)).1
    have h2 : (pj : ℝ) < w ^ (2 * Kstar + 3) := by
      have hlt := (div_lt_iff₀ hlogw_pos).mp hepj_lt
      rw [rpow_def_of_pos hw0_pos]
      have := exp_lt_exp.mpr hlt
      rwa [exp_log hpj_pos, mul_comm] at this
    linarith only [h1, h2]
  have hji : j < i := by
    have hlt : w * exp ((j.1 : ℝ) * δl) < w * exp ((i.1 : ℝ) * δl) := hj_lo_le.trans_lt hwK_lt_lo_i
    have h1 := exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hw0_pos).mp hlt)
    exact Fin.lt_def.mpr (by exact_mod_cast (mul_lt_mul_iff_left₀ hδl).mp h1)
  have hpre_s_lab : pre s = u.filter (fun q => j.1 < lab q) := by
    rw [hpre_s_gt]; ext q; simp only [mem_filter]
    constructor
    · rintro ⟨hqu, hlt⟩; refine ⟨hqu, ?_⟩
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt_lab
      · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hsing_j
        have h1 : pj = r0 := mem_singleton.mp (hr0 ▸ mem_filter.mpr ⟨hpj_u, rfl⟩)
        have h2 : q = r0 := mem_singleton.mp (hr0 ▸ mem_filter.mpr ⟨hqu, heq⟩)
        omega
      · have hq_hi := (hJ_bds ⟨lab q, hP_lt q (huP hqu)⟩ q
          ((hJ_iff ⟨lab q, hP_lt q (huP hqu)⟩ q).mpr ⟨huP hqu, rfl⟩)).2
        have hpj_lo := (hJ_bds j pj ((hJ_iff j pj).mpr ⟨huP hpj_u, rfl⟩)).1
        have hstep_le : ((lab q + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt_lab)
        have hhi_le : w * exp (((lab q + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((j.1 : ℝ) * δl) := by gcongr
        exact not_lt.mpr (by exact_mod_cast hlt.le : (pj : ℝ) ≤ q) ((hq_hi.trans hhi_le).trans_lt hpj_lo)
    · rintro ⟨hqu, hlab_gt⟩; refine ⟨hqu, ?_⟩
      have hq_lo := (hJ_bds ⟨lab q, hP_lt q (huP hqu)⟩ q
        ((hJ_iff ⟨lab q, hP_lt q (huP hqu)⟩ q).mpr ⟨huP hqu, rfl⟩)).1
      have hpj_hi := (hJ_bds j pj ((hJ_iff j pj).mpr ⟨huP hpj_u, rfl⟩)).2
      have hstep_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (lab q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlab_gt)
      have hhi_le : w * exp (((j.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((lab q : ℝ) * δl) := by gcongr
      exact_mod_cast ((hpj_hi.trans hhi_le).trans_lt hq_lo)
  have hu0_gt_le : log ((Y : ℝ) / D (u0.filter (fun q => j.1 < lab q))) / log w ≤ 2 * Kstar + 4 := by
    let I_gt : Finset (Fin M) := Finset.univ.filter (fun b : Fin M => j < b)
    have hrat := box_subset_prod_ratio hw0_pos hδl J hJ_bds m f0 f hf0 hf I_gt
    have hprod_f : (∏ b ∈ I_gt, ∏ r ∈ f b, (r : ℝ)) = D (pre s) := by
      rw [hpre_s_lab]; dsimp only [D]
      have hfeq : u.filter (fun r => j.1 < lab r) = I_gt.biUnion f := by
        ext r; simp only [u, mem_filter, mem_biUnion, mem_univ, true_and, I_gt]
        constructor
        · rintro ⟨⟨b, hrb⟩, hlab⟩
          have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf_sub b hrb)).2
          exact ⟨b, Fin.lt_def.mpr (hlb ▸ hlab), hrb⟩
        · rintro ⟨b, hjb, hrb⟩
          have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf_sub b hrb)).2
          exact ⟨⟨b, hrb⟩, hlb.symm ▸ hjb⟩
      rw [hfeq, Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf_sub a) (hf_sub b))]
    have hprod_f0 : (∏ b ∈ I_gt, ∏ r ∈ f0 b, (r : ℝ)) = D (u0.filter (fun r => j.1 < lab r)) := by
      dsimp only [D]
      have hfeq : u0.filter (fun r => j.1 < lab r) = I_gt.biUnion f0 := by
        ext r; simp only [u0, mem_filter, mem_biUnion, mem_univ, true_and, I_gt]
        constructor
        · rintro ⟨⟨b, hrb⟩, hlab⟩
          have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf0_sub b hrb)).2
          exact ⟨b, Fin.lt_def.mpr (hlb ▸ hlab), hrb⟩
        · rintro ⟨b, hjb, hrb⟩
          have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf0_sub b hrb)).2
          exact ⟨⟨b, hrb⟩, hlb.symm ▸ hjb⟩
      rw [hfeq, Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf0_sub a) (hf0_sub b))]
    rw [hprod_f, hprod_f0] at hrat
    have hDu0_gt_pos : 0 < D (u0.filter (fun r => j.1 < lab r)) :=
      Finset.prod_pos (fun r hr => by linarith [(hP_prop r (hu0P (mem_filter.mp hr).1)).2.1])
    have hsum_I : ((∑ b ∈ I_gt, m b : ℕ) : ℝ) * δl ≤ 2 * c * x * log w :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.subset_univ I_gt))) hδl.le).trans hbox_cx
    have hlog_le : log (D (pre s)) ≤ log (D (u0.filter (fun r => j.1 < lab r))) + 2 * c * x * log w := by
      have h1 := log_le_log hDs_pos hrat
      rw [log_mul hDu0_gt_pos.ne' (exp_pos _).ne', log_exp] at h1
      linarith only [h1, hsum_I]
    rw [log_div hYposR.ne' hDu0_gt_pos.ne']
    rw [log_div hYposR.ne' hDs_pos.ne'] at hlog_pres_lt
    have hdiv : (log (Y : ℝ) - log (D (u0.filter (fun r => j.1 < lab r)))) / log w ≤
        (log (Y : ℝ) - log (D (pre s))) / log w + 2 * c * x := by
      have : (log (Y : ℝ) - log (D (pre s))) / log w + 2 * c * x =
          (log (Y : ℝ) - log (D (pre s)) + 2 * c * x * log w) / log w := by field_simp [hlogw_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith only [hlog_le]) hlogw_pos.le
    linarith only [hdiv, hlog_pres_lt, hcx]
  obtain ⟨pi, hfi_eq⟩ := Finset.card_eq_one.mp ((hf_card i).trans hmi)
  have hpi_fi : pi ∈ f i := by rw [hfi_eq]; exact mem_singleton_self pi
  have hpj_fj : pj ∈ f j := by
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hpj_u
    have hbj : b = j := Fin.ext (((hJ_iff b pj).mp (hf_sub b hpb)).2.symm)
    rwa [← hbj]
  let q_par : ℕ := ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1
  have hpre_prod_eq : (∏ q ∈ pre s, q) = pi * q_par := by
    rw [hpre_s_lab]
    have hfeq : u.filter (fun r => j.1 < lab r) = (Finset.univ.filter (fun b : Fin M => j < b)).biUnion f := by
      ext r; simp only [u, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨b, hrb⟩, hlab⟩
        have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf_sub b hrb)).2
        exact ⟨b, Fin.lt_def.mpr (hlb ▸ hlab), hrb⟩
      · rintro ⟨b, hjb, hrb⟩
        have hlb : lab r = b.1 := ((hJ_iff b r).mp (hf_sub b hrb)).2
        exact ⟨⟨b, hrb⟩, hlb.symm ▸ hjb⟩
    rw [hfeq, Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf_sub a) (hf_sub b))]
    have hi_mem : i ∈ Finset.univ.filter (fun b : Fin M => j < b) := mem_filter.mpr ⟨mem_univ i, hji⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, hfi_eq, Finset.prod_singleton]
    congr 1
    dsimp only [q_par]
    rw [← Finset.prod_filter]
    apply Finset.prod_congr (by ext b; simp [and_comm]) (fun _ _ => rfl)
  have hpre_next_prod : (∏ q ∈ pre (s + 1), q) = pi * q_par * pj := by
    have hstep := hpre_step s hslen
    rw [hstep.1, Finset.prod_insert hstep.2, hpre_prod_eq, mul_comm]
  have hD_s : D (pre s) = (pi : ℝ) * (q_par : ℝ) := by
    have hcast : ((∏ q ∈ pre s, q : ℕ) : ℝ) = D (pre s) := by dsimp only [D]; push_cast; rfl
    rw [← hcast, hpre_prod_eq]; push_cast; rfl
  have hD_next : D (pre (s + 1)) = (pi : ℝ) * (q_par : ℝ) * (pj : ℝ) := by
    have hcast : ((∏ q ∈ pre (s + 1), q : ℕ) : ℝ) = D (pre (s + 1)) := by dsimp only [D]; push_cast; rfl
    rw [← hcast, hpre_next_prod]; push_cast; rfl
  have hbad_edge : δ_edge * (μ / ((pi : ℝ) * q_par * pj)) <
      |(cnt (pi * q_par * pj) : ℝ) - (cnt (pi * q_par) : ℝ) / pj| := by
    have hden_pos : 0 < μ / ((pi : ℝ) * q_par * pj) :=
      div_pos hμ_pos (by rw [← hD_next]; exact Finset.prod_pos (fun q hq => by linarith [(hP_prop q (huP (hpre_sub (s + 1) hq))).2.1]))
    have hpi0 : (pi : ℝ) ≠ 0 := (by linarith [(hP_prop pi ((hJ_iff i pi).mp (hf_sub i hpi_fi)).1).2.1] : (0 : ℝ) < pi).ne'
    have hqp0 : (q_par : ℝ) ≠ 0 := by
      have : 0 < (pi : ℝ) * (q_par : ℝ) := by rw [← hD_s]; exact hDs_pos
      exact (pos_of_mul_pos_right this (Nat.cast_nonneg pi)).ne'
    have hdiff_eq : errVal (s + 1) - errVal s =
        ((cnt (pi * q_par * pj) : ℝ) - (cnt (pi * q_par) : ℝ) / pj) /
          (μ / ((pi : ℝ) * q_par * pj)) := by
      dsimp only [errVal]
      rw [hpre_next_prod, hpre_prod_eq, hD_next, hD_s]
      field_simp [hμ_pos.ne', hpi0, hqp0, hpj_pos.ne']
      ring
    have hδ_le : δ_edge ≤ ε / (2 * ((l.length - m0 : ℕ) : ℝ)) := by
      dsimp only [δ_edge]
      have hpos : (0 : ℝ) < ((l.length - m0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l.length - m0)
      exact div_le_div_of_nonneg_left hε.le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsteps_le) (by norm_num))
    have h1 : δ_edge < |errVal (s + 1) - errVal s| := hδ_le.trans_lt hstep_err
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos, lt_div_iff₀ hden_pos] at h1
    exact h1
  refine ⟨j, hmj1, hj_lo_le, hu0_gt_le, hji, pi, hpi_fi, pj, hpj_fj, ?_, hbad_edge⟩
  rw [← hD_s]; linarith only [hlog_pres_lt]

private lemma sum_union_le_real {β : Type*} [DecidableEq β] (s₁ s₂ : Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s₁ ∪ s₂, f b) ≤ (∑ b ∈ s₁, f b) + ∑ b ∈ s₂, f b := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ b ∈ s₁ ∩ s₂, f b := Finset.sum_nonneg (fun b _ => hf b)
  linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_real (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 k ε τ c α hk hε hτ hc hα hα400
  obtain ⟨K0, w0, hK0, hw0, hSmall⟩ := h1 (ε / 2) (by positivity)
  let Kstar : ℝ := max (k + 11) K0
  have hKs_k : k + 11 ≤ Kstar := le_max_left _ _
  have hKs_K0 : K0 ≤ Kstar := le_max_right _ _
  have hKs0 : 0 ≤ Kstar := by linarith only [hk, hKs_k]
  let L0 : ℝ := 2 * Kstar + 5
  have hL0 : 0 ≤ L0 := by dsimp only [L0]; linarith only [hKs0]
  let Hsteps : ℕ := ⌈2 * Kstar + 10⌉₊
  have hHsteps_pos : 0 < Hsteps := by
    have h : 2 * Kstar + 10 ≤ (Hsteps : ℝ) := Nat.le_ceil (2 * Kstar + 10)
    by_contra h0
    have he : Hsteps = 0 := by omega
    rw [he, Nat.cast_zero] at h; linarith only [h, hKs0]
  let δ_edge : ℝ := ε / (2 * (Hsteps : ℝ))
  have hδ_edge : 0 < δ_edge := by dsimp only [δ_edge]; positivity
  let Mcand : ℕ := ⌈2 * Kstar + 4⌉₊
  let σ_inv : ℝ := min 1 (τ / (2 * ((Mcand : ℝ) + 1)))
  have hσ_inv : 0 < σ_inv := lt_min zero_lt_one (by positivity)
  have hσ_inv1 : σ_inv ≤ 1 := min_le_left _ _
  have hσ_inv_budget : (Mcand : ℝ) * σ_inv ≤ τ / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * ((Mcand : ℝ) + 1) by positivity)).mp
      (min_le_right (1 : ℝ) (τ / (2 * ((Mcand : ℝ) + 1))))
    nlinarith only [h, hσ_inv]
  obtain ⟨F, x_inv, hx_inv, hx_inv1, hInv⟩ :=
    h2 c (2 * Kstar + 5) (2 * Kstar + 3) α δ_edge σ_inv
      (by linarith only [hc]) (by linarith only [hKs0]) (by linarith only [hKs0])
      hα (by linarith only [hα400]) hδ_edge hσ_inv hσ_inv1
  let N : ℕ := Mcand * F
  let σ_hard : ℝ := τ / (4 * ((N : ℝ) + 1))
  have hσ_hard : 0 < σ_hard := by dsimp only [σ_hard]; positivity
  obtain ⟨Cs, hCs, _, x_hard, hx_hard, hx_hard1, hHard⟩ :=
    h3 α ε σ_hard 0 hα hε hσ_hard
  let x₂ : ℝ := min x_inv x_hard
  have hx₂ : 0 < x₂ := lt_min hx_inv hx_hard
  have hx₂1 : x₂ ≤ 1 := (min_le_left _ _).trans hx_inv1
  refine ⟨L0, Cs, hL0, hCs.le, N, x₂, hx₂, hx₂1, ?_⟩
  intro x hx hxx₂ hcx
  have hx_inv_le : x ≤ x_inv := hxx₂.trans (min_le_left _ _)
  have hx_hard_le : x ≤ x_hard := hxx₂.trans (min_le_right _ _)
  have hx1 : x ≤ 1 := hxx₂.trans hx₂1
  filter_upwards [eventual_scales Kstar w0 c α x hKs0 hc hα hx hx1,
    hInv x hx hx_inv_le, hHard x hx hx_hard_le] with z hsc hzInv hzHard
  dsimp only at hsc hzInv hzHard ⊢
  obtain ⟨hw2, hww0, hwz, hYpos, hlogw1, hlogB_le, hM1, hδl_pos, hδl_le,
    hexp_ge, hexp_le, hZ2, hzα1, hwK_le_Z, hexpcx_le_Z, hwK_lt_zα, hw4_le_αB, hYz_gt⟩ := hsc
  set L := log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (log L) ^ 2
  set B := L / log w
  set Z := exp (L / log L)
  set Qs := Nat.primesLE ⌊w⌋₊
  set P := Nat.primesLE ⌊z⌋₊ \ Qs
  set μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  set D := fun s : Finset ℕ => ∏ p ∈ s, (p : ℝ)
  set g := fun s : Finset ℕ => log ((Y : ℝ) / D s) / log w + 2 - 1 / 100
  set e := fun p : ℕ => log (p : ℝ) / log w
  set T := P.powerset.filter fun s => ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
    max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  set lab := fun p : ℕ => min (M - 1) (⌈log ((p : ℝ) / w) / δl⌉₊ - 1)
  set Reg := T.filter fun u => g u ≤ k ∧ (u.card : ℝ) ≤ c * log B ∧
    (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·))) ∧
    (∃ p ∈ u, z ^ α ≤ w * exp ((lab p : ℝ) * δl) ∧ w * exp ((lab p : ℝ) * δl) ≤ z ^ ((1 : ℝ) / 100)) ∧
    (∀ p ∈ u, (w ^ ((1 : ℝ) / 4) ≤ e p ∨ (e p ≤ L0 ∧ g (u.filter (p < ·)) ≤ L0 + 2)) →
      (u.filter (fun q => lab q = lab p)).card = 1)
  set J : Fin M → Finset ℕ := fun b =>
    (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \ (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  have hw1 : 1 < w := by linarith only [hw2]
  have hw0_pos : 0 < w := by linarith only [hw2]
  have hz_pos : 0 < z := by linarith only [hw2, hwz]
  have hlogw_pos : 0 < log w := by linarith only [hlogw1]
  have hYposR : (0 : ℝ) < Y := by exact_mod_cast hYpos
  have hμ_pos : 0 < μ := by
    apply mul_pos hYposR
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hp2])
    linarith only [this]
  have hP_prop : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z :=
    fun p hp => (mem_P_iff hw0_pos.le hz_pos.le p).mp hp
  have hJ_iff : ∀ b : Fin M, ∀ p, p ∈ J b ↔ p ∈ P ∧ lab p = b.1 :=
    fun b p => mem_J_iff hw1 hwz hx hM1 b p
  have hP_lt : ∀ p ∈ P, lab p < M := fun p _ => by dsimp only [lab]; omega
  have hJ_prime : ∀ b : Fin M, ∀ p ∈ J b, p.Prime := fun b p hp => (hP_prop p ((hJ_iff b p).mp hp).1).1
  have hJ_disj : Pairwise (fun a b : Fin M => Disjoint (J a) (J b)) := by
    intro a b hab; rw [Finset.disjoint_left]; intro p hpa hpb
    exact hab (Fin.ext (((hJ_iff a p).mp hpa).2.symm.trans ((hJ_iff b p).mp hpb).2))
  have hJ_bds : ∀ b : Fin M, ∀ p ∈ J b, w * exp ((b.1 : ℝ) * δl) < (p : ℝ) ∧
      (p : ℝ) ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) := by
    intro b p hp
    have hlo0 : 0 ≤ w * exp ((b.1 : ℝ) * δl) := by positivity
    have hhi0 : 0 ≤ w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) := by positivity
    simp only [J, Finset.mem_sdiff, prime_mem_primesLE_iff _ hhi0, prime_mem_primesLE_iff _ hlo0] at hp
    exact ⟨by by_contra hle; exact hp.2 ⟨hp.1.1, not_lt.mp hle⟩, hp.1.2⟩
  intro a
  set al := fun (r : ℚ) (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
  set ht := fun (r : ℚ) => (r.den : ℝ) ≤ w ^ Cs ∧ |(r.num : ℝ)| ≤ (Y : ℝ) * w ^ (Cs + 2)
  set cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
  set err := fun u : Finset ℕ => ε < |(((Icc 1 Y).filter fun n =>
    (∀ p ∈ u, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card : ℝ) / (μ / D u) - 1|
  intro t ⟨u0, hu0_Reg, hu0_map⟩
  have hu0_T := (mem_filter.mp hu0_Reg).1
  have hu0_P : u0 ⊆ P := mem_powerset.mp (mem_filter.mp hu0_T).1
  have hu0_prop := (mem_filter.mp hu0_Reg).2
  have ht_lt : ∀ b ∈ t, b < M := by
    intro b hb; rw [← hu0_map] at hb
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hb; exact hP_lt p (hu0_P hp)
  set m : Fin M → ℕ := fun b => t.count b.1
  set Bt := P.powerset.filter (fun v => v.val.map lab = t)
  set Sm := Fintype.piFinset (fun b : Fin M => (J b).powersetCard (m b))
  have hBt_eq : Bt = Sm.image (fun f => Finset.univ.biUnion f) :=
    box_eq_image_piFinset P lab J hJ_iff hP_lt t ht_lt
  have hSm_inj : Set.InjOn (fun f : Fin M → Finset ℕ => Finset.univ.biUnion f) (Sm : Set _) :=
    piFinset_biUnion_inj J hJ_disj m
  have hu0_Bt : u0 ∈ Bt := mem_filter.mpr ⟨mem_powerset.mpr hu0_P, hu0_map⟩
  obtain ⟨f0, hf0, hf0_eq⟩ := mem_image.mp (hBt_eq ▸ hu0_Bt)
  have hsum_m : (∑ b : Fin M, m b) = u0.card := by
    have hcard : u0.card = t.card := by rw [← hu0_map, Multiset.card_map]; rfl
    rw [hcard]
    exact (multiset_card_eq_sum_count t ht_lt).symm
  have hsum_m_le : ((∑ b : Fin M, m b : ℕ) : ℝ) ≤ c * log B := hsum_m ▸ hu0_prop.2.1
  have hbox_cx_le : ((∑ b : Fin M, m b : ℕ) : ℝ) * δl ≤ 2 * c * x * log w := by
    have h1 : δl ≤ x := by linarith only [add_one_le_exp δl, hexp_le]
    have hclogB_nn : 0 ≤ c * log B := (Nat.cast_nonneg _).trans hsum_m_le
    calc ((∑ b : Fin M, m b : ℕ) : ℝ) * δl
        ≤ (c * log B) * x := mul_le_mul hsum_m_le h1 hδl_pos.le hclogB_nn
      _ ≤ (c * (2 * log w)) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogB_le (by linarith only [hc])) hx.le
      _ = 2 * c * x * log w := by ring
  obtain ⟨pi0, hpi0_u0, hpi0_lo, hpi0_hi⟩ := hu0_prop.2.2.2.1
  let i : Fin M := ⟨lab pi0, hP_lt pi0 (hu0_P hpi0_u0)⟩
  have hmi : m i = 1 := by
    have he_pi0 : w ^ ((1 : ℝ) / 4) ≤ e pi0 := by
      have hlo_lt : z ^ α < (pi0 : ℝ) :=
        hpi0_lo.trans_lt (hJ_bds i pi0 ((hJ_iff i pi0).mpr ⟨hu0_P hpi0_u0, rfl⟩)).1
      have hlog_ge : α * L ≤ log (pi0 : ℝ) := by
        have h1 := log_le_log (rpow_pos_of_pos hz_pos α) hlo_lt.le
        rwa [log_rpow hz_pos] at h1
      have he_ge : α * B ≤ e pi0 := by
        calc α * B = (α * L) / log w := by dsimp only [B]; ring
          _ ≤ log (pi0 : ℝ) / log w := div_le_div_of_nonneg_right hlog_ge hlogw_pos.le
      exact hw4_le_αB.trans he_ge
    have hcard1 := hu0_prop.2.2.2.2 pi0 hpi0_u0 (Or.inl he_pi0)
    have hmc : (u0.filter (fun q => lab q = lab pi0)).card = m i := by
      rw [card_filter_eq_count_map, hu0_map]
    rw [← hmc, hcard1]
  have hBt_log_lower : ∀ v ∈ Bt, (3 : ℝ) / 400 ≤ log ((Y : ℝ) / D v) / log w ∧ (∏ p ∈ v, p) ≤ Y := by
    intro v hv
    obtain ⟨fv, hfv, hfv_eq⟩ := mem_image.mp (hBt_eq ▸ hv)
    have hrat := box_subset_prod_ratio hw0_pos hδl_pos J hJ_bds m f0 fv hf0 hfv Finset.univ
    have hDf0 : D u0 = ∏ b : Fin M, ∏ p ∈ f0 b, (p : ℝ) := by
      rw [← hf0_eq]; dsimp only [D]
      exact Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono
        (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) a)).1
        (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) b)).1)
    have hDfv : D v = ∏ b : Fin M, ∏ p ∈ fv b, (p : ℝ) := by
      rw [← hfv_eq]; dsimp only [D]
      exact Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono
        (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hfv) a)).1
        (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hfv) b)).1)
    rw [← hDf0, ← hDfv] at hrat
    have hDu0_pos : 0 < D u0 := Finset.prod_pos (fun p hp => by linarith [(hP_prop p (hu0_P hp)).2.1])
    have hDv_pos : 0 < D v := Finset.prod_pos (fun p hp => by
      linarith [(hP_prop p (mem_powerset.mp (mem_filter.mp hv).1 hp)).2.1])
    have hu0_gap : (1 : ℝ) / 100 + 20 * c * x < log ((Y : ℝ) / D u0) / log w :=
      reg_log_gap_lower hw1 hwz hYpos hc hx hcx (by linarith only [hYz_gt, hKs0]) u0
        (fun p hp => hP_prop p (hu0_P hp)) ⟨pi0, hpi0_u0⟩ hu0_prop.2.2.1
    have hlog_diff : log (D v) ≤ log (D u0) + 2 * c * x * log w := by
      have h1 := log_le_log hDv_pos hrat
      rw [log_mul hDu0_pos.ne' (exp_pos _).ne', log_exp] at h1
      linarith only [h1, hbox_cx_le]
    have hlog_v : log ((Y : ℝ) / D u0) / log w - 2 * c * x ≤ log ((Y : ℝ) / D v) / log w := by
      rw [log_div hYposR.ne' hDu0_pos.ne', log_div hYposR.ne' hDv_pos.ne']
      have : (log (Y : ℝ) - log (D u0)) / log w - 2 * c * x =
          (log (Y : ℝ) - (log (D u0) + 2 * c * x * log w)) / log w := by field_simp [hlogw_pos.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith only [hlog_diff]) hlogw_pos.le
    have h3400 : (3 : ℝ) / 400 ≤ log ((Y : ℝ) / D v) / log w := by
      have : 0 ≤ c * x := by positivity
      linarith only [hu0_gap, hlog_v, this]
    refine ⟨h3400, ?_⟩
    have hpos_log : 0 < log ((Y : ℝ) / D v) := by
      have := (le_div_iff₀ hlogw_pos).mp h3400; nlinarith only [this, hlogw_pos]
    have h1 : 1 < (Y : ℝ) / D v := (log_pos_iff (div_nonneg hYposR.le hDv_pos.le)).mp hpos_log
    have h2 : D v ≤ (Y : ℝ) := by simpa only [one_mul] using ((lt_div_iff₀ hDv_pos).mp h1).le
    have hcast : ((∏ p ∈ v, p : ℕ) : ℝ) = D v := by dsimp only [D]; push_cast; rfl
    exact_mod_cast (hcast.trans_le h2)
  let Jcand : Finset (Fin M) := Finset.univ.filter fun j : Fin M =>
    m j = 1 ∧ w * exp ((j.1 : ℝ) * δl) ≤ w ^ (2 * Kstar + 3) ∧
    log ((Y : ℝ) / D (u0.filter (fun q => j.1 < lab q))) / log w ≤ 2 * Kstar + 4
  have hJcand_card : Jcand.card ≤ Mcand := by
    by_cases hne : Jcand.Nonempty
    · let jmax := Jcand.max' hne
      have hjmax := mem_filter.mp (Finset.max'_mem Jcand hne)
      have hcard_lt : (Jcand.card : ℝ) < 2 * Kstar + 4 := by
        let S_le := u0.filter (fun q => lab q ≤ jmax.1)
        let S_gt := u0.filter (fun q => jmax.1 < lab q)
        have hpart : D u0 = D S_le * D S_gt := by
          dsimp only [D, S_le, S_gt]
          have hcomp : u0.filter (fun q => jmax.1 < lab q) = u0.filter (fun q => ¬(lab q ≤ jmax.1)) := by
            ext q; simp [not_le]
          rw [hcomp]
          exact (Finset.prod_filter_mul_prod_filter_not u0 (fun q => lab q ≤ jmax.1) (fun q => (q : ℝ))).symm
        have hSle_card : Jcand.card ≤ S_le.card := by
          have hsub : Jcand.image Fin.val ⊆ S_le.image lab := by
            intro k hk
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
            have hmj1 := (mem_filter.mp hj).2.1
            have hcnt : (u0.filter (fun q => lab q = j.1)).card = 1 := by
              rw [card_filter_eq_count_map, hu0_map]
              exact hmj1
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (u0.filter (fun q => lab q = j.1)).card)
            obtain ⟨hqu0, hqlab⟩ := mem_filter.mp hq
            exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqu0, hqlab.symm ▸ Finset.le_max' Jcand j hj⟩, hqlab⟩
          calc Jcand.card = (Jcand.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (S_le.image lab).card := Finset.card_le_card hsub
            _ ≤ S_le.card := Finset.card_image_le
        have hne_Sle : S_le.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hSle_card)
        have hSle_sum : (S_le.card : ℝ) < ∑ q ∈ S_le, e q := by
          calc (S_le.card : ℝ) = ∑ _q ∈ S_le, (1 : ℝ) := by simp
            _ < ∑ q ∈ S_le, e q := Finset.sum_lt_sum_of_nonempty hne_Sle (fun q hq =>
                (one_lt_div hlogw_pos).mpr (log_lt_log hw0_pos (hP_prop q (hu0_P (mem_filter.mp hq).1)).2.1))
        have hSle_log : (∑ q ∈ S_le, e q) = log (D S_le) / log w := by
          dsimp only [e, D]
          rw [← Finset.sum_div, ← Real.log_prod (f := fun q : ℕ => (q : ℝ)) (fun q hq => (by linarith [(hP_prop q (hu0_P (mem_filter.mp hq).1)).2.1] : (q : ℝ) ≠ 0))]
        have hDSle_pos : 0 < D S_le := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (hu0_P (mem_filter.mp hq).1)).2.1])
        have hDSgt_pos : 0 < D S_gt := Finset.prod_pos (fun q hq => by linarith [(hP_prop q (hu0_P (mem_filter.mp hq).1)).2.1])
        have hlog_sub : log (D S_le) / log w =
            log ((Y : ℝ) / D S_gt) / log w - log ((Y : ℝ) / D u0) / log w := by
          rw [hpart, log_div hYposR.ne' hDSgt_pos.ne', log_div hYposR.ne' (mul_pos hDSle_pos hDSgt_pos).ne',
              log_mul hDSle_pos.ne' hDSgt_pos.ne']
          ring
        have hu0_pos_gap : 0 < log ((Y : ℝ) / D u0) / log w :=
          lt_of_lt_of_le (by norm_num) (hBt_log_lower u0 hu0_Bt).1
        have hcardR : (Jcand.card : ℝ) ≤ (S_le.card : ℝ) := by exact_mod_cast hSle_card
        linarith only [hcardR, hSle_sum, hSle_log, hlog_sub, hu0_pos_gap, hjmax.2.2.2]
      exact Nat.le_of_lt_succ (by
        have h1 : (Jcand.card : ℝ) < (Mcand : ℝ) := hcard_lt.trans_le (Nat.le_ceil _)
        have h2 : Jcand.card < Mcand := by exact_mod_cast h1
        omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hJcand_lt_i : ∀ j ∈ Jcand, j < i := by
    intro j hj
    have hlt : w * exp ((j.1 : ℝ) * δl) < w * exp ((i.1 : ℝ) * δl) :=
      ((mem_filter.mp hj).2.2.1.trans_lt hwK_lt_zα).trans_le hpi0_lo
    have h1 := exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hw0_pos).mp hlt)
    exact Fin.lt_def.mpr (by exact_mod_cast (mul_lt_mul_iff_left₀ hδl_pos).mp h1)
  have hInv_each : ∀ j ∈ Jcand,
      let m_par : Fin M → ℕ := fun b => if j < b ∧ b ≠ i then m b else 0
      let Q_j : Finset ℕ := (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m_par b)).image
        (fun f => ∏ b, ∏ p ∈ f b, p)
      let S_j := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m_par b)
      let R := w * exp ((i.1 : ℝ) * δl)
      ∃ V : Finset ℚ, V.card ≤ F ∧
        (∀ r ∈ V, |(r.num : ℝ)| ≤ S_j * R * Z ^ 10 ∧ (r.den : ℝ) ≤ R * Z ^ 10) ∧
        (∑ t ∈ ((J i ×ˢ Q_j) ×ˢ J j).filter fun t =>
          (¬∃ r ∈ V, al r t.1.1 ∧
            ((r.den * ∏ ℓ ∈ t.1.2.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10) ∧
          δ_edge * (μ / ((t.1.1 : ℝ) * t.1.2 * t.2)) <
            |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / t.2|,
          ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) ≤
        σ_inv * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q_j, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹) := by
    intro j hj; dsimp only
    let m_par : Fin M → ℕ := fun b => if j < b ∧ b ≠ i then m b else 0
    have hji : j < i := hJcand_lt_i j hj
    have hij : i ≠ j := ne_of_gt hji
    have hmi0 : m_par i = 0 := by simp [m_par]
    have hmj0 : m_par j = 0 := by simp [m_par]
    have hlen_par : ((∑ b : Fin M, m_par b : ℕ) : ℝ) ≤ c * log B :=
      (Nat.cast_le.mpr (Finset.sum_le_sum (fun b _ => by dsimp only [m_par]; split_ifs <;> omega))).trans hsum_m_le
    have hU_le : w * exp ((j.1 : ℝ) * δl) ≤ w ^ (2 * Kstar + 3) := (mem_filter.mp hj).2.2.1
    have hpar_upper : ∀ q : ℕ, q ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m_par b)).image
        (fun f => ∏ b, ∏ p ∈ f b, p) → ∀ p ∈ J i,
        log ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) / log w ≤ 2 * Kstar + 5 := by
      intro q hq p hp
      obtain ⟨gpar, hgpar, hq_eq⟩ := mem_image.mp hq
      let fv : Fin M → Finset ℕ := fun b => if b = i then {p} else if j < b then gpar b else f0 b
      have hfv : fv ∈ Sm := by
        rw [Fintype.mem_piFinset]; intro b
        by_cases hbi : b = i
        · subst hbi; simp only [fv, ↓reduceIte, hmi, mem_powersetCard, Finset.singleton_subset_iff,
            Finset.card_singleton, and_true]; exact hp
        · by_cases hjb : j < b
          · have h1 := Fintype.mem_piFinset.mp hgpar b
            simp only [m_par, hjb, hbi, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h1
            simp only [fv, hbi, hjb, ↓reduceIte]; exact h1
          · simp only [fv, hbi, hjb, ↓reduceIte]; exact Fintype.mem_piFinset.mp hf0 b
      let I_gt : Finset (Fin M) := Finset.univ.filter (fun b : Fin M => j < b)
      have hrat := box_subset_prod_ratio hw0_pos hδl_pos J hJ_bds m fv f0 hfv hf0 I_gt
      have hsum_I : ((∑ b ∈ I_gt, m b : ℕ) : ℝ) * δl ≤ 2 * c * x * log w :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.subset_univ I_gt))) hδl_pos.le).trans hbox_cx_le
      have hprod_fv : (∏ b ∈ I_gt, ∏ r ∈ fv b, (r : ℝ)) = (p : ℝ) * (q : ℝ) := by
        have hiI : i ∈ I_gt := mem_filter.mpr ⟨mem_univ i, hji⟩
        rw [← Finset.mul_prod_erase I_gt _ hiI]
        simp only [fv, ↓reduceIte, Finset.prod_singleton]
        congr 1; rw [← hq_eq]; push_cast
        have h1 : (∏ b ∈ I_gt.erase i, ∏ r ∈ (if b = i then {p} else if j < b then gpar b else f0 b), (r : ℝ)) =
            ∏ b ∈ I_gt.erase i, ∏ r ∈ gpar b, (r : ℝ) :=
          Finset.prod_congr rfl (fun b hb => by
            simp only [(mem_erase.mp hb).1, (mem_filter.mp (mem_erase.mp hb).2).2, ↓reduceIte])
        rw [h1]
        apply Finset.prod_subset (Finset.subset_univ _)
        intro b _ hb
        have hnot : ¬(j < b ∧ b ≠ i) := fun ⟨h1', h2'⟩ => hb (mem_erase.mpr ⟨h2', mem_filter.mpr ⟨mem_univ b, h1'⟩⟩)
        have h0 : gpar b = ∅ := Finset.card_eq_zero.mp (by
          have h1' := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hgpar) b)).2
          simpa only [m_par, hnot, ↓reduceIte] using h1')
        simp only [h0, Finset.prod_empty]
      have hprod_f0 : (∏ b ∈ I_gt, ∏ r ∈ f0 b, (r : ℝ)) = D (u0.filter (fun r => j.1 < lab r)) := by
        dsimp only [D]
        have hfeq : u0.filter (fun r => j.1 < lab r) = I_gt.biUnion f0 := by
          rw [← hf0_eq]; ext r; simp only [mem_filter, mem_biUnion, mem_univ, true_and, I_gt]
          constructor
          · rintro ⟨⟨b, hrb⟩, hlab⟩
            have hlb : lab r = b.1 := ((hJ_iff b r).mp ((mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) b)).1 hrb)).2
            exact ⟨b, Fin.lt_def.mpr (hlb ▸ hlab), hrb⟩
          · rintro ⟨b, hjb, hrb⟩
            have hlb : lab r = b.1 := ((hJ_iff b r).mp ((mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) b)).1 hrb)).2
            exact ⟨⟨b, hrb⟩, hlb.symm ▸ hjb⟩
        rw [hfeq, Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono
          (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) a)).1
          (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf0) b)).1)]
      rw [hprod_fv, hprod_f0] at hrat
      have hDgt_pos : 0 < D (u0.filter (fun r => j.1 < lab r)) :=
        Finset.prod_pos (fun r hr => by linarith [(hP_prop r (hu0_P (mem_filter.mp hr).1)).2.1])
      have hpq_pos : 0 < (p : ℝ) * (q : ℝ) := by
        apply mul_pos (by linarith [(hP_prop p ((hJ_iff i p).mp hp).1).2.1])
        rw [← hq_eq]; push_cast
        exact Finset.prod_pos (fun b _ => Finset.prod_pos (fun r hr => by
          have hsub := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hgpar) b)).1
          linarith [(hP_prop r ((hJ_iff b r).mp (hsub hr)).1).2.1]))
      have hlog_le : log (D (u0.filter (fun r => j.1 < lab r))) ≤
          log ((p : ℝ) * (q : ℝ)) + 2 * c * x * log w := by
        have h1 := log_le_log hDgt_pos hrat
        rw [log_mul hpq_pos.ne' (exp_pos _).ne', log_exp] at h1
        linarith only [h1, hsum_I]
      have hbase_le := (mem_filter.mp hj).2.2.2
      rw [log_div hYposR.ne' hpq_pos.ne']
      rw [log_div hYposR.ne' hDgt_pos.ne'] at hbase_le
      have hdiv : (log (Y : ℝ) - log ((p : ℝ) * (q : ℝ))) / log w ≤
          (log (Y : ℝ) - log (D (u0.filter (fun r => j.1 < lab r)))) / log w + 2 * c * x := by
        have : (log (Y : ℝ) - log (D (u0.filter (fun r => j.1 < lab r)))) / log w + 2 * c * x =
            (log (Y : ℝ) - log (D (u0.filter (fun r => j.1 < lab r))) + 2 * c * x * log w) / log w := by
          field_simp [hlogw_pos.ne']
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith only [hlog_le]) hlogw_pos.le
      linarith only [hdiv, hbase_le, hcx]
    have hchild_lower : ∀ q : ℕ, q ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m_par b)).image
        (fun f => ∏ b, ∏ p ∈ f b, p) → ∀ p ∈ J i, ∀ u ∈ J j,
        (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) / log w := by
      intro q hq p hp u hu
      obtain ⟨gpar, hgpar, hq_eq⟩ := mem_image.mp hq
      let fv : Fin M → Finset ℕ := fun b =>
        if b = i then {p} else if b = j then {u} else if j < b then gpar b else f0 b
      have hfv : fv ∈ Sm := by
        rw [Fintype.mem_piFinset]; intro b
        by_cases hbi : b = i
        · subst hbi; simp only [fv, ↓reduceIte, hmi, mem_powersetCard, Finset.singleton_subset_iff,
            Finset.card_singleton, and_true]; exact hp
        · by_cases hbj : b = j
          · subst hbj; simp only [fv, hbi, ↓reduceIte, (mem_filter.mp hj).2.1, mem_powersetCard,
              Finset.singleton_subset_iff, Finset.card_singleton, and_true]; exact hu
          · by_cases hjb : j < b
            · have h1 := Fintype.mem_piFinset.mp hgpar b
              simp only [m_par, hjb, hbi, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h1
              simp only [fv, hbi, hbj, hjb, ↓reduceIte]; exact h1
            · simp only [fv, hbi, hbj, hjb, ↓reduceIte]; exact Fintype.mem_piFinset.mp hf0 b
      let v := Finset.univ.biUnion fv
      have hvBt : v ∈ Bt := hBt_eq ▸ mem_image.mpr ⟨fv, hfv, rfl⟩
      have hv_low := (hBt_log_lower v hvBt).1
      have hpqu_le : (p : ℝ) * (q : ℝ) * (u : ℝ) ≤ D v := by
        have hDv : D v = ∏ b : Fin M, ∏ r ∈ fv b, (r : ℝ) := by
          dsimp only [D, v]
          exact Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono
            (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hfv) a)).1
            (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hfv) b)).1)
        rw [hDv]
        let I_ge : Finset (Fin M) := Finset.univ.filter (fun b : Fin M => j ≤ b)
        have hge_le : (∏ b ∈ I_ge, ∏ r ∈ fv b, (r : ℝ)) ≤ ∏ b : Fin M, ∏ r ∈ fv b, (r : ℝ) :=
          prod_le_prod_of_subset_of_one_le_real (Finset.subset_univ I_ge)
            (fun b _ => Finset.prod_nonneg (fun r _ => Nat.cast_nonneg r))
            (fun b _ _ => Finset.one_le_prod (fun r hr => by
              have hsub := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hfv) b)).1
              linarith [(hP_prop r ((hJ_iff b r).mp (hsub hr)).1).2.1]))
        have hge_eq : (∏ b ∈ I_ge, ∏ r ∈ fv b, (r : ℝ)) = (p : ℝ) * (q : ℝ) * (u : ℝ) := by
          have hiI : i ∈ I_ge := mem_filter.mpr ⟨mem_univ i, hji.le⟩
          have hjI : j ∈ I_ge.erase i := mem_erase.mpr ⟨hij.symm, mem_filter.mpr ⟨mem_univ j, le_rfl⟩⟩
          rw [← Finset.mul_prod_erase I_ge _ hiI, ← Finset.mul_prod_erase (I_ge.erase i) _ hjI]
          simp only [fv, ↓reduceIte, hij.symm, Finset.prod_singleton]
          have hrest : (∏ b ∈ (I_ge.erase i).erase j,
              ∏ r ∈ (if b = i then {p} else if b = j then {u} else if j < b then gpar b else f0 b), (r : ℝ)) =
              ∏ b : Fin M, ∏ r ∈ gpar b, (r : ℝ) := by
            have h1 : (∏ b ∈ (I_ge.erase i).erase j,
                ∏ r ∈ (if b = i then {p} else if b = j then {u} else if j < b then gpar b else f0 b), (r : ℝ)) =
                ∏ b ∈ (I_ge.erase i).erase j, ∏ r ∈ gpar b, (r : ℝ) :=
              Finset.prod_congr rfl (fun b hb => by
                have hbj := (mem_erase.mp hb).1
                have hbi := (mem_erase.mp (mem_erase.mp hb).2).1
                have hjle := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb).2).2).2
                simp only [hbi, hbj, lt_of_le_of_ne hjle hbj.symm, ↓reduceIte])
            rw [h1]
            apply Finset.prod_subset (Finset.subset_univ _)
            intro b _ hb
            have hnot : ¬(j < b ∧ b ≠ i) := fun ⟨h1', h2'⟩ =>
              hb (mem_erase.mpr ⟨ne_of_gt h1', mem_erase.mpr ⟨h2', mem_filter.mpr ⟨mem_univ b, h1'.le⟩⟩⟩)
            have h0 : gpar b = ∅ := Finset.card_eq_zero.mp (by
              have h1' := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hgpar) b)).2
              simpa only [m_par, hnot, ↓reduceIte] using h1')
            simp only [h0, Finset.prod_empty]
          rw [hrest, ← hq_eq]; push_cast; ring
        exact hge_eq.symm.trans_le hge_le
      have hpqu_pos : 0 < (p : ℝ) * (q : ℝ) * (u : ℝ) := by
        apply mul_pos (mul_pos (by linarith [(hP_prop p ((hJ_iff i p).mp hp).1).2.1]) _)
          (by linarith [(hP_prop u ((hJ_iff j u).mp hu).1).2.1])
        rw [← hq_eq]; push_cast
        exact Finset.prod_pos (fun b _ => Finset.prod_pos (fun r hr => by
          have hsub := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hgpar) b)).1
          linarith [(hP_prop r ((hJ_iff b r).mp (hsub hr)).1).2.1]))
      have hDv_pos : 0 < D v := Finset.prod_pos (fun r hr => by
        linarith [(hP_prop r (mem_powerset.mp (mem_filter.mp hvBt).1 hr)).2.1])
      exact hv_low.trans (div_le_div_of_nonneg_right
        (log_le_log (div_pos hYposR hDv_pos) (div_le_div_of_nonneg_left hYposR.le hpqu_pos hpqu_le)) hlogw_pos.le)
    exact hzInv m_par i j hij hmi0 hmj0 hlen_par hpi0_lo hpi0_hi hU_le hpar_upper hchild_lower a
  choose V_fn hV_card hV_ht hV_bd using hInv_each
  let Q_union : Finset ℚ := Jcand.biUnion (fun j => if hj : j ∈ Jcand then V_fn j hj else ∅)
  have hQ_card : Q_union.card ≤ N := by
    calc Q_union.card ≤ ∑ j ∈ Jcand, (if hj : j ∈ Jcand then V_fn j hj else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jcand, F := Finset.sum_le_sum (fun j hj => by simp only [hj, ↓reduceDIte]; exact hV_card j hj)
      _ = Jcand.card * F := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Mcand * F := Nat.mul_le_mul_right F hJcand_card
  let Vt : Finset ℚ := Q_union.filter ht
  refine ⟨Vt, (Finset.card_filter_le _ _).trans hQ_card, fun r hr => (mem_filter.mp hr).2, ?_⟩
  let R := w * exp ((i.1 : ℝ) * δl)
  let θ := exp δl - 1
  let W_inv : (j : Fin M) → j ∈ Jcand → ((ℕ × ℕ) × ℕ → Prop) := fun j hj t =>
    (¬∃ r ∈ V_fn j hj, al r t.1.1 ∧
      ((r.den * ∏ ℓ ∈ t.1.2.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10) ∧
    δ_edge * (μ / ((t.1.1 : ℝ) * t.1.2 * t.2)) <
      |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / t.2|
  let E_inv_j : (j : Fin M) → j ∈ Jcand → (Fin M → Finset ℕ) → Prop := fun j hj f =>
    ∃ p ∈ f i, ∃ u ∈ f j, W_inv j hj ((p, ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1), u)
  let E_inv : (Fin M → Finset ℕ) → Prop := fun f => ∃ j, ∃ hj : j ∈ Jcand, E_inv_j j hj f
  let E_hard : (Fin M → Finset ℕ) → Prop := fun f =>
    let p_i := ∏ q ∈ f i, q
    let qf := ∏ b : Fin M, if b = i then 1 else ∏ q ∈ f b, q
    ∃ r ∈ Q_union, ∃ h : ℕ, 1 ≤ h ∧ h ≤ qf ∧ (∀ t ∈ qf.primeFactors, h ≡ a t [MOD t]) ∧
      (let qA := ∏ t ∈ qf.primeFactors.filter (al r), t
       let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al r t), t)
       let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
       let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
       (H : ℝ) ≤ R * Z ^ 11 ∧ Seff / (H : ℝ) ≤ Z ^ 12 ∧ w ^ Cs ≤ Seff) ∧
      al r p_i ∧ ε < |(cnt (p_i * qf) : ℝ) / (μ / ((p_i : ℝ) * qf)) - 1|
  -- Step A: Coverage via reg_telescoping_edge + effective_guards_and_soft
  have hcover : ∀ f ∈ Sm,
      let u := Finset.univ.biUnion f
      u ∈ Reg → ¬(∃ r ∈ Vt, ∀ p ∈ u, Cs < e p → al r p) → err u → E_inv f ∨ E_hard f := by
    intro f hf; dsimp only
    set u := Finset.univ.biUnion f
    intro huReg hnotVt herr_u
    have huBt : u ∈ Bt := hBt_eq ▸ mem_image.mpr ⟨f, hf, rfl⟩
    have huT := (mem_filter.mp huReg).1
    have hu_prop := (mem_filter.mp huReg).2
    have hf_sub : ∀ b, f b ⊆ J b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).1
    have hf_card : ∀ b, (f b).card = m b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)).2
    have hSmall_K : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, w < (p : ℝ)) →
        Kstar ≤ log ((Y : ℝ) / (d : ℝ)) / log w →
        |(((Icc 1 Y).filter fun n => (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧
          ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card : ℝ) / (μ / (d : ℝ)) - 1| ≤ ε / 2 :=
      fun d hsq hdl hK => hSmall w Y d a hww0 hYpos hsq hdl (hKs_K0.trans hK)
    have htele := reg_telescoping_edge hw1 hwz hYpos hδl_pos hε hKs_k hKs0 hYz_gt hcx hc hx
      Qs P lab J m hP_prop hJ_iff hP_lt hJ_disj hJ_bds hbox_cx_le i hmi
      (hwK_lt_zα.trans_le hpi0_lo) a μ hμ_pos hSmall_K f0 f hf0 hf
      (lt_of_lt_of_le (by norm_num) (hBt_log_lower u huBt).1) hu_prop.1 (mem_filter.mp huT).2
      (fun p hp hep hgp => hu_prop.2.2.2.2 p hp (Or.inr ⟨hep, by dsimp only [L0, g, D, u]; linarith only [hgp]⟩))
      (by convert herr_u)
    obtain ⟨j, hmj1, hj_lo, hj_u0_le, hji, pi, hpi_fi, pj, hpj_fj, hpar_log_le, hbad_edge⟩ := htele
    have hj_cand : j ∈ Jcand := mem_filter.mpr ⟨mem_univ j, hmj1, hj_lo, by rwa [hf0_eq] at hj_u0_le⟩
    let q_par : ℕ := ∏ b : Fin M, if j < b ∧ b ≠ i then ∏ q ∈ f b, q else 1
    by_cases hEinv : E_inv f
    · exact Or.inl hEinv
    · right
      have hnot_W : ¬W_inv j hj_cand ((pi, q_par), pj) :=
        fun hw => hEinv ⟨j, hj_cand, pi, hpi_fi, pj, hpj_fj, hw⟩
      have hstruct : ∃ r ∈ V_fn j hj_cand, al r pi ∧
          ((r.den * ∏ ℓ ∈ q_par.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10 := by
        by_contra hn; exact hnot_W ⟨hn, hbad_edge⟩
      obtain ⟨r, hrV, hal_pi, hpar_bd⟩ := hstruct
      have hr_Q : r ∈ Q_union := mem_biUnion.mpr ⟨j, hj_cand, by simp only [hj_cand, ↓reduceDIte]; exact hrV⟩
      let qf : ℕ := ∏ b : Fin M, if b = i then 1 else ∏ q ∈ f b, q
      let e_rem : ℕ := ∏ b : Fin M, if b ≤ j then ∏ q ∈ f b, q else 1
      have hqf_split : qf = q_par * e_rem := by
        dsimp only [qf, q_par, e_rem]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro b _
        by_cases hbi : b = i
        · subst hbi; simp [not_le_of_gt hji]
        · by_cases hjb : j < b
          · simp [hbi, hjb, not_le_of_gt hjb]
          · simp [hbi, hjb, not_lt.mp hjb]
      let g_er : Fin M → Finset ℕ := fun b => if b = i then ∅ else f b
      have hg_er_sub : ∀ b, g_er b ⊆ J b := fun b => by dsimp only [g_er]; split_ifs <;> [exact empty_subset _; exact hf_sub b]
      have hqf_prod_eq : qf = ∏ b : Fin M, ∏ q ∈ g_er b, q := by
        dsimp only [qf, g_er]; apply Finset.prod_congr rfl; intro b _; split_ifs <;> simp
      have hqf_sq_pf := cofactor_prod_primeFactors J hJ_prime hJ_disj g_er hg_er_sub
      rw [← hqf_prod_eq] at hqf_sq_pf
      have hq_par_pos : 0 < q_par := Finset.prod_pos (fun b _ => by
        split_ifs
        · exact Finset.prod_pos (fun q hq => (hJ_prime b q (hf_sub b hq)).pos)
        · exact zero_lt_one)
      have he_rem_pos : 0 < e_rem := Finset.prod_pos (fun b _ => by
        split_ifs
        · exact Finset.prod_pos (fun q hq => (hJ_prime b q (hf_sub b hq)).pos)
        · exact zero_lt_one)
      have hfi_eq : f i = {pi} := by
        obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp ((hf_card i).trans hmi)
        have : pi = p0 := mem_singleton.mp (hp0 ▸ hpi_fi)
        rwa [← this] at hp0
      have hpi_prime : pi.Prime := hJ_prime i pi (hf_sub i hpi_fi)
      have hpi_R : R ≤ (pi : ℝ) := (hJ_bds i pi (hf_sub i hpi_fi)).1.le
      have hpi_qf_cop : qf.Coprime pi := by
        rw [Nat.coprime_comm, hpi_prime.coprime_iff_not_dvd]; intro hdvd
        have hmem : pi ∈ qf.primeFactors := Nat.mem_primeFactors.mpr ⟨hpi_prime, hdvd, hqf_sq_pf.1.ne_zero⟩
        rw [hqf_sq_pf.2] at hmem
        obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hmem
        have hbi : b ≠ i := by intro he; subst he; simp [g_er] at hpb
        exact Finset.disjoint_left.mp (hJ_disj hbi) (hg_er_sub b hpb) (hf_sub i hpi_fi)
      have hprod_u_eq : (∏ q ∈ u, q) = pi * qf := by
        have h1 : (∏ q ∈ u, q) = ∏ b : Fin M, ∏ q ∈ f b, q :=
          Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf_sub a) (hf_sub b))
        rw [h1, ← Finset.mul_prod_erase Finset.univ _ (mem_univ i), hfi_eq, Finset.prod_singleton]
        congr 1; dsimp only [qf]
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i), if_pos rfl, one_mul]
        exact Finset.prod_congr rfl (fun b hb => by rw [if_neg (mem_erase.mp hb).1])
      have hpi_qf_le_Y : pi * qf ≤ Y := hprod_u_eq ▸ (hBt_log_lower u huBt).2
      obtain ⟨h_crt, hh1, hh2, hh_mod⟩ := crt_exists_hit qf hqf_sq_pf.1 a
      let m_par : Fin M → ℕ := fun b => if j < b ∧ b ≠ i then m b else 0
      let S_j := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m_par b)
      have hq_par_mem : q_par ∈ (Fintype.piFinset fun b : Fin M => (J b).powersetCard (m_par b)).image
          (fun g => ∏ b, ∏ q ∈ g b, q) := by
        let gpar : Fin M → Finset ℕ := fun b => if j < b ∧ b ≠ i then f b else ∅
        refine mem_image.mpr ⟨gpar, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro b
          dsimp only [gpar, m_par]
          by_cases h : j < b ∧ b ≠ i
          · rw [if_pos h, if_pos h]; exact Fintype.mem_piFinset.mp hf b
          · rw [if_neg h, if_neg h]; exact mem_powersetCard.mpr ⟨Finset.empty_subset _, Finset.card_empty⟩
        · dsimp only [q_par, gpar]; apply Finset.prod_congr rfl; intro b _; split_ifs <;> simp only [Finset.prod_empty]
      have hS_ratio : S_j / (q_par : ℝ) ≤ Z := by
        have h1 := cofactor_scale_div_le hw0_pos hδl_pos J hJ_bds m_par q_par hq_par_mem
        have h2 : ((∑ b : Fin M, m_par b : ℕ) : ℝ) * δl ≤ 2 * c * x * log w :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum (fun b _ => by dsimp only [m_par]; split_ifs <;> omega))) hδl_pos.le).trans hbox_cx_le
        exact h1.trans ((exp_le_exp.mpr h2).trans hexpcx_le_Z)
      have he_le_Z : (e_rem : ℝ) ≤ Z := by
        have hpi_qp_pos : (0 : ℝ) < (pi : ℝ) * (q_par : ℝ) := by
          have : 0 < pi * q_par := Nat.mul_pos hpi_prime.pos hq_par_pos; exact_mod_cast this
        have he_le_div : (e_rem : ℝ) ≤ (Y : ℝ) / ((pi : ℝ) * (q_par : ℝ)) := by
          rw [le_div_iff₀ hpi_qp_pos]
          have h1 : (pi : ℝ) * (q_par : ℝ) * (e_rem : ℝ) ≤ (Y : ℝ) := by
            have : pi * q_par * e_rem ≤ Y := by rw [mul_assoc, ← hqf_split]; exact hpi_qf_le_Y
            exact_mod_cast this
          linarith only [h1]
        have hdiv_le_w : (Y : ℝ) / ((pi : ℝ) * (q_par : ℝ)) ≤ w ^ (2 * Kstar + 5) := by
          have h1 := (div_le_iff₀ hlogw_pos).mp hpar_log_le
          rw [rpow_def_of_pos hw0_pos]
          have h2 := exp_le_exp.mpr h1
          rwa [exp_log (div_pos hYposR hpi_qp_pos), mul_comm (2 * Kstar + 5)] at h2
        exact (he_le_div.trans hdiv_le_w).trans hwK_le_Z
      have hR1 : 1 ≤ R := hzα1.trans hpi0_lo
      have hgs := effective_guards_and_soft Y w R Z Cs a r pi q_par e_rem h_crt
        hw2 hR1 hZ2 hpi_prime hpi_R hq_par_pos he_rem_pos (hqf_split ▸ hqf_sq_pf.1)
        (hqf_split ▸ hpi_qf_cop) (hqf_split ▸ hpi_qf_le_Y) hh1 (hqf_split ▸ hh2)
        (hqf_split ▸ hh_mod) S_j hS_ratio he_le_Z (hV_ht j hj_cand r hrV).1 hpar_bd hal_pi
      rw [← hqf_split] at hgs
      have hhard_ge : w ^ Cs ≤ max ((r.den * ∏ t ∈ qf.primeFactors.filter (fun t => ¬al r t), t : ℕ) : ℝ)
          (|((((r.den : ℤ) * (h_crt : ℤ) - r.num) / (∏ t ∈ qf.primeFactors.filter (al r), t : ℕ) : ℤ) : ℝ)| / R) := by
        by_contra hlt
        obtain ⟨hden_s, hnum_s, hal_s⟩ := hgs.2.2 (not_le.mp hlt)
        apply hnotVt
        refine ⟨r, mem_filter.mpr ⟨hr_Q, hden_s, hnum_s⟩, ?_⟩
        intro ℓ hℓ hlarge
        apply hal_s ℓ _ hlarge
        have hu_pf := cofactor_prod_primeFactors J hJ_prime hJ_disj f hf_sub
        have hprod_eq : pi * qf = ∏ b : Fin M, ∏ q ∈ f b, q := by
          rw [← hprod_u_eq]; exact Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf_sub a) (hf_sub b))
        rw [hprod_eq, hu_pf.2]; exact hℓ
      have hfi_prod : (∏ q ∈ f i, q) = pi := by rw [hfi_eq, Finset.prod_singleton]
      refine ⟨r, hr_Q, h_crt, hh1, hh2, hh_mod, ⟨hgs.1, hgs.2.1, hhard_ge⟩, by rwa [hfi_prod], ?_⟩
      rw [hfi_prod]
      have hu_pf := cofactor_prod_primeFactors J hJ_prime hJ_disj f hf_sub
      have hprod_eq : pi * qf = ∏ b : Fin M, ∏ q ∈ f b, q := by
        rw [← hprod_u_eq]; exact Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono (hf_sub a) (hf_sub b))
      have hpf_u : (pi * qf).primeFactors = u := by rw [hprod_eq, hu_pf.2]
      have hDu_cast : ((pi : ℝ) * qf) = D u := by
        have h1 : ((pi * qf : ℕ) : ℝ) = ((∏ q ∈ u, q : ℕ) : ℝ) := by rw [hprod_u_eq]
        dsimp only [D]; push_cast at h1 ⊢; exact h1
      dsimp only [cnt, err] at herr_u ⊢
      rw [hpf_u, hDu_cast]
      exact herr_u
  -- Step B: Bound harmonic mass of E_inv ≤ (τ / 2) * boxMass
  have hEinv_mass : (∑ f ∈ Sm.filter E_inv, (D (Finset.univ.biUnion f))⁻¹) ≤
      (τ / 2) * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) := by
    have hsub : Sm.filter E_inv ⊆ Jcand.biUnion (fun j => if hj : j ∈ Jcand then Sm.filter (E_inv_j j hj) else ∅) := by
      intro f hf; obtain ⟨hfS, j, hj, hEj⟩ := mem_filter.mp hf
      exact mem_biUnion.mpr ⟨j, hj, by simp only [hj, ↓reduceDIte]; exact mem_filter.mpr ⟨hfS, hEj⟩⟩
    have hnn : ∀ f : Fin M → Finset ℕ, 0 ≤ (D (Finset.univ.biUnion f))⁻¹ := fun f =>
      inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    have hsum_le : (∑ f ∈ Sm.filter E_inv, (D (Finset.univ.biUnion f))⁻¹) ≤
        ∑ j ∈ Jcand, ∑ f ∈ (if hj : j ∈ Jcand then Sm.filter (E_inv_j j hj) else ∅),
          (D (Finset.univ.biUnion f))⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => hnn f)).trans
        (sum_biUnion_le_sum Jcand (fun j => if hj : j ∈ Jcand then Sm.filter (E_inv_j j hj) else ∅)
          (fun f => (D (Finset.univ.biUnion f))⁻¹) hnn)
    have heach : ∀ j ∈ Jcand,
        (∑ f ∈ (if hj : j ∈ Jcand then Sm.filter (E_inv_j j hj) else ∅), (D (Finset.univ.biUnion f))⁻¹) ≤
          σ_inv * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) := by
      intro j hj; simp only [hj, ↓reduceDIte]
      have hpb := pair_box_mass_bound J hJ_prime hJ_disj m i j (hJcand_lt_i j hj) hmi
        (mem_filter.mp hj).2.1 (W_inv j hj) σ_inv hσ_inv.le
        (fun b => if j < b ∧ b ≠ i then m b else 0) rfl (by
          refine le_trans (le_of_eq ?_) (hV_bd j hj)
          exact Finset.sum_congr (by ext t; simp only [mem_filter, W_inv, R]) (fun _ _ => rfl))
      refine le_trans (le_of_eq ?_) hpb
      exact Finset.sum_congr (by ext f; simp only [mem_filter, E_inv_j, Sm]) (fun _ _ => rfl)
    have hbox_nn : 0 ≤ ∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹ := Finset.sum_nonneg (fun f _ => hnn f)
    calc (∑ f ∈ Sm.filter E_inv, (D (Finset.univ.biUnion f))⁻¹)
        ≤ ∑ _j ∈ Jcand, σ_inv * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) :=
          hsum_le.trans (Finset.sum_le_sum heach)
      _ = (Jcand.card : ℝ) * σ_inv * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Mcand : ℝ) * σ_inv * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcand_card) hσ_inv.le) hbox_nn
      _ ≤ (τ / 2) * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) :=
          mul_le_mul_of_nonneg_right hσ_inv_budget hbox_nn
  -- Step C: Bound harmonic mass of E_hard ≤ (τ / 2) * boxMass via H3
  have hEhard_mass : (∑ f ∈ Sm.filter E_hard, (D (Finset.univ.biUnion f))⁻¹) ≤
      (τ / 2) * (∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹) := by
    have hsb_fibre : ∀ g ∈ Fintype.piFinset (fun b : Fin M => (J b).powersetCard (if b = i then 0 else m b)),
        (∑ p ∈ (J i).filter (fun p => E_hard (Function.update g i {p})), (p : ℝ)⁻¹) ≤
          (τ / 2) * (∑ p ∈ J i, (p : ℝ)⁻¹) := by
      intro g hg
      let qf : ℕ := ∏ b : Fin M, if b = i then 1 else ∏ q ∈ g b, q
      have hg_sub : ∀ b, g b ⊆ J b := fun b => (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) b)).1
      have hgi : g i = ∅ := Finset.card_eq_zero.mp (by
        have h1 := (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) i)).2
        simpa only [↓reduceIte] using h1)
      have hqf_eq : qf = ∏ b : Fin M, ∏ q ∈ g b, q := by
        dsimp only [qf]; apply Finset.prod_congr rfl; intro b _
        split_ifs with hbi
        · subst hbi; simp [hgi]
        · rfl
      have hqf_sq_pf := cofactor_prod_primeFactors J hJ_prime hJ_disj g hg_sub
      rw [← hqf_eq] at hqf_sq_pf
      have hqf_large : ∀ t ∈ qf.primeFactors, w < (t : ℝ) := by
        intro t ht; rw [hqf_sq_pf.2] at ht
        obtain ⟨b, _, htb⟩ := mem_biUnion.mp ht
        exact (hP_prop t ((hJ_iff b t).mp (hg_sub b htb)).1).2.1
      have hJi_eq : J i = (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊) := J_eq_primeBin w δl i.1
      have hJi_geom : ∀ p ∈ J i, qf.Coprime p ∧ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * qf)) / log w := by
        intro p hp
        have hp_prime := hJ_prime i p hp
        have hcop : qf.Coprime p := by
          rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]; intro hdvd
          have hmem : p ∈ qf.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hqf_sq_pf.1.ne_zero⟩
          rw [hqf_sq_pf.2] at hmem
          obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hmem
          have hbi : b ≠ i := by intro he; subst he; simp [hgi] at hpb
          exact Finset.disjoint_left.mp (hJ_disj hbi) (hg_sub b hpb) hp
        let f_p := Function.update g i {p}
        have hf_p : f_p ∈ Sm := by
          rw [Fintype.mem_piFinset]; intro b
          by_cases hbi : b = i
          · subst hbi; simp only [f_p, Function.update_self, hmi, mem_powersetCard,
              Finset.singleton_subset_iff, Finset.card_singleton, and_true]; exact hp
          · have h1 := Fintype.mem_piFinset.mp hg b
            simp only [hbi, ↓reduceIte] at h1
            simp only [f_p, Function.update_of_ne hbi]; exact h1
        have hv_Bt : Finset.univ.biUnion f_p ∈ Bt := hBt_eq ▸ mem_image.mpr ⟨f_p, hf_p, rfl⟩
        have hD_fp : D (Finset.univ.biUnion f_p) = (p : ℝ) * (qf : ℝ) := by
          dsimp only [D]
          rw [Finset.prod_biUnion (fun a _ b _ hab => (hJ_disj hab).mono
            (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf_p) a)).1
            (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf_p) b)).1)]
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
          simp only [f_p, Function.update_self, Finset.prod_singleton]
          congr 1; rw [hqf_eq]; push_cast
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i), hgi, Finset.prod_empty, one_mul]
          exact Finset.prod_congr rfl (fun b hb => by simp [Function.update_of_ne (mem_erase.mp hb).1])
        refine ⟨hcop, by rw [← hD_fp]; exact (hBt_log_lower _ hv_Bt).1⟩
      let badP := (J i).filter (fun p => E_hard (Function.update g i {p}))
      have hbadP_sub : badP ⊆ Q_union.biUnion (fun r =>
          if ∃ h : ℕ, 1 ≤ h ∧ h ≤ qf ∧ (∀ t ∈ qf.primeFactors, h ≡ a t [MOD t]) ∧
              (let qA := ∏ t ∈ qf.primeFactors.filter (al r), t
               let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al r t), t)
               let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
               let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
               (H : ℝ) ≤ R * Z ^ 11 ∧ Seff / (H : ℝ) ≤ Z ^ 12 ∧ w ^ Cs ≤ Seff)
          then (J i).filter (fun p => al r p ∧ ε < |(cnt (p * qf) : ℝ) / (μ / ((p : ℝ) * qf)) - 1|)
          else ∅) := by
        intro p hp
        obtain ⟨hpJ, r, hrQ, h, hh1, hh2, hh_mod, hguard, hal_p, herr_p⟩ := mem_filter.mp hp
        have hqf_upd : (∏ b : Fin M, if b = i then 1 else ∏ q ∈ Function.update g i {p} b, q) = qf := by
          dsimp only [qf]; apply Finset.prod_congr rfl; intro b _
          split_ifs with hbi <;> [rfl; simp [Function.update_of_ne hbi]]
        have hpi_upd : (∏ q ∈ Function.update g i {p} i, q) = p := by simp
        rw [hqf_upd] at hh2 hh_mod hguard herr_p
        rw [hpi_upd] at hal_p herr_p
        rw [mem_biUnion]; refine ⟨r, hrQ, ?_⟩
        rw [if_pos ⟨h, hh1, hh2, hh_mod, hguard⟩]
        exact mem_filter.mpr ⟨hpJ, hal_p, herr_p⟩
      have hbad_card : (badP.card : ℝ) ≤ σ_hard * (Q_union.card : ℝ) * ((J i).card : ℝ) := by
        have h1 : badP.card ≤ ∑ r ∈ Q_union,
            (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ qf ∧ (∀ t ∈ qf.primeFactors, h ≡ a t [MOD t]) ∧
                (let qA := ∏ t ∈ qf.primeFactors.filter (al r), t
                 let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al r t), t)
                 let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
                 let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
                 (H : ℝ) ≤ R * Z ^ 11 ∧ Seff / (H : ℝ) ≤ Z ^ 12 ∧ w ^ Cs ≤ Seff)
            then (J i).filter (fun p => al r p ∧ ε < |(cnt (p * qf) : ℝ) / (μ / ((p : ℝ) * qf)) - 1|)
            else ∅).card := (Finset.card_le_card hbadP_sub).trans Finset.card_biUnion_le
        have h2 : (badP.card : ℝ) ≤ ∑ _r ∈ Q_union, σ_hard * ((J i).card : ℝ) := by
          refine (Nat.cast_le.mpr h1).trans ?_
          rw [Nat.cast_sum]
          apply Finset.sum_le_sum; intro r _
          split_ifs with hex
          · obtain ⟨h, hh1, hh2, hh_mod, hH, hRat, hCs_le⟩ := hex
            have hH3 := hzHard R θ a qf r h hqf_sq_pf.1 hpi0_lo hexp_ge hexp_le hqf_large
              (hJi_eq ▸ hJi_geom) hh1 hh2 hh_mod hH hRat hCs_le
            simpa only [← hJi_eq] using hH3
          · simp only [Finset.card_empty, Nat.cast_zero]; positivity
        calc (badP.card : ℝ) ≤ ∑ _r ∈ Q_union, σ_hard * ((J i).card : ℝ) := h2
          _ = σ_hard * (Q_union.card : ℝ) * ((J i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hRpos : 0 < R := by positivity
      have hθ_pos : 0 ≤ θ := by linarith only [hx, hexp_ge]
      have hθ_le1 : θ ≤ 1 := hexp_le.trans hx1
      have htop_pos : 0 < (1 + θ) * R := mul_pos (by linarith only [hθ_pos]) hRpos
      have hup : (∑ p ∈ badP, (p : ℝ)⁻¹) ≤ (badP.card : ℝ) / R := by
        calc (∑ p ∈ badP, (p : ℝ)⁻¹) ≤ ∑ _p ∈ badP, R⁻¹ :=
              Finset.sum_le_sum (fun p hp => (inv_le_inv₀ (hRpos.trans (hJ_bds i p (mem_filter.mp hp).1).1) hRpos).mpr
                (hJ_bds i p (mem_filter.mp hp).1).1.le)
          _ = (badP.card : ℝ) / R := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hlo : ((J i).card : ℝ) / ((1 + θ) * R) ≤ ∑ p ∈ J i, (p : ℝ)⁻¹ := by
        calc ((J i).card : ℝ) / ((1 + θ) * R) = ∑ _p ∈ J i, ((1 + θ) * R)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ ∑ p ∈ J i, (p : ℝ)⁻¹ := by
              apply Finset.sum_le_sum; intro p hp
              have hpb := hJ_bds i p hp
              have heq : (1 + θ) * R = w * exp (((i.1 + 1 : ℕ) : ℝ) * δl) := by
                dsimp only [θ, R]; push_cast; rw [add_mul (i.1 : ℝ) 1 δl, one_mul, exp_add]; ring
              exact (inv_le_inv₀ htop_pos (hRpos.trans hpb.1)).mpr (heq.symm ▸ hpb.2)
      have hbudget : 2 * (σ_hard * (Q_union.card : ℝ)) ≤ τ / 2 := by
        have hQN : (Q_union.card : ℝ) ≤ (N : ℝ) + 1 := by
          have : (Q_union.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQ_card
          linarith only [this]
        have h1 := mul_le_mul_of_nonneg_left hQN (by positivity : 0 ≤ 2 * σ_hard)
        have h2 : 2 * σ_hard * ((N : ℝ) + 1) = τ / 2 := by
          have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
          dsimp only [σ_hard]
          rw [mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hN1]
          ring
        linarith only [h1, h2]
      have hJi_nn : 0 ≤ ∑ p ∈ J i, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      have h1θ : (1 + θ : ℝ) ≠ 0 := by linarith only [hθ_pos]
      have hσQ_nn : 0 ≤ σ_hard * (Q_union.card : ℝ) := mul_nonneg hσ_hard.le (Nat.cast_nonneg _)
      have hbadP_bd : (∑ p ∈ badP, (p : ℝ)⁻¹) ≤ (τ / 2) * (∑ p ∈ J i, (p : ℝ)⁻¹) := by
        calc (∑ p ∈ badP, (p : ℝ)⁻¹)
            ≤ (badP.card : ℝ) / R := hup
          _ ≤ (σ_hard * (Q_union.card : ℝ) * ((J i).card : ℝ)) / R := div_le_div_of_nonneg_right hbad_card hRpos.le
          _ = (σ_hard * (Q_union.card : ℝ)) * (1 + θ) * (((J i).card : ℝ) / ((1 + θ) * R)) := by
              have hdiv : (1 + θ) * (((J i).card : ℝ) / ((1 + θ) * R)) = ((J i).card : ℝ) / R := by
                rw [← mul_div_assoc, mul_div_mul_left ((J i).card : ℝ) R h1θ]
              rw [mul_assoc (σ_hard * (Q_union.card : ℝ)), hdiv, mul_div_assoc]
          _ ≤ (σ_hard * (Q_union.card : ℝ)) * (1 + θ) * (∑ p ∈ J i, (p : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hlo (mul_nonneg hσQ_nn (by linarith only [hθ_pos]))
          _ ≤ (σ_hard * (Q_union.card : ℝ)) * 2 * (∑ p ∈ J i, (p : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hθ_le1]) hσQ_nn) hJi_nn
          _ ≤ (τ / 2) * (∑ p ∈ J i, (p : ℝ)⁻¹) := by nlinarith only [hbudget, hJi_nn]
      exact hbadP_bd
    have hsb := singleton_box_mass_bound J hJ_disj m i hmi E_hard (τ / 2) (by positivity) (fun g hg => by
      refine le_trans (le_of_eq ?_) (hsb_fibre g hg)
      exact Finset.sum_congr (by ext p; simp only [mem_filter]) (fun _ _ => rfl))
    refine le_trans (le_of_eq ?_) hsb
    exact Finset.sum_congr (by ext f; simp only [mem_filter, Sm]) (fun _ _ => rfl)
  -- Step D: Combine
  have hLHS_le : (∑ u ∈ Reg.filter (fun u => u.val.map lab = t ∧
        ¬(∃ r ∈ Vt, ∀ p ∈ u, Cs < e p → al r p) ∧ err u), (D u)⁻¹) ≤
      (∑ f ∈ Sm.filter E_inv, (D (Finset.univ.biUnion f))⁻¹) +
      (∑ f ∈ Sm.filter E_hard, (D (Finset.univ.biUnion f))⁻¹) := by
    let LHS_set := Reg.filter (fun u => u.val.map lab = t ∧
      ¬(∃ r ∈ Vt, ∀ p ∈ u, Cs < e p → al r p) ∧ err u)
    have hsub : LHS_set ⊆ (Sm.filter (fun f => E_inv f ∨ E_hard f)).image (fun f => Finset.univ.biUnion f) := by
      intro u hu
      obtain ⟨huReg, huMap, hnotVt, herr_u⟩ := mem_filter.mp hu
      have huBt : u ∈ Bt := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp huReg).1).1, huMap⟩
      obtain ⟨f, hf, rfl⟩ := mem_image.mp (hBt_eq ▸ huBt)
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hcover f hf huReg hnotVt herr_u⟩, rfl⟩
    have hnn : ∀ u : Finset ℕ, 0 ≤ (D u)⁻¹ := fun u =>
      inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    calc (∑ u ∈ LHS_set, (D u)⁻¹)
        ≤ ∑ u ∈ (Sm.filter (fun f => E_inv f ∨ E_hard f)).image (fun f => Finset.univ.biUnion f), (D u)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
      _ = ∑ f ∈ Sm.filter (fun f => E_inv f ∨ E_hard f), (D (Finset.univ.biUnion f))⁻¹ :=
          Finset.sum_image (hSm_inj.mono (by intro f hf; exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hf)).1))
      _ = ∑ f ∈ Sm.filter E_inv ∪ Sm.filter E_hard, (D (Finset.univ.biUnion f))⁻¹ := by rw [Finset.filter_or]
      _ ≤ (∑ f ∈ Sm.filter E_inv, (D (Finset.univ.biUnion f))⁻¹) +
          (∑ f ∈ Sm.filter E_hard, (D (Finset.univ.biUnion f))⁻¹) :=
          sum_union_le_real _ _ (fun f => (D (Finset.univ.biUnion f))⁻¹) (fun f => hnn _)
  have hRHS_eq : (∑ v ∈ Bt, (D v)⁻¹) = ∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹ := by
    rw [hBt_eq, Finset.sum_image hSm_inj]
  have hLHS_goal : (∑ u ∈ Reg.filter (fun u => u.val.map lab = t ∧
        ¬(∃ r ∈ Vt, ∀ p ∈ u, Cs < e p → al r p) ∧ err u), (D u)⁻¹) ≤
      τ * ∑ f ∈ Sm, (D (Finset.univ.biUnion f))⁻¹ := by
    linarith only [hLHS_le, hEinv_mass, hEhard_mass]
  rw [hRHS_eq]
  refine (le_of_eq (Finset.sum_congr (by ext u; simp only [mem_filter, lab, e, al, err, D]) (fun _ _ => rfl))).trans hLHS_goal

end

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
