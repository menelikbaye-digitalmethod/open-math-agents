import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @carterleffen

/-!
# Four-pillar reduction of the inverse-box rational covering theorem

Reduce the inverse-box rational covering bound for witnessing bad edges to four independent pillars:
1. `H1`: complex-curve rich primitive integer line extraction from bivariate vanishing polynomials,
2. `H2`: prime-bin rational list cardinality, Siegel-lemma auxiliary polynomial, and bad line incidence,
3. `H3`: dense initial cofactor cell extraction under excess harmonic witness mass,
4. `H4`: sampling, frozen-sieve replacement, and refinement extracting rich nonstructured cofactor points.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (S M : ℝ) (X : Finset (ℤ × ℤ)),
 P ≠ 0 → P.totalDegree ≤ D → 0 ≤ S → 1 ≤ M →
 (∀ v ∈ X, 0 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ S ∧ 0 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ S) →
 (∀ v ∈ X, MvPolynomial.eval ![v.1, v.2] P = 0) →
 Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) →
 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) + (D : ℝ) * M < (X.card : ℝ) →
 ∃ (d : ℕ) (m b : ℤ) (Y : Finset (ℤ × ℤ)),
  0 < d ∧ Nat.Coprime m.natAbs d ∧ Y ⊆ X ∧ M < (Y.card : ℝ) ∧
  (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b) ∧
  (d : ℝ) ≤ 2 * S / (Y.card : ℝ) ∧ |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) ∧
  |(b : ℝ)| ≤ 4 * S ^ 2 / (Y.card : ℝ)

def H2 : Prop := ∀ η α c : ℝ, 0 < η → 0 < α → 0 < c → ∀ᶠ z : ℝ in atTop,
 let Z := exp (log z / log (log z))
 ∀ R θ S : ℝ, z ^ α ≤ R → R ≤ z ^ ((1 : ℝ) / 100) → η ≤ θ → θ ≤ 1 → 0 ≤ S → S ≤ z ^ 3 →
  let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  0 < P.card ∧
  (∀ a : ℕ → ℤ, ∃ V : Finset ℚ, V.card ≤ ⌈2 / c ^ 2⌉₊ ∧
   ∀ r : ℚ, r ∈ V ↔ |(r.num : ℝ)| ≤ S * R * Z ^ 10 ∧ (r.den : ℝ) ≤ R * Z ^ 10 ∧
    c * (P.card : ℝ) ≤ ((P.filter fun p => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)).card : ℝ)) ∧
  (∀ (a : ℕ → ℤ) (T : ℕ → Finset ℤ),
   (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6 →
   (∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.totalDegree ≤ ⌊R / (log z) ^ 2⌋₊ ∧
    ∀ x y : ℤ, 0 ≤ (x : ℝ) → (x : ℝ) ≤ S → 0 ≤ (y : ℝ) → (y : ℝ) ≤ S →
     c * (P.card : ℝ) ≤ ((P.filter fun p => ∃ s ∈ T p, (y : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (x : ZMod p)).card : ℝ) →
     MvPolynomial.eval ![x, y] Q = 0) ∧
   (∀ (d : ℕ) (m b : ℤ) (Y : Finset (ℤ × ℤ)), 0 < d → Nat.Coprime m.natAbs d → (d : ℝ) ≤ R * Z ^ 10 →
    (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b ∧ 0 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ S ∧ 0 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ S) →
    Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)) → z ^ ((93 : ℝ) / 100) ≤ (Y.card : ℝ) →
    let r : ℚ := (b : ℚ) / (d : ℚ)
    (∑ p ∈ P.filter (fun p => p ∣ d ∨ (r.den : ZMod p) * (a p : ZMod p) ≠ (r.num : ZMod p)),
     ((Y.filter fun v => ∃ s ∈ T p, (v.2 : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (v.1 : ZMod p)).card : ℝ)) ≤
    (c / 2) * (P.card : ℝ) * (Y.card : ℝ)))

def H3 : Prop := ∀ C1 σ α x : ℝ, 0 ≤ C1 → 0 < σ → 0 < α → 0 < x → x ≤ 1 →
 ∀ᶠ z : ℝ in atTop,
  let L := log z; let w := L / (log L) ^ 2; let B := L / log w; let Z := exp (L / log L)
  let M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
  let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
  let J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  ∀ (m : Fin M → ℕ) (i j : Fin M) (a : ℕ → ℕ) (W : (ℕ × ℕ) → ℕ → Prop),
   ((∑ b, m b : ℕ) : ℝ) ≤ C1 * log B →
   let Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
   let S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
   z ^ α ≤ w * exp ((i.1 : ℝ) * δl) →
   σ * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹) <
     ∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter (fun t => W t.1 t.2), ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹ →
   ∃ (C : Finset ℕ) (q0 : ℕ) (Qplus : ℝ) (hit : ℕ → ℕ),
    C ⊆ Q ∧ q0 ∈ C ∧ S / Z ≤ (C.card : ℝ) ∧
    (σ / 16) * (((J i ×ˢ C).card : ℝ) * ((J j).card : ℝ)) ≤
      ((((J i ×ˢ C) ×ˢ J j).filter fun t => W t.1 t.2).card : ℝ) ∧
    (∀ q ∈ C, 0 < q ∧ Squarefree q ∧ (q : ℝ) ≤ Qplus ∧ Qplus ≤ (1 + x) * (q : ℝ) ∧
      1 ≤ hit q ∧ hit q ≤ q ∧ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) ∧
      q ≡ q0 [MOD M0] ∧ hit q ≡ hit q0 [MOD M0])

def H4 : Prop := ∀ K α δ β : ℝ, 0 ≤ K → 0 < α → 0 < δ → 0 < β → β ≤ 1 →
 ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ 1 ∧ ∀ x : ℝ, 0 < x → x ≤ x0 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2; let Z := exp (L / log L)
  let Qs := Nat.primesLE ⌊w⌋₊; let M0 := ∏ p ∈ Qs, p; let μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  ∀ (R U θ Qplus S : ℝ) (C : Finset ℕ) (q0 : ℕ) (a hit : ℕ → ℕ) (ns : ℕ → ℕ → Prop),
   z ^ α ≤ R → w ≤ U → U ≤ w ^ K → x / 4 ≤ θ → θ ≤ x →
   let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
   let Uset := (Nat.primesLE ⌊(1 + θ) * U⌋₊) \ (Nat.primesLE ⌊U⌋₊)
   q0 ∈ C → 0 < q0 → S / Z ≤ (C.card : ℝ) →
   (∀ q ∈ C, Squarefree q ∧ (q : ℝ) ≤ S ∧ (q : ℝ) ≤ Qplus ∧ Qplus ≤ (1 + x) * (q : ℝ) ∧
    1 ≤ hit q ∧ hit q ≤ q ∧ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) ∧ q ≡ q0 [MOD M0] ∧ hit q ≡ hit q0 [MOD M0]) →
   (∀ p ∈ P, ∀ u ∈ Uset, p.Coprime u ∧ ∀ q ∈ C, q.Coprime p ∧ q.Coprime u ∧
    (∀ t ∈ Qs, (p * q).Coprime t) ∧ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w) →
   let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
   β * (((P ×ˢ C).card : ℝ) * (Uset.card : ℝ)) ≤ ((((P ×ˢ C) ×ˢ Uset).filter fun t =>
    ns t.1.1 t.1.2 ∧ δ * (μ / ((t.1.1 : ℝ) * t.1.2 * t.2)) < |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / t.2|).card : ℝ) →
   ∃ (T : ℕ → Finset ℤ) (D : Finset ℕ), D ⊆ C ∧ S / Z ^ 4 ≤ (D.card : ℝ) ∧
    (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / L ^ 6 ∧
    ∀ q ∈ D, c * (P.card : ℝ) ≤ ((P.filter fun p => ns p q ∧ ∃ s ∈ T p, (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p)).card : ℝ)

section

private lemma log_le_rpow_div {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith only [h1]

private lemma tendsto_w_atTop :
    Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16] with z hz
  have hL : 0 < log z := by linarith only [hz]
  have hlogL : 0 < log (log z) := log_pos (by linarith only [hz])
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : (log (log z)) ^ 2 ≤ 16 * (log z) ^ ((1 : ℝ) / 2) := by
    have h1 : (log (log z)) ^ 2 ≤ ((log z) ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogL.le hle 2
    calc (log (log z)) ^ 2 ≤ 16 * ((log z) ^ ((1 : ℝ) / 4)) ^ 2 := by linarith only [h1]
      _ = 16 * (log z) ^ ((1 : ℝ) / 2) := by
        rw [← rpow_natCast ((log z) ^ ((1 : ℝ) / 4)) 2, ← rpow_mul hL.le]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos hlogL)]
  calc 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (log (log z)) ^ 2
      ≤ 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (16 * (log z) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = (log z) ^ ((1 : ℝ) / 2) * (log z) ^ ((1 : ℝ) / 2) := by ring
    _ = log z := by rw [← rpow_add hL]; norm_num

private lemma eventual_inverse_scales (C1 C2 x : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    ∀ᶠ z : ℝ in atTop,
      let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2
      let B := L / log w; let Z := exp (L / log L)
      let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
      2 ≤ z ∧ 1 ≤ L ∧ 2 ≤ w ∧ w < z ∧ 1 ≤ log w ∧ 1 ≤ B ∧ B ≤ L ∧
      2 ≤ Z ∧ Z ≤ z ^ ((1 : ℝ) / 100) ∧ 1 ≤ M ∧ 0 < δl ∧
      x / 4 ≤ exp δl - 1 ∧ exp δl - 1 ≤ x ∧
      (1 + x) ^ (C1 * log B) ≤ z ^ ((1 : ℝ) / 10) ∧
      (Y : ℝ) ≤ z ^ 2 ∧ z ^ ((19 : ℝ) / 10) ≤ (Y : ℝ) ∧
      w ^ C2 ≤ z ^ ((1 : ℝ) / 100) ∧
      728 < z ^ ((19 : ℝ) / 75) ∧ 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
  have htL : Tendsto log atTop atTop := tendsto_log_atTop
  have htLL : Tendsto (fun z : ℝ => log (log z)) atTop atTop := htL.comp htL
  have ht_L_div_LL : Tendsto (fun z : ℝ => log z / log (log z)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_w_atTop
    filter_upwards [htLL.eventually_ge_atTop 1, htL.eventually_ge_atTop 1] with z hLL hL
    exact div_le_div_of_nonneg_left (by linarith only [hL]) (by linarith only [hLL]) (by nlinarith only [hLL])
  have ht_LL_div_L : Tendsto (fun z : ℝ => log (log z) / log z) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htLL
    refine h0.congr' ?_
    filter_upwards [htL.eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, pow_one, exp_neg, exp_log hz, div_eq_mul_inv]
  have ht_L2_div_z01 : Tendsto (fun z : ℝ => (log z) ^ 2 / z ^ ((1 : ℝ) / 10)) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (htL.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10))
    have h1 := h0.const_mul 100
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, exp_neg]
    rw [rpow_def_of_pos hz, div_eq_mul_inv]
    have heq : 1 * 10⁻¹ * log z = log z * (1 * 10⁻¹) := by ring
    rw [heq]; ring
  filter_upwards [
    eventually_ge_atTop (16 : ℝ),
    htL.eventually_ge_atTop (max 16 (4 * log (1 + x) + 4)),
    htLL.eventually_ge_atTop 100,
    tendsto_w_atTop.eventually_ge_atTop 4,
    ht_L_div_LL.eventually_ge_atTop (log 2 + 1),
    ht_LL_div_L.eventually (eventually_le_nhds (by positivity : 0 < (1 : ℝ) / (100 * (C1 + C2 + 1)))),
    ht_L2_div_z01.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 75)).eventually_gt_atTop 728,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).eventually_ge_atTop 4
  ] with z hz16 hL_ge hLL100 hw4 hZ_ge hLL_L hL2z h728 h4z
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
  have hLL_pos : 0 < log L := by linarith only [hLL100]
  have hw_pos : 0 < w := by linarith only [hw4]
  have hlogw1 : 1 ≤ log w := by
    have : exp 1 ≤ w := by linarith only [hw4, exp_one_lt_d9]
    simpa [log_exp] using log_le_log (exp_pos 1) this
  have hlogw_pos : 0 < log w := by linarith only [hlogw1]
  have hw_le_L : w ≤ L := div_le_self hL_pos.le (by nlinarith only [hLL100])
  have hL_lt_z : L < z := by linarith only [Real.log_le_sub_one_of_pos hz_pos]
  have hw_lt_z : w < z := hw_le_L.trans_lt hL_lt_z
  have hlogw_le_LL : log w ≤ log L := log_le_log hw_pos hw_le_L
  have hB_le_L : B ≤ L := div_le_self hL_pos.le hlogw1
  have hB1 : 1 ≤ B := by
    rw [one_le_div hlogw_pos]
    have hLL_le_L0 : log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hL_pos]
    exact hlogw_le_LL.trans hLL_le_L0
  have hZ2 : 2 ≤ Z := by
    have h1 : log 2 ≤ L / log L := by linarith only [hZ_ge]
    simpa [exp_log (by norm_num : (0 : ℝ) < 2)] using exp_le_exp.mpr h1
  have hZ_le : Z ≤ z ^ ((1 : ℝ) / 100) := by
    rw [rpow_def_of_pos hz_pos]
    apply exp_le_exp.mpr
    rw [div_le_iff₀ hLL_pos]
    have : L ≤ (1 / 100) * L * log L := by nlinarith only [hL_pos, hLL100]
    linarith only [this]
  have hlog1x_pos : 0 < log (1 + x) := log_pos (by linarith only [hx])
  have hlog1x_le : log (1 + x) ≤ 1 := by
    have h1 : 1 + x ≤ exp 1 := by linarith only [hx1, add_one_le_exp (1 : ℝ)]
    simpa [log_exp] using log_le_log (by linarith only [hx]) h1
  have hLL_le_L : 100 * (C1 + C2 + 1) * log L ≤ L := by
    have h1 := (div_le_div_iff₀ hL_pos (by positivity : 0 < 100 * (C1 + C2 + 1))).mp hLL_L
    linarith only [h1]
  have hlogzw_ge : log (1 + x) ≤ log (z / w) := by
    rw [log_div hz_pos.ne' hw_pos.ne']
    change log (1 + x) ≤ L - log w
    have hL4 : 4 * log (1 + x) + 4 ≤ L := (le_max_right _ _).trans hL_ge
    have h100 : 100 * log L ≤ L := by
      have hc : (100 : ℝ) ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc hLL_pos.le).trans hLL_le_L
    linarith only [hlogw_le_LL, h100, hL4, hlog1x_pos]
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
  have hlogB_le_LL : log B ≤ log L := log_le_log (by linarith only [hB1]) hB_le_L
  have hinfl_le : (1 + x) ^ (C1 * log B) ≤ z ^ ((1 : ℝ) / 10) := by
    rw [rpow_def_of_pos (by linarith only [hx]), rpow_def_of_pos hz_pos]
    apply exp_le_exp.mpr
    have h0 : 0 ≤ C1 * log B := mul_nonneg hC1 (log_nonneg hB1)
    have h1 : log (1 + x) * (C1 * log B) ≤ C1 * log L := by
      calc log (1 + x) * (C1 * log B) ≤ 1 * (C1 * log B) := mul_le_mul_of_nonneg_right hlog1x_le h0
        _ = C1 * log B := one_mul _
        _ ≤ C1 * log L := mul_le_mul_of_nonneg_left hlogB_le_LL hC1
    have h2 : 10 * C1 * log L ≤ L := by
      have hc : 10 * C1 ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc hLL_pos.le).trans hLL_le_L
    linarith only [h1, h2]
  have hY_le : (Y : ℝ) ≤ z ^ 2 := by
    have h1 : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
    exact h1.trans (div_le_self (sq_nonneg z) (by nlinarith only [hL16]))
  have hY_ge : z ^ ((19 : ℝ) / 10) ≤ (Y : ℝ) := by
    have h1 : 4 * L ^ 2 ≤ z ^ ((1 : ℝ) / 10) := by
      have := (div_le_iff₀ (rpow_pos_of_pos hz_pos _)).mp hL2z
      linarith only [this]
    have h2 : 4 * z ^ ((19 : ℝ) / 10) ≤ z ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
      calc 4 * z ^ ((19 : ℝ) / 10) * L ^ 2
          = z ^ ((19 : ℝ) / 10) * (4 * L ^ 2) := by ring
        _ ≤ z ^ ((19 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) := by gcongr
        _ = z ^ ((19 : ℝ) / 10 + (1 : ℝ) / 10) := (rpow_add hz_pos _ _).symm
        _ = z ^ 2 := by norm_num
    have h3 : 1 ≤ z ^ ((19 : ℝ) / 10) := one_le_rpow (by linarith only [hz16]) (by norm_num)
    have h4 : z ^ 2 / L ^ 2 - 1 ≤ (Y : ℝ) := by linarith only [Nat.lt_floor_add_one (z ^ 2 / L ^ 2)]
    linarith only [h2, h3, h4]
  have hwC2_le : w ^ C2 ≤ z ^ ((1 : ℝ) / 100) := by
    rw [rpow_def_of_pos hw_pos, rpow_def_of_pos hz_pos]
    apply exp_le_exp.mpr
    have h1 : log w * C2 ≤ C2 * log L := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlogw_le_LL hC2
    have h2 : 100 * C2 * log L ≤ L := by
      have hc : 100 * C2 ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc hLL_pos.le).trans hLL_le_L
    linarith only [h1, h2]
  have h4z_le : 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
    calc 4 * z ^ ((1 : ℝ) / 100)
        ≤ z ^ ((9 : ℝ) / 100) * z ^ ((1 : ℝ) / 100) := by gcongr
      _ = z ^ ((9 : ℝ) / 100 + (1 : ℝ) / 100) := (rpow_add hz_pos _ _).symm
      _ = z ^ ((1 : ℝ) / 10) := by norm_num
  exact ⟨by linarith only [hz16], by linarith only [hL16], by linarith only [hw4], hw_lt_z,
    hlogw1, hB1, hB_le_L, hZ2, hZ_le, hM1, hδl_pos, hexp_ge, hexp_le, hinfl_le, hY_le, hY_ge,
    hwC2_le, h728, h4z_le⟩

private lemma prime_mem_primesLE_iff (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    p ∈ Nat.primesLE ⌊x⌋₊ ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [Nat.mem_primesLE, Nat.le_floor_iff hx, and_comm]

private lemma mem_J_bounds {w δl : ℝ} (hw : 0 < w) (b : ℕ) (p : ℕ) :
    p ∈ Nat.primesLE ⌊w * exp (((b + 1 : ℕ) : ℝ) * δl)⌋₊ \
        Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ ↔
      p.Prime ∧ w * exp ((b : ℝ) * δl) < (p : ℝ) ∧
        (p : ℝ) ≤ w * exp (((b + 1 : ℕ) : ℝ) * δl) := by
  have hlo : 0 ≤ w * exp ((b : ℝ) * δl) := by positivity
  have hhi : 0 ≤ w * exp (((b + 1 : ℕ) : ℝ) * δl) := by positivity
  simp only [Finset.mem_sdiff, prime_mem_primesLE_iff _ hhi, prime_mem_primesLE_iff _ hlo]
  constructor
  · rintro ⟨⟨hp, h2⟩, hnot⟩
    refine ⟨hp, ?_, h2⟩
    by_contra hle; exact hnot ⟨hp, not_lt.mp hle⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨hp, h2⟩, fun h => not_lt.mpr h.2 h1⟩

private lemma J_eq_primeBin (w δl : ℝ) (b : ℕ) :
    Nat.primesLE ⌊w * exp (((b + 1 : ℕ) : ℝ) * δl)⌋₊ \
      Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ =
    Nat.primesLE ⌊(1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))⌋₊ \
      Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ := by
  have heq : (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl)) =
      w * exp (((b + 1 : ℕ) : ℝ) * δl) := by
    calc (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))
        = w * (exp ((b : ℝ) * δl) * exp δl) := by ring
      _ = w * exp ((b : ℝ) * δl + δl) := by rw [← exp_add]
      _ = w * exp (((b + 1 : ℕ) : ℝ) * δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [heq]

private lemma J_pairwise_disjoint {M : ℕ} {w δl : ℝ} (hw : 0 < w) (hδl : 0 < δl) :
    Pairwise fun a b : Fin M =>
      Disjoint
        (Nat.primesLE ⌊w * exp (((a.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((a.1 : ℝ) * δl)⌋₊)
        (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have ha := (mem_J_bounds hw a.1 p).mp hpa
  have hb := (mem_J_bounds hw b.1 p).mp hpb
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((a.1 + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hlt
    have hexp : w * exp (((a.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((b.1 : ℝ) * δl) := by
      gcongr
    linarith only [ha.2.2, hb.2.1, hexp]
  · have hle : ((b.1 + 1 : ℕ) : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hgt
    have hexp : w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((a.1 : ℝ) * δl) := by
      gcongr
    linarith only [hb.2.2, ha.2.1, hexp]

private lemma cofactor_bounds_and_coprime {M : ℕ} {w δl : ℝ} (hw : 0 < w) (hδl : 0 < δl)
    (m : Fin M → ℕ) :
    let J := fun b : Fin M =>
      Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊
    let Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
    let S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
    ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ S ∧ S ≤ (q : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) ∧
      (∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → q.Coprime t) ∧
      (∀ b : Fin M, m b = 0 → ∀ p ∈ J b, q.Coprime p) := by
  intro J Q S q hq
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
  have hfb : ∀ b : Fin M, f b ⊆ J b ∧ (f b).card = m b := fun b =>
    mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)
  have hpos : 0 < ∏ b : Fin M, ∏ p ∈ f b, p :=
    Finset.prod_pos fun b _ => Finset.prod_pos fun p hp => ((mem_J_bounds hw b.1 p).mp ((hfb b).1 hp)).1.pos
  have hle_S : ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ) ≤ S := by
    push_cast
    apply Finset.prod_le_prod (fun b _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    intro b _
    calc (∏ p ∈ f b, (p : ℝ)) ≤ ∏ _p ∈ f b, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            (fun p hp => ((mem_J_bounds hw b.1 p).mp ((hfb b).1 hp)).2.2)
      _ = (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (f b).card := Finset.prod_const _
      _ = (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) := by rw [(hfb b).2]
  have hS_le : S ≤ ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) := by
    push_cast
    rw [Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun b _ => by positivity)
    intro b _
    have hpow : (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) =
        (w * exp ((b.1 : ℝ) * δl)) ^ (m b) * exp ((m b : ℝ) * δl) := by
      rw [Real.exp_nat_mul δl (m b), ← mul_pow]
      congr 1
      calc w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)
          = w * exp ((b.1 : ℝ) * δl + δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = w * (exp ((b.1 : ℝ) * δl) * exp δl) := by rw [exp_add]
        _ = w * exp ((b.1 : ℝ) * δl) * exp δl := by ring
    rw [hpow]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    calc (w * exp ((b.1 : ℝ) * δl)) ^ (m b)
        = ∏ _p ∈ f b, (w * exp ((b.1 : ℝ) * δl)) := by rw [Finset.prod_const, (hfb b).2]
      _ ≤ ∏ p ∈ f b, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => by positivity)
          (fun p hp => ((mem_J_bounds hw b.1 p).mp ((hfb b).1 hp)).2.1.le)
  have hcop_small : ∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → (∏ b : Fin M, ∏ p ∈ f b, p).Coprime t := by
    intro t ht htw
    rw [Nat.coprime_prod_left_iff]
    intro b _
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hbp := (mem_J_bounds hw b.1 p).mp ((hfb b).1 hp)
    have hwp : w < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ exp ((b.1 : ℝ) * δl) := one_le_exp (by positivity)
      nlinarith only [h1, hw, hbp.2.1]
    exact (Nat.coprime_primes hbp.1 ht).mpr fun heq => by linarith only [hwp, htw, show (p : ℝ) = t by exact_mod_cast heq]
  have hcop_bin : ∀ b : Fin M, m b = 0 → ∀ p ∈ J b, (∏ c : Fin M, ∏ r ∈ f c, r).Coprime p := by
    intro b hmb p hp
    have hpp := ((mem_J_bounds hw b.1 p).mp hp).1
    rw [Nat.coprime_prod_left_iff]
    intro c _
    rw [Nat.coprime_prod_left_iff]
    intro r hr
    have hrc := (hfb c).1 hr
    have hne : c ≠ b := by
      intro hcb
      subst hcb
      have hemp : f c = ∅ := Finset.card_eq_zero.mp ((hfb c).2.trans hmb)
      rw [hemp] at hr
      exact Finset.notMem_empty r hr
    have hdisj := J_pairwise_disjoint hw hδl hne
    have hpr : r ≠ p := fun h => Finset.disjoint_left.mp hdisj hrc (h ▸ hp)
    exact (Nat.coprime_primes ((mem_J_bounds hw c.1 r).mp hrc).1 hpp).mpr hpr
  exact ⟨hpos, hle_S, hS_le, hcop_small, hcop_bin⟩

private lemma parent_product_le_Y {Y p q u : ℕ} {w : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 1 ≤ u)
    (hw : 1 < w) (hlog : (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w) :
    (p : ℝ) * (q : ℝ) ≤ (Y : ℝ) := by
  have hlw : 0 < log w := log_pos hw
  have hpos : 0 < log ((Y : ℝ) / ((p : ℝ) * q * u)) := by
    have h1 := (le_div_iff₀ hlw).mp hlog
    nlinarith only [h1, hlw]
  have hden : 0 < (p : ℝ) * q * u := by positivity
  have hgt1 : 1 < (Y : ℝ) / ((p : ℝ) * q * u) :=
    (Real.log_pos_iff (div_nonneg (Nat.cast_nonneg _) hden.le)).mp hpos
  have hmul := (lt_div_iff₀ hden).mp hgt1
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (p : ℝ) * q ≤ (p : ℝ) * q * u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left huR (by positivity : 0 ≤ (p : ℝ) * q)
  linarith only [h1, hmul]

private lemma extraction_budget_bounds {z Y p q R S Z C2 : ℝ} {D : ℕ}
    (hz : 2 ≤ z) (hL1 : 1 ≤ log z) (hY_ge : z ^ ((19 : ℝ) / 10) ≤ Y)
    (hw_pos : 0 < log z / (log (log z)) ^ 2) (hlogw1 : 1 ≤ log (log z / (log (log z)) ^ 2))
    (hwC2 : (log z / (log (log z)) ^ 2) ^ C2 ≤ z ^ ((1 : ℝ) / 100))
    (hZ2 : 2 ≤ Z) (hZ_le : Z ≤ z ^ ((1 : ℝ) / 100))
    (h728 : 728 < z ^ ((19 : ℝ) / 75)) (h4z : 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10))
    (hp : 0 < p) (hq : 0 < q) (hpR : p ≤ 2 * R) (hR_pos : 0 < R) (hR_hi : R ≤ z ^ ((1 : ℝ) / 100))
    (hqS : q ≤ S) (hD_le : (D : ℝ) ≤ R / (log z) ^ 2)
    (hparent : log (Y / (p * q)) / log (log z / (log (log z)) ^ 2) ≤ C2) :
    z ^ ((93 : ℝ) / 100) ≤ S / (R * Z ^ 6) ∧ 1 ≤ S / (R * Z ^ 6) ∧
    182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) + (D : ℝ) * (S / (R * Z ^ 6)) < S / Z ^ 4 := by
  have hz_pos : 0 < z := by linarith only [hz]
  have hz1 : 1 ≤ z := by linarith only [hz]
  have hZ_pos : 0 < Z := by linarith only [hZ2]
  have hS_ge_z : z ≤ S := by
    have hY_pos : 0 < Y := (rpow_pos_of_pos hz_pos _).trans_le hY_ge
    have hlog_le : log (Y / (p * q)) ≤ C2 * log (log z / (log (log z)) ^ 2) :=
      (div_le_iff₀ (by linarith only [hlogw1])).mp hparent
    have hrat_le : Y / (p * q) ≤ (log z / (log (log z)) ^ 2) ^ C2 := by
      have h1 := exp_le_exp.mpr hlog_le
      rw [exp_log (div_pos hY_pos (mul_pos hp hq)), mul_comm C2, ← rpow_def_of_pos hw_pos] at h1
      exact h1
    have hY_le_pq : Y ≤ p * q * z ^ ((1 : ℝ) / 100) := by
      have h1 := (div_le_iff₀ (mul_pos hp hq)).mp (hrat_le.trans hwC2)
      linarith only [h1]
    have h1 : z ^ ((19 : ℝ) / 10) ≤ (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) := by
      calc z ^ ((19 : ℝ) / 10) ≤ Y := hY_ge
        _ ≤ p * q * z ^ ((1 : ℝ) / 100) := hY_le_pq
        _ ≤ (2 * R) * q * z ^ ((1 : ℝ) / 100) := by gcongr
        _ ≤ (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) := by gcongr
    have h2 : (2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) := by
      have h2a : 2 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
        have : 0 ≤ z ^ ((1 : ℝ) / 100) := by positivity
        linarith only [h4z, this]
      have h2b : z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) :=
        rpow_le_rpow_of_exponent_le hz1 (by norm_num)
      gcongr
    have h3 : z ^ ((19 : ℝ) / 10) ≤ z ^ ((2 : ℝ) / 10) * q := by
      have h3a : (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) =
          ((2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100)) * q := by ring
      have h3b : z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) = z ^ ((2 : ℝ) / 10) := by
        rw [← rpow_add hz_pos]; norm_num
      rw [h3a] at h1
      calc z ^ ((19 : ℝ) / 10) ≤ ((2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100)) * q := h1
        _ ≤ (z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10)) * q := by gcongr
        _ = z ^ ((2 : ℝ) / 10) * q := by rw [h3b]
    have hq_ge : z ^ ((17 : ℝ) / 10) ≤ q := by
      rw [← mul_le_mul_iff_right₀ (rpow_pos_of_pos hz_pos ((2 : ℝ) / 10))]
      calc z ^ ((2 : ℝ) / 10) * z ^ ((17 : ℝ) / 10)
          = z ^ ((19 : ℝ) / 10) := by rw [← rpow_add hz_pos]; norm_num
        _ ≤ z ^ ((2 : ℝ) / 10) * q := h3
    have hz_le17 : z ≤ z ^ ((17 : ℝ) / 10) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz1 (by norm_num : (1 : ℝ) ≤ 17 / 10)
    exact hz_le17.trans (hq_ge.trans hqS)
  have hS_pos : 0 < S := hz_pos.trans_le hS_ge_z
  have hS1 : 1 ≤ S := hz1.trans hS_ge_z
  have hZ6 : Z ^ 6 ≤ z ^ ((6 : ℝ) / 100) := by
    calc Z ^ 6 ≤ (z ^ ((1 : ℝ) / 100)) ^ 6 := by gcongr
      _ = z ^ ((6 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul hz_pos.le]; norm_num
  have hRZ6 : R * Z ^ 6 ≤ z ^ ((7 : ℝ) / 100) := by
    calc R * Z ^ 6 ≤ z ^ ((1 : ℝ) / 100) * z ^ ((6 : ℝ) / 100) := by gcongr
      _ = z ^ ((7 : ℝ) / 100) := by rw [← rpow_add hz_pos]; norm_num
  have hM_ge : z ^ ((93 : ℝ) / 100) ≤ S / (R * Z ^ 6) := by
    rw [le_div_iff₀ (by positivity)]
    calc z ^ ((93 : ℝ) / 100) * (R * Z ^ 6)
        ≤ z ^ ((93 : ℝ) / 100) * z ^ ((7 : ℝ) / 100) := by gcongr
      _ = z ^ ((93 : ℝ) / 100 + (7 : ℝ) / 100) := (rpow_add hz_pos _ _).symm
      _ = z := by norm_num
      _ ≤ S := hS_ge_z
  have hM1 : 1 ≤ S / (R * Z ^ 6) := (one_le_rpow hz1 (by norm_num)).trans hM_ge
  have hD_le_R : (D : ℝ) ≤ R := hD_le.trans (div_le_self hR_pos.le (by nlinarith only [hL1]))
  have hterm2 : (D : ℝ) * (S / (R * Z ^ 6)) ≤ S / (4 * Z ^ 4) := by
    have h1 : (D : ℝ) * (S / (R * Z ^ 6)) ≤ R * (S / (R * Z ^ 6)) := by gcongr
    have h2 : R * (S / (R * Z ^ 6)) = S / Z ^ 6 := by field_simp [hR_pos.ne', hZ_pos.ne']
    have h3 : S / Z ^ 6 ≤ S / (4 * Z ^ 4) := by
      apply div_le_div_of_nonneg_left hS_pos.le (by positivity)
      have hZsq : 4 ≤ Z ^ 2 := by nlinarith only [hZ2]
      calc 4 * Z ^ 4 ≤ Z ^ 2 * Z ^ 4 := by gcongr
        _ = Z ^ 6 := by ring
    linarith only [h1, h2, h3]
  have hterm1 : 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) < S / (2 * Z ^ 4) := by
    have h1S : 1 + S ^ ((2 : ℝ) / 3) ≤ 2 * S ^ ((2 : ℝ) / 3) := by
      have : 1 ≤ S ^ ((2 : ℝ) / 3) := one_le_rpow hS1 (by norm_num)
      linarith only [this]
    have hD4 : (D : ℝ) ^ 4 ≤ z ^ ((4 : ℝ) / 100) := by
      calc (D : ℝ) ^ 4 ≤ R ^ 4 := by gcongr
        _ ≤ (z ^ ((1 : ℝ) / 100)) ^ 4 := by gcongr
        _ = z ^ ((4 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul hz_pos.le]; norm_num
    have hZ4 : Z ^ 4 ≤ z ^ ((4 : ℝ) / 100) := by
      calc Z ^ 4 ≤ (z ^ ((1 : ℝ) / 100)) ^ 4 := by gcongr
        _ = z ^ ((4 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul hz_pos.le]; norm_num
    have hS13 : z ^ ((1 : ℝ) / 3) ≤ S ^ ((1 : ℝ) / 3) :=
      rpow_le_rpow hz_pos.le hS_ge_z (by norm_num)
    have hSsplit : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by
      rw [← rpow_add hS_pos]; norm_num
    rw [lt_div_iff₀ (by positivity : 0 < 2 * Z ^ 4)]
    calc 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) * (2 * Z ^ 4)
        ≤ 182 * z ^ ((4 : ℝ) / 100) * (2 * S ^ ((2 : ℝ) / 3)) * (2 * z ^ ((4 : ℝ) / 100)) := by gcongr
      _ = 728 * (z ^ ((4 : ℝ) / 100) * z ^ ((4 : ℝ) / 100)) * S ^ ((2 : ℝ) / 3) := by ring
      _ = 728 * z ^ ((8 : ℝ) / 100) * S ^ ((2 : ℝ) / 3) := by
        rw [← rpow_add hz_pos]; norm_num
      _ < z ^ ((19 : ℝ) / 75) * z ^ ((8 : ℝ) / 100) * S ^ ((2 : ℝ) / 3) := by gcongr
      _ = z ^ ((1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) := by
        rw [← rpow_add hz_pos]; norm_num
      _ ≤ S ^ ((1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) := by gcongr
      _ = S := by rw [mul_comm, ← hSsplit]
  have hsum : S / (2 * Z ^ 4) + S / (4 * Z ^ 4) < S / Z ^ 4 := by
    have : 0 < S / Z ^ 4 := by positivity
    have heq : S / (2 * Z ^ 4) + S / (4 * Z ^ 4) = 3 / 4 * (S / Z ^ 4) := by ring
    linarith only [this, heq]
  exact ⟨hM_ge, hM1, by linarith only [hterm1, hterm2, hsum]⟩

private lemma line_bad_prime_product_le {d : ℕ} {m b : ℤ} {q h : ℕ} {a : ℕ → ℕ}
    (hd : 0 < d) (hline : (d : ℤ) * (h : ℤ) = m * (q : ℤ) + b)
    (hclass : ∀ ℓ ∈ q.primeFactors, h ≡ a ℓ [MOD ℓ]) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    let al := fun (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
    r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ≤ d := by
  intro r al
  set g : ℕ := Nat.gcd b.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hdiv_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hdiv_b : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨D0, hD0⟩ := hdiv_d
  obtain ⟨B0, hB0⟩ := hdiv_b
  have hD0_pos : 0 < D0 := by
    by_contra h0; push Not at h0
    have : D0 = 0 := by omega
    rw [this, mul_zero] at hD0; omega
  have hcop : Nat.Coprime B0.natAbs D0 := by
    have h1 : g * Nat.gcd B0.natAbs D0 = g := by
      have hba : b.natAbs = g * B0.natAbs := by
        rw [hB0, Int.natAbs_mul, Int.natAbs_natCast]
      calc g * Nat.gcd B0.natAbs D0 = Nat.gcd (g * B0.natAbs) (g * D0) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd b.natAbs d := by rw [← hba, ← hD0]
        _ = g := rfl
    have h2 : Nat.gcd B0.natAbs D0 = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
    exact h2
  have hr_eq : r = Rat.mk' B0 D0 hD0_pos.ne' hcop := by
    have h0 : (Rat.mk' B0 D0 hD0_pos.ne' hcop : ℚ) = (B0 : ℚ) / (D0 : ℚ) :=
      (Rat.num_div_den (Rat.mk' B0 D0 hD0_pos.ne' hcop)).symm
    rw [h0]
    dsimp only [r]
    rw [hB0, hD0, Int.cast_mul, Nat.cast_mul, Int.cast_natCast]
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    exact mul_div_mul_left _ _ hgq
  have hr_den : r.den = D0 := by rw [hr_eq]
  have hr_num : r.num = B0 := by rw [hr_eq]
  have hprod_dvd : (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ∣ g := by
    apply Finset.prod_primes_dvd g
    · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hℓ).1).prime
    · intro ℓ hℓ
      obtain ⟨hℓq, hna⟩ := mem_filter.mp hℓ
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓq
      have hmod := congrArg (fun x : ℤ => (x : ZMod ℓ)) hline
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hmod
      have hq0 : (q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff q ℓ).mpr (Nat.dvd_of_mem_primeFactors hℓq)
      have hh_eq : (h : ZMod ℓ) = (a ℓ : ZMod ℓ) := (ZMod.natCast_eq_natCast_iff h (a ℓ) ℓ).mpr (hclass ℓ hℓq)
      rw [hq0, mul_zero, zero_add, hh_eq, hD0, hB0] at hmod
      simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at hmod
      have hdiff : (g : ZMod ℓ) * ((r.den : ZMod ℓ) * (a ℓ : ZMod ℓ) - (r.num : ZMod ℓ)) = 0 := by
        rw [hr_den, hr_num]
        linear_combination hmod
      have : Fact ℓ.Prime := ⟨hℓp⟩
      have hne : (r.den : ZMod ℓ) * (a ℓ : ZMod ℓ) - (r.num : ZMod ℓ) ≠ 0 := by
        intro h0; exact hna (sub_eq_zero.mp h0)
      have hg0 : (g : ZMod ℓ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hne
      exact (ZMod.natCast_eq_zero_iff g ℓ).mp hg0
  have hle_g : ∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ ≤ g := Nat.le_of_dvd hg_pos hprod_dvd
  calc r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ)
      ≤ r.den * g := Nat.mul_le_mul_left r.den hle_g
    _ = g * D0 := by rw [hr_den, mul_comm]
    _ = d := hD0.symm

private lemma rat_bounds_of_div {b : ℤ} {d : ℕ} (hd : 0 < d) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    |(r.num : ℝ)| ≤ |(b : ℝ)| ∧ (r.den : ℝ) ≤ (d : ℝ) := by
  intro r
  set g : ℕ := Nat.gcd b.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hdiv_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hdiv_b : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨D0, hD0⟩ := hdiv_d
  obtain ⟨B0, hB0⟩ := hdiv_b
  have hD0_pos : 0 < D0 := by
    by_contra h0; push Not at h0
    have : D0 = 0 := by omega
    rw [this, mul_zero] at hD0; omega
  have hcop : Nat.Coprime B0.natAbs D0 := by
    have h1 : g * Nat.gcd B0.natAbs D0 = g := by
      have hba : b.natAbs = g * B0.natAbs := by rw [hB0, Int.natAbs_mul, Int.natAbs_natCast]
      calc g * Nat.gcd B0.natAbs D0 = Nat.gcd (g * B0.natAbs) (g * D0) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd b.natAbs d := by rw [← hba, ← hD0]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
  have hr_eq : r = Rat.mk' B0 D0 hD0_pos.ne' hcop := by
    have h0 : (Rat.mk' B0 D0 hD0_pos.ne' hcop : ℚ) = (B0 : ℚ) / (D0 : ℚ) :=
      (Rat.num_div_den (Rat.mk' B0 D0 hD0_pos.ne' hcop)).symm
    rw [h0]
    dsimp only [r]
    rw [hB0, hD0, Int.cast_mul, Nat.cast_mul, Int.cast_natCast]
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    exact mul_div_mul_left _ _ hgq
  have hr_den : r.den = D0 := by rw [hr_eq]
  have hr_num : r.num = B0 := by rw [hr_eq]
  constructor
  · rw [hr_num, hB0, Int.cast_mul, Int.cast_natCast, abs_mul]
    have hga : |(g : ℝ)| = (g : ℝ) := abs_of_nonneg (Nat.cast_nonneg g)
    rw [hga]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg (B0 : ℝ))
  · rw [hr_den, hD0, Nat.cast_mul]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg D0)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 C1 C2 K α δ σ hC1 hC2 hK hα _hα1 hδ hσ hσ1
  obtain ⟨c, hc, x0, hx0, hx01, h4_ev⟩ := h4 K α δ (σ / 16) hK hα hδ (by positivity) (by linarith only [hσ1])
  refine ⟨⌈2 / (c / 4) ^ 2⌉₊, x0, hx0, hx01, ?_⟩
  intro x hx hx_le
  have hx1 : x ≤ 1 := hx_le.trans hx01
  filter_upwards [
    eventual_inverse_scales C1 C2 x hC1 hC2 hx hx1,
    h2 (x / 4) α (c / 4) (by positivity) hα (by positivity),
    h2 (x / 4) α c (by positivity) hα hc,
    h3 C1 σ α x hC1 hσ hα hx hx1,
    h4_ev x hx hx_le
  ] with z hsc h2_list h2_main h3_z h4_z
  dsimp only at hsc h2_list h2_main h3_z h4_z ⊢
  set L := log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (log L) ^ 2
  set B := L / log w
  set Z := exp (L / log L)
  set Qs := Nat.primesLE ⌊w⌋₊
  set μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  set J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  obtain ⟨hz2, hL1, hw2, hw_lt_z, hlogw1, hB1, hB_le_L, hZ2, hZ_le, hM1, hδl_pos,
    hθ_lo, hθ_hi, hinfl_le, hY_le, hY_ge, hwC2_le, h728, h4z⟩ := hsc
  have hz_pos : 0 < z := by linarith only [hz2]
  have hw_pos : 0 < w := by linarith only [hw2]
  have hθ_le1 : exp δl - 1 ≤ 1 := hθ_hi.trans hx1
  intro m i j hij hmi hmj hm_card
  set Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
  set S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
  set R := w * exp ((i.1 : ℝ) * δl)
  set U := w * exp ((j.1 : ℝ) * δl)
  intro hR_lo hR_hi hU_hi hparent hchild a
  set al := fun (r : ℚ) (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
  set cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
  by_cases hne_all : (J i).Nonempty ∧ Q.Nonempty ∧ (J j).Nonempty
  · obtain ⟨⟨p0, hp0⟩, ⟨q0', hq0'⟩, ⟨u0, hu0⟩⟩ := hne_all
    have hq0'_info := cofactor_bounds_and_coprime hw_pos hδl_pos m q0' hq0'
    have hp0_info := (mem_J_bounds hw_pos i.1 p0).mp hp0
    have hu0_info := (mem_J_bounds hw_pos j.1 u0).mp hu0
    have hp0q0 : (p0 : ℝ) * (q0' : ℝ) ≤ (Y : ℝ) :=
      parent_product_le_Y hp0_info.1.pos hq0'_info.1 hu0_info.1.one_lt.le (by linarith only [hw2])
        (hchild q0' hq0' p0 hp0 u0 hu0)
    have hq0'_le_z2 : (q0' : ℝ) ≤ z ^ 2 := by
      have hp0_ge1 : (1 : ℝ) ≤ p0 := by exact_mod_cast hp0_info.1.one_lt.le
      have h1 : (q0' : ℝ) ≤ (p0 : ℝ) * (q0' : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp0_ge1 (Nat.cast_nonneg q0')
      exact h1.trans (hp0q0.trans hY_le)
    have hexp_δl_le : exp δl ≤ 1 + x := by linarith only [hθ_hi]
    have hS_le_z3 : S ≤ z ^ 3 := by
      have h1 : exp (((∑ b, m b : ℕ) : ℝ) * δl) ≤ (1 + x) ^ (C1 * log B) := by
        rw [rpow_def_of_pos (by linarith only [hx])]
        apply exp_le_exp.mpr
        have hδl_le_log : δl ≤ log (1 + x) := by
          have := log_le_log (exp_pos δl) hexp_δl_le
          rwa [log_exp] at this
        have h0 : 0 ≤ ((∑ b, m b : ℕ) : ℝ) := Nat.cast_nonneg _
        calc ((∑ b, m b : ℕ) : ℝ) * δl ≤ ((∑ b, m b : ℕ) : ℝ) * log (1 + x) :=
              mul_le_mul_of_nonneg_left hδl_le_log h0
          _ ≤ (C1 * log B) * log (1 + x) :=
              mul_le_mul_of_nonneg_right hm_card (log_nonneg (by linarith only [hx]))
          _ = log (1 + x) * (C1 * log B) := by ring
      have h2 : S ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := by
        calc S ≤ (q0' : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) := hq0'_info.2.2.1
          _ ≤ z ^ 2 * (1 + x) ^ (C1 * log B) := by gcongr
          _ ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := by gcongr
      calc S ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := h2
        _ = z ^ ((21 : ℝ) / 10) := by
          rw [← rpow_natCast z 2, ← rpow_add hz_pos]; norm_num
        _ ≤ z ^ (3 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith only [hz2]) (by norm_num)
        _ = z ^ 3 := by norm_cast
    have hS_nn : 0 ≤ S := Finset.prod_nonneg fun _ _ => by positivity
    have hJi_eq : J i = Nat.primesLE ⌊(1 + (exp δl - 1)) * R⌋₊ \ Nat.primesLE ⌊R⌋₊ :=
      J_eq_primeBin w δl i.1
    have hJj_eq : J j = Nat.primesLE ⌊(1 + (exp δl - 1)) * U⌋₊ \ Nat.primesLE ⌊U⌋₊ :=
      J_eq_primeBin w δl j.1
    have h2L := h2_list R (exp δl - 1) S hR_lo hR_hi hθ_lo hθ_le1 hS_nn hS_le_z3
    have h2M := h2_main R (exp δl - 1) S hR_lo hR_hi hθ_lo hθ_le1 hS_nn hS_le_z3
    rw [← hJi_eq] at h2L h2M
    obtain ⟨V, hV_card, hV_mem⟩ := h2L.2.1 (fun p => (a p : ℤ))
    refine ⟨V, hV_card, ?_, ?_⟩
    · intro r hr
      have hm := (hV_mem r).mp hr
      exact ⟨hm.1, hm.2.1⟩
    · by_contra hbad_sum
      replace hbad_sum := lt_of_not_ge hbad_sum
      let ns : ℕ → ℕ → Prop := fun p q =>
        ¬∃ r ∈ V, al r p ∧ ((r.den * ∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10
      let W : (ℕ × ℕ) → ℕ → Prop := fun pq u =>
        ns pq.1 pq.2 ∧ δ * (μ / ((pq.1 : ℝ) * pq.2 * u)) < |(cnt (pq.1 * pq.2 * u) : ℝ) - (cnt (pq.1 * pq.2) : ℝ) / u|
      obtain ⟨C, q0, Qplus, hit, hCQ0, hq0C, hC_card, hW_card, hC_spec⟩ :=
        h3_z m i j a W hm_card hR_lo (by
          convert hbad_sum using 1
          · congr 2
          · apply Finset.sum_congr
            · ext t; simp only [mem_filter, mem_product, W, ns, al, cnt, Q, J, R, U, mem_image]
            · intro _ _; rfl)
      have hCQ : C ⊆ Q := fun q hq => by
        have := hCQ0 hq
        simpa only [Q, J, mem_image] using this
      have hw_le_U : w ≤ U := by
        have h1 : (1 : ℝ) ≤ exp ((j.1 : ℝ) * δl) := one_le_exp (by positivity)
        nlinarith only [h1, hw_pos]
      have hC_h4 : ∀ q ∈ C, Squarefree q ∧ (q : ℝ) ≤ S ∧ (q : ℝ) ≤ Qplus ∧ Qplus ≤ (1 + x) * (q : ℝ) ∧
          1 ≤ hit q ∧ hit q ≤ q ∧ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) ∧
          q ≡ q0 [MOD ∏ p ∈ Qs, p] ∧ hit q ≡ hit q0 [MOD ∏ p ∈ Qs, p] := by
        intro q hq
        have hs := hC_spec q hq
        have hqb := cofactor_bounds_and_coprime hw_pos hδl_pos m q (hCQ hq)
        exact ⟨hs.2.1, hqb.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      have hcop_h4 : ∀ p ∈ J i, ∀ u ∈ J j, p.Coprime u ∧ ∀ q ∈ C, q.Coprime p ∧ q.Coprime u ∧
          (∀ t ∈ Qs, (p * q).Coprime t) ∧ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w := by
        intro p hp u hu
        have hpp := (mem_J_bounds hw_pos i.1 p).mp hp
        have hup := (mem_J_bounds hw_pos j.1 u).mp hu
        have hpu : p.Coprime u := by
          have hdisj := J_pairwise_disjoint hw_pos hδl_pos hij
          exact (Nat.coprime_primes hpp.1 hup.1).mpr fun he => Finset.disjoint_left.mp hdisj hp (he ▸ hu)
        refine ⟨hpu, fun q hq => ?_⟩
        have hqb := cofactor_bounds_and_coprime hw_pos hδl_pos m q (hCQ hq)
        refine ⟨hqb.2.2.2.2 i hmi p hp, hqb.2.2.2.2 j hmj u hu, ?_, hchild q (hCQ hq) p hp u hu⟩
        intro t ht
        have htp := (prime_mem_primesLE_iff w hw_pos.le t).mp ht
        have hwp : w < (p : ℝ) := by
          have h1 : (1 : ℝ) ≤ exp ((i.1 : ℝ) * δl) := one_le_exp (by positivity)
          nlinarith only [h1, hw_pos, hpp.2.1]
        have hpt : p.Coprime t := (Nat.coprime_primes hpp.1 htp.1).mpr fun he => by
          linarith only [hwp, htp.2, show (p : ℝ) = t by exact_mod_cast he]
        exact hpt.mul_left (hqb.2.2.2.1 t htp.1 htp.2)
      have h4_inst := h4_z R U (exp δl - 1) Qplus S C q0 a hit ns hR_lo hw_le_U hU_hi hθ_lo hθ_hi
      rw [← hJi_eq, ← hJj_eq] at h4_inst
      obtain ⟨T, D, hDC, hD_card, hT_thin, hD_rich⟩ :=
        h4_inst hq0C (hC_spec q0 hq0C).1 hC_card hC_h4 hcop_h4 (by
          refine hW_card.trans_eq ?_
          congr 2
          ext t
          simp only [mem_filter, mem_product, W, J, cnt])
      let X : Finset (ℤ × ℤ) := D.image (fun q : ℕ => ((q : ℤ), (hit q : ℤ)))
      have hinj_map : Function.Injective (fun q : ℕ => ((q : ℤ), (hit q : ℤ))) := by
        intro q₁ q₂ heq
        have hfst : (q₁ : ℤ) = (q₂ : ℤ) := congrArg Prod.fst heq
        exact_mod_cast hfst
      have hX_card : X.card = D.card := Finset.card_image_of_injective D hinj_map
      have hX_inj : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hv₁)
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hv₂)
        dsimp only at heq
        have : q₁ = q₂ := by exact_mod_cast heq
        rw [this]
      have hX_box : ∀ v ∈ X, 0 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ S ∧ 0 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ S := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hv
        have hqC := hC_h4 q (hDC hqD)
        have hhit_le_q : (hit q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqC.2.2.2.2.2.1
        refine ⟨by positivity, ?_, by positivity, ?_⟩
        · simpa only [Int.cast_natCast] using hqC.2.1
        · simpa only [Int.cast_natCast] using hhit_le_q.trans hqC.2.1
      obtain ⟨Qpoly, hQne, hQdeg, hQvan⟩ := (h2M.2.2 (fun p => (a p : ℤ)) T hT_thin).1
      have hX_zero : ∀ v ∈ X, MvPolynomial.eval ![v.1, v.2] Qpoly = 0 := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hv
        have hbv := hX_box _ hv
        apply hQvan (q : ℤ) (hit q : ℤ) hbv.1 hbv.2.1 hbv.2.2.1 hbv.2.2.2
        apply (hD_rich q hqD).trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro p hp
        have hp' : p ∈ (J i).filter fun p => ns p q ∧ ∃ s ∈ T p, (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p) := by
          convert hp
        obtain ⟨hpP, _, s, hs, hinc⟩ := mem_filter.mp hp'
        refine mem_filter.mpr ⟨hpP, s, hs, ?_⟩
        simpa only [Int.cast_natCast] using hinc
      have hR_pos : 0 < R := (rpow_pos_of_pos hz_pos α).trans_le hR_lo
      have hp0_le_2R : (p0 : ℝ) ≤ 2 * R := by
        have h1 : (p0 : ℝ) ≤ (1 + (exp δl - 1)) * R := by
          have := (mem_J_bounds hw_pos i.1 p0).mp hp0
          have heq : (1 + (exp δl - 1)) * R = w * exp (((i.1 + 1 : ℕ) : ℝ) * δl) := by
            dsimp only [R]
            calc (1 + (exp δl - 1)) * (w * exp ((i.1 : ℝ) * δl))
                = w * (exp ((i.1 : ℝ) * δl) * exp δl) := by ring
              _ = w * exp ((i.1 : ℝ) * δl + δl) := by rw [← exp_add]
              _ = w * exp (((i.1 + 1 : ℕ) : ℝ) * δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith only [this.2.2, heq]
        nlinarith only [h1, hθ_le1, hR_pos]
      have hbud := extraction_budget_bounds hz2 hL1 hY_ge hw_pos hlogw1 hwC2_le hZ2 hZ_le h728 h4z
        (by exact_mod_cast hp0_info.1.pos) (by exact_mod_cast (hC_spec q0 hq0C).1) hp0_le_2R hR_pos hR_hi
        (hC_h4 q0 hq0C).2.1 (Nat.floor_le (by positivity) : (⌊R / L ^ 2⌋₊ : ℝ) ≤ R / L ^ 2)
        (hparent q0 (hCQ hq0C) p0 hp0)
      have hX_large : 182 * (⌊R / L ^ 2⌋₊ : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) +
          (⌊R / L ^ 2⌋₊ : ℝ) * (S / (R * Z ^ 6)) < (X.card : ℝ) := by
        rw [hX_card]; exact hbud.2.2.trans_le hD_card
      obtain ⟨d, m_l, b_l, Y_pts, hd_pos, hcop_l, hY_sub, hY_gt, hY_line, hd_le, _hm_le, hb_le⟩ :=
        h1 Qpoly ⌊R / L ^ 2⌋₊ S (S / (R * Z ^ 6)) X hQne hQdeg hS_nn hbud.2.1 hX_box hX_zero hX_inj hX_large
      have hY_pos : (0 : ℝ) < Y_pts.card := (by linarith only [hbud.2.1] : (0 : ℝ) < S / (R * Z ^ 6)).trans hY_gt
      have hY_ge93 : z ^ ((93 : ℝ) / 100) ≤ (Y_pts.card : ℝ) := hbud.1.trans hY_gt.le
      have hRZ6_pos : 0 < R * Z ^ 6 := by positivity
      have hSY_le : S / (Y_pts.card : ℝ) ≤ R * Z ^ 6 := by
        rw [div_le_iff₀ hY_pos]
        have h1 := (div_lt_iff₀ hRZ6_pos).mp hY_gt
        linarith only [h1]
      have hZ4_ge4 : 4 ≤ Z ^ 4 := by
        have hZ2' : 4 ≤ Z ^ 2 := by nlinarith only [hZ2]
        nlinarith only [hZ2']
      have hd_le_RZ10 : (d : ℝ) ≤ R * Z ^ 10 := by
        have h1 : (d : ℝ) ≤ 2 * (R * Z ^ 6) := hd_le.trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hSY_le (by norm_num))
        have h2 : 2 * (R * Z ^ 6) ≤ R * Z ^ 10 := by
          have : 0 ≤ R * Z ^ 6 := by positivity
          calc 2 * (R * Z ^ 6) ≤ Z ^ 4 * (R * Z ^ 6) := by nlinarith only [hZ4_ge4, this]
            _ = R * Z ^ 10 := by ring
        exact h1.trans h2
      have hb_le_SRZ10 : |(b_l : ℝ)| ≤ S * R * Z ^ 10 := by
        have h1 : |(b_l : ℝ)| ≤ 4 * S * (R * Z ^ 6) := hb_le.trans (by
          rw [show 4 * S ^ 2 / (Y_pts.card : ℝ) = (4 * S) * (S / (Y_pts.card : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hSY_le (by positivity))
        have h2 : 4 * S * (R * Z ^ 6) ≤ S * R * Z ^ 10 := by
          have : 0 ≤ S * R * Z ^ 6 := by positivity
          calc 4 * S * (R * Z ^ 6) = 4 * (S * R * Z ^ 6) := by ring
            _ ≤ Z ^ 4 * (S * R * Z ^ 6) := by nlinarith only [hZ4_ge4, this]
            _ = S * R * Z ^ 10 := by ring
        exact h1.trans h2
      have hbad_inc := (h2M.2.2 (fun p => (a p : ℤ)) T hT_thin).2 d m_l b_l Y_pts hd_pos hcop_l
        hd_le_RZ10 (fun v hv => ⟨hY_line v hv, hX_box v (hY_sub hv)⟩)
        (fun v₁ hv₁ v₂ hv₂ heq => hX_inj (hY_sub hv₁) (hY_sub hv₂) heq) hY_ge93
      set r : ℚ := (b_l : ℚ) / (d : ℚ)
      -- Double-count nonstructured incidences on Y_pts.
      let nsInc : ℤ × ℤ → ℕ → Prop := fun v p =>
        ns p v.1.toNat ∧ ∃ s ∈ T p, (v.2 : ZMod p) = ((a p : ℤ) : ZMod p) - (s : ZMod p) * (v.1 : ZMod p)
      let allInc : ℤ × ℤ → ℕ → Prop := fun v p =>
        ∃ s ∈ T p, (v.2 : ZMod p) = ((a p : ℤ) : ZMod p) - (s : ZMod p) * (v.1 : ZMod p)
      have hY_rich : ∀ v ∈ Y_pts, c * ((J i).card : ℝ) ≤ (((J i).filter (nsInc v)).card : ℝ) := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp (hY_sub hv)
        apply (hD_rich q hqD).trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro p hp
        have hp' : p ∈ (J i).filter fun p => ns p q ∧ ∃ s ∈ T p, (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p) := by
          convert hp
        obtain ⟨hpP, hns, s, hs, hinc⟩ := mem_filter.mp hp'
        refine mem_filter.mpr ⟨hpP, ?_, s, hs, ?_⟩
        · simpa only [Int.toNat_natCast] using hns
        · simpa only [Int.cast_natCast] using hinc
      have hns_sum_ge : c * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤
          ∑ p ∈ J i, ((Y_pts.filter fun v => nsInc v p).card : ℝ) := by
        have hswap : (∑ v ∈ Y_pts, (((J i).filter (nsInc v)).card : ℝ)) =
            ∑ p ∈ J i, ((Y_pts.filter fun v => nsInc v p).card : ℝ) := by
          exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow nsInc (s := Y_pts) (t := J i)
        rw [← hswap]
        calc c * ((J i).card : ℝ) * (Y_pts.card : ℝ)
            = ∑ _v ∈ Y_pts, c * ((J i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ Y_pts, (((J i).filter (nsInc v)).card : ℝ) := Finset.sum_le_sum hY_rich
      have hall_sum_ge : c * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤
          ∑ p ∈ J i, ((Y_pts.filter fun v => allInc v p).card : ℝ) := by
        apply hns_sum_ge.trans
        apply Finset.sum_le_sum
        intro p _
        exact Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩)
      set Pbad := (J i).filter (fun p => p ∣ d ∨ (r.den : ZMod p) * ((a p : ℤ) : ZMod p) ≠ (r.num : ZMod p))
      set Pgood := (J i).filter (fun p => ¬(p ∣ d ∨ (r.den : ZMod p) * ((a p : ℤ) : ZMod p) ≠ (r.num : ZMod p)))
      have hsplit_all : (∑ p ∈ J i, ((Y_pts.filter fun v => allInc v p).card : ℝ)) =
          (∑ p ∈ Pbad, ((Y_pts.filter fun v => allInc v p).card : ℝ)) +
          (∑ p ∈ Pgood, ((Y_pts.filter fun v => allInc v p).card : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (J i)
          (fun p => p ∣ d ∨ (r.den : ZMod p) * ((a p : ℤ) : ZMod p) ≠ (r.num : ZMod p))]
      have hPgood_le : (∑ p ∈ Pgood, ((Y_pts.filter fun v => allInc v p).card : ℝ)) ≤
          (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by
        calc (∑ p ∈ Pgood, ((Y_pts.filter fun v => allInc v p).card : ℝ))
            ≤ ∑ _p ∈ Pgood, (Y_pts.card : ℝ) := Finset.sum_le_sum fun p _ =>
              Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          _ = (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hPgood_card : (c / 2) * ((J i).card : ℝ) ≤ (Pgood.card : ℝ) := by
        have h1 : (c / 2) * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤ (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by
          linarith only [hall_sum_ge, hsplit_all, hbad_inc, hPgood_le]
        exact le_of_mul_le_mul_right h1 hY_pos
      have hPal_card : (c / 4) * ((J i).card : ℝ) ≤
          (((J i).filter fun p => (r.den : ZMod p) * ((a p : ℤ) : ZMod p) = (r.num : ZMod p)).card : ℝ) := by
        have hsub : Pgood ⊆ (J i).filter fun p => (r.den : ZMod p) * ((a p : ℤ) : ZMod p) = (r.num : ZMod p) := by
          intro p hp
          obtain ⟨hpJ, hnot⟩ := mem_filter.mp hp
          push Not at hnot
          exact mem_filter.mpr ⟨hpJ, hnot.2⟩
        have hle : (Pgood.card : ℝ) ≤
            (((J i).filter fun p => (r.den : ZMod p) * ((a p : ℤ) : ZMod p) = (r.num : ZMod p)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hnn : 0 ≤ ((J i).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hPgood_card, hle, hc, hnn]
      have hr_bds := rat_bounds_of_div (b := b_l) hd_pos
      have hr_mem_V : r ∈ V := (hV_mem r).mpr ⟨hr_bds.1.trans hb_le_SRZ10, hr_bds.2.trans hd_le_RZ10, hPal_card⟩
      have hns_empty_good : ∀ p ∈ Pgood, (Y_pts.filter fun v => nsInc v p) = ∅ := by
        intro p hp
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hvY, hns_v, _⟩ := mem_filter.mp hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp (hY_sub hvY)
        simp only [Int.toNat_natCast] at hns_v
        apply hns_v
        have hnot := (mem_filter.mp hp).2
        push Not at hnot
        refine ⟨r, hr_mem_V, ?_, ?_⟩
        · simpa only [Int.cast_natCast] using hnot.2
        · have hle_d : r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ) ≤ d :=
            line_bad_prime_product_le hd_pos (hY_line _ hvY) (hC_h4 q (hDC hqD)).2.2.2.2.2.2.1
          exact (Nat.cast_le.mpr hle_d).trans hd_le_RZ10
      have hns_sum_le : (∑ p ∈ J i, ((Y_pts.filter fun v => nsInc v p).card : ℝ)) ≤
          (c / 2) * ((J i).card : ℝ) * (Y_pts.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (J i)
          (fun p => p ∣ d ∨ (r.den : ZMod p) * ((a p : ℤ) : ZMod p) ≠ (r.num : ZMod p))]
        have hzero : (∑ p ∈ Pgood, ((Y_pts.filter fun v => nsInc v p).card : ℝ)) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hns_empty_good p hp, Finset.card_empty, Nat.cast_zero]
        rw [hzero, add_zero]
        apply le_trans _ hbad_inc
        apply Finset.sum_le_sum
        intro p _
        exact Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩)
      have hPpos : (0 : ℝ) < (J i).card := by exact_mod_cast h2M.1
      have hpos_prod : 0 < c * ((J i).card : ℝ) * (Y_pts.card : ℝ) := mul_pos (mul_pos hc hPpos) hY_pos
      linarith only [hns_sum_ge, hns_sum_le, hpos_prod]
  · refine ⟨∅, by simp, by simp, ?_⟩
    have hemp : ((J i ×ˢ Q) ×ˢ J j) = ∅ := by
      rcases not_and_or.mp hne_all with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
      · rcases not_and_or.mp h with h | h
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    have h1 : 0 ≤ ∑ p ∈ J i, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have h3' : 0 ≤ ∑ u ∈ J j, (u : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    positivity

end

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
