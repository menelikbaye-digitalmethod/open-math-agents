import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1

-- Credit: @LordMike
-- Port of reductions/ERH.extended_riemann_hypothesis.R2.H2.R1.H1.R1.H3.R1.lean by its author onto the identical hypothesis statement ERH.extended_riemann_hypothesis.R2.H3.R1.H2.R1.H1.R1.H3.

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
# The covolume comparison at two scales

Construct the thick places once in the unit group modulo the tower conductor. Lower the
second logarithmic scale within its window. The rank defect and the index of the short
family cost at most two powers of the logarithmic scale in the budget. Cancelling its
main height and evaluating the prime sums leaves the ratio of the two place counts.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

/-- A Behrend sphere in the coset of a cyclic subgroup. All ratios with
`0 < i < j ≤ L` are excluded simultaneously after projection. -/
def H1 : Prop :=
  ∀ {G H : Type} [CommGroup G] [CommGroup H] (φ : G →* H) (c g : G) (n K L : ℕ),
    0 < L → (L * K) ^ n ≤ orderOf (φ g) →
    ∃ T : Finset G, (∀ σ ∈ T, ∃ e : ℕ, σ = c * g ^ e) ∧
      (K : ℝ) ^ n / (n * (K : ℝ) ^ 2) ≤ #T ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1

/-- Arithmetic parameters for the thick places. The lift count is dyadic, the tower
degree is `A * 2^s`, and the generator is trivial modulo `M*A`. Its projected order
accommodates the digit box, whose sphere supplies at least the tower degree divided by
`B = log b` places. Here `v` is the original value of `log x₁`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 18480 ∣ M → ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop,
      let B := x ^ ε
      let v := x ^ (ε / 6)
      (1e6 * log x) ^ 2 ≤ v ∧ 100 * log B ≤ log x ∧ 1e6 * v ≤ B ∧ 6 * log v ≤ log B ∧
      ∃ e : ℕ, let s := (e + 1) * 22
        let A := 3 ^ (Nat.log 3 s + 5)
        let Q := M * A * 2 ^ s
        ((2 ^ (e + 1) : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) ∧ (s : ℝ) ≤ 32 * log x ∧
        ∃ (p : 2 ^ (s + 1) ∣ Q) (g : (ZMod Q)ˣ) (n K : ℕ),
          ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) g = 1 ∧
          (324 * s * K) ^ n ≤ orderOf (ZMod.unitsMap p g) ∧
          ((A * 2 ^ s : ℕ) : ℝ) / B ≤ (K : ℝ) ^ n / (n * (K : ℝ) ^ 2)

/-- Numerical covolume bounds for the same family of rows. Units label the infinite
places. The congruence and three-term conditions on `T` are the admissibility conditions
on the thick places. The order `a` and all geometric witnesses may vary with `u`.
Here `r` is the fraction of the row dimension spanned, `V` the logarithmic covolume
bound per dimension and `δ` the log index per dimension. The upper bound comes from
Theorems A and B, the lower from Theorem C. Each top contributes its original finite
prime sum less the mean ask computed from the nominal weights. -/
def H3 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ∈ Set.Icc (√x) (2 * √x) → (s : ℝ) ≤ 32 * log x →
      ∀ (p : 2 ^ (s + 1) ∣ M * A * 2 ^ s) (T : Finset (ZMod (M * A * 2 ^ s))ˣ),
      (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
      (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        ZMod.unitsMap p (τ / σ) ^ j = ZMod.unitsMap p (ρ / σ) ^ i → ZMod.unitsMap p (τ / σ) = 1) →
      ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
      ∃ a : ℕ, b ≤ a ∧
        let χ := quadraticChar (ZMod d)
        let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
          eulerMascheroniConstant - 1
        let Q := M * A * 2 ^ s
        let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
          (dvd_mul_right M A) (2 ^ s)) τ = 1
        let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
          (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        let rem := ∑ τ ∈ tops, (ask τ - avg)
        let budget := (M.totient : ℝ) * q * a * B ^ 3
        ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ |h| + m * |rem| ≤ b ^ 2 * x ^ 99 ∧
          δ ≤ 5 * log (1 + b ^ 2) * budget ∧ V ≤ r * (h - m * rem + B * budget) ∧
          h - 3 * (B * budget) ≤ V + 2 * δ

/-- Evaluate the original remainder over the tops. Translating a top by the place of
`-n` picks up the thick weight precisely in the selected residue class, for terms with
nonzero prime weight. Subtracting the mean leaves the two centered prime errors. -/
def H4 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    let χ := quadraticChar (ZMod d)
    let L₀ {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) :=
      if ξ = 1 then LFunctionTrivChar₁ N else ξ.LFunction
    let C (N : ℕ) [NeZero N] :=
      let twist (ξ : DirichletCharacter ℂ N) := ξ.changeLevel (dvd_mul_right N d) *
        DirichletCharacter.changeLevel (dvd_mul_left d N) (χ.ringHomComp (Int.castRingHom ℂ))
      (((∑ ξ : DirichletCharacter ℂ N,
        (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (N n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χ n : ℝ))
    let S (N r : ℕ) (z : ℝ) := (∑ n ∈ Icc 1 ⌊z⌋₊, w N n / n * (n : ℝ) ^ r) / z ^ r
    let R (N : ℕ) [NeZero N] (z : ℝ) := S N 0 z - S N 1 z - log z / N.totient - C N
    let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
      eulerMascheroniConstant - 1
    ∀ (s a : ℕ) (x u : ℝ), 0 < x → x ≤ a → exp u ≤ a →
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let Q := M * A * 2 ^ s
      let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
        (dvd_mul_right M A) (2 ^ s)) τ = 1
      let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
      ∀ T : Finset (ZMod Q)ˣ, (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, w 1 n * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        ∑ τ ∈ tops, (ask τ - avg) =
          #T * (a * (R M x - R M (exp u))) + q * (a * R 1 (exp u))

/-- Remove the rank defect using the crude height bound, then cancel the common height. -/
theorem compare_covolume {B b U X m rem h V r δ : ℝ}
    (hb : 0 < b) (hm : 0 ≤ m) (hL : 0 ≤ B * U) (hX : 0 ≤ X)
    (hr : r ∈ Set.Icc (1 - 4 / b ^ 2) 1)
    (hcrude : |h| + m * |rem| ≤ b ^ 2 * X)
    (hindex : δ ≤ 5 * log (1 + b ^ 2) * U)
    (hupper : V ≤ r * (h - m * rem + B * U)) (hlower : h - 3 * (B * U) ≤ V + 2 * δ) :
    m * rem ≤ 4 * B * U + 4 * X + 10 * log (1 + b ^ 2) * U := by
  let H := h - m * rem + B * U
  have hneg : -H ≤ b ^ 2 * X := by
    dsimp [H]
    linarith [neg_le_abs h, mul_le_mul_of_nonneg_left (le_abs_self rem) hm]
  have hmiss : (1 - r) * (-H) ≤ 4 * X := calc
    _ ≤ (1 - r) * (b ^ 2 * X) := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hr.2)
    _ ≤ (4 / b ^ 2) * (b ^ 2 * X) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.1]) (by positivity)
    _ = _ := by field_simp
  change V ≤ r * H at hupper
  have hV : V ≤ H + 4 * X := by linarith [show r * H = H + (1 - r) * (-H) by ring]
  dsimp [H] at hV
  linarith

/-- At the admissible scales the rank and index errors fit inside two powers of `log b`. -/
theorem absorb_errors {B U X : ℝ} (hB : 100 ≤ B) (hX : X ≤ U) (hU : 0 ≤ U) :
    4 * B * U + 4 * X + 10 * log (1 + (exp B) ^ 2) * U ≤ B ^ 2 * U := by
  have hb : 1 ≤ (exp B) ^ 2 := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hlog : log (1 + (exp B) ^ 2) ≤ 3 * B := calc
    _ ≤ log (exp B * (exp B) ^ 2) := by
      apply Real.log_le_log (by positivity)
      calc
        1 + (exp B) ^ 2 ≤ 2 * (exp B) ^ 2 := by linarith only [hb]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp B, hB]) (sq_nonneg _)
    _ = 3 * B := by rw [Real.log_mul (exp_pos B).ne' (by positivity), Real.log_pow, log_exp]; ring
  have hcoef : 4 * B + 4 + 10 * (3 * B) ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 50)]
  nlinarith only [mul_le_mul_of_nonneg_right hlog hU, mul_le_mul_of_nonneg_right hcoef hU, hX]

/-- Divide by the long order and the number of thick places, using
`f = φ(M) * #tops` and `budget = f * a * B^3`. -/
theorem normalize_remainder {a k q φ m B Δ R : ℝ} (ha : 0 < a) (hk : 0 < k)
    (h : m * (k * (a * Δ) + q * (a * R)) ≤ B ^ 2 * (φ * q * a * B ^ 3)) :
    m * (Δ + q / k * R) ≤ φ * (q / k) * B ^ 5 := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hk)).mp
  calc
    _ = m * (k * (a * Δ) + q * (a * R)) := by field_simp [hk.ne']
    _ ≤ _ := h
    _ = _ := by field_simp [hk.ne']

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro behrend parameters geometry evaluation M d _ _ hM hd
  dsimp only
  intro ε hε hsmall
  have log_large := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [parameters M hM ε hε hsmall, geometry M d hM hd ε hε hsmall,
    log_large, eventually_ge_atTop (1 : ℝ)] with x data geom hxlog hx
  obtain ⟨hwindow, hfirst, hupper, hsix, e, hm, hs, p, g, n, K, hg, horder, hdensity⟩ := data
  let s := (e + 1) * 22
  let A := 3 ^ (Nat.log 3 s + 5)
  let q : ℕ := A * 2 ^ s
  let m : ℕ := 2 ^ (e + 1)
  let B := x ^ ε
  have hs0 : 0 < 324 * s := by dsimp [s]; positivity
  obtain ⟨T, hcoset, hcard, hsparse⟩ :=
    behrend (ZMod.unitsMap p) (-1) g n K (324 * s) hs0 horder
  have hclass : ∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1 := by
    intro σ hσ
    obtain ⟨j, rfl⟩ := hcoset σ hσ
    rw [map_mul, map_pow, hg, one_pow, mul_one]
    apply Units.ext
    simp [ZMod.unitsMap]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hB0 : 0 < B := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < (q : ℝ) := by dsimp [q, A]; positivity
  have hdens : (q : ℝ) / B ≤ #T := hdensity.trans hcard
  have hk : 0 < (#T : ℝ) := (div_pos hq hB0).trans_le hdens
  refine ⟨m, (q : ℝ) / #T, hm.1, ⟨(div_pos hq hk).le, (div_le_iff₀ hk).2 ?_⟩, ?_⟩
  · change (q : ℝ) ≤ B * #T
    rw [mul_comm B]
    exact (div_le_iff₀ hB0).1 hdens
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith only [hxlog] : 0 < 1e6 * log x) hu.1
  have huv := hu.2.trans hwindow
  have huB : 1e6 * u ≤ B := (mul_le_mul_of_nonneg_left huv (by norm_num)).trans hupper
  have hlog : 6 * log u ≤ log B :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 huv) (by norm_num)).trans hsix
  obtain ⟨a, ha, h, V, r, δ, hr, hcrude, hindex, hshort, hlong⟩ :=
    geom e hm hs p T hclass hsparse u hfirst hu.1 huB hlog
  have hu1 : 1 ≤ u := by linarith only [hxlog, hu.1]
  have hB : 100 ≤ B := by linarith only [hu1, huB]
  have hu_a : exp u ≤ (a : ℝ) := (Real.exp_le_exp.mpr (by linarith only [hu1, huB])).trans ha
  have hx99 : x ^ 99 ≤ (a : ℝ) := calc
    x ^ 99 = exp (99 * log x) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hx0] using (Real.exp_nat_mul (log x) 99).symm
    _ ≤ exp B := Real.exp_le_exp.mpr (by linarith only [hxlog, hu.1, huB])
    _ ≤ _ := ha
  have hxa := (le_self_pow₀ hx (by norm_num : (99 : ℕ) ≠ 0)).trans hx99
  have ha0 := (exp_pos B).trans_le ha
  have hφ : 1 ≤ (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 0 < q by exact_mod_cast hq)
  let U := (M.totient : ℝ) * q * a * B ^ 3
  have hU : x ^ 99 ≤ U := calc
    _ ≤ (a : ℝ) := hx99
    _ ≤ U := by
      dsimp [U]
      calc (a : ℝ) = 1 * 1 * a * 1 := by ring
           _ ≤ _ := by
             gcongr
             exact one_le_pow₀ (by linarith only [hB] : 1 ≤ B)
  have hraw := (compare_covolume (exp_pos B) (Nat.cast_nonneg m)
    (mul_nonneg hB0.le (show 0 ≤ U by dsimp [U]; positivity))
    (show 0 ≤ x ^ 99 by positivity) hr hcrude hindex hshort hlong).trans
    (absorb_errors hB hU (by dsimp [U]; positivity))
  have hsum := evaluation M d hM hd s a x u hx0 hxa hu_a T hclass
  rw [hsum] at hraw
  exact normalize_remainder ha0 hk hraw

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1
