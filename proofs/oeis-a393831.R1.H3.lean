import OMAReductions.R_oeis_a393831_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
Compose the formal logarithm with the input coefficients. Each output coefficient
depends only on the corresponding finite input jet. The analytic remainder for
that jet and a local bound on differences of logarithms transfer the expansion.
-/

open Filter Asymptotics FormalMultilinearSeries
open scoped Topology

/-- The scalar coefficients of `log (1+x)`. -/
private noncomputable def logCoeff (j : ℕ) : ℝ := -(-1 : ℝ)^j / j

/-- The formal logarithm of a series with constant coefficient one. -/
private noncomputable def logJet (b : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  (ofScalars ℝ logCoeff).comp (ofScalars ℝ b)

/-- The composition formula for a scalar logarithm coefficient. -/
private theorem logJet_coeff (b : ℕ → ℝ) (j : ℕ) :
    (logJet b).coeff j = ∑ d : Composition j,
      logCoeff d.length * ∏ i, b (d.blocksFun i) := by
  simp [logJet, coeff, FormalMultilinearSeries.comp, compAlongComposition_apply,
    applyComposition, ofScalars, List.prod_ofFn]

/-- A coefficient of the logarithm depends only on input coefficients up to that order. -/
private theorem logJet_congr (b d : ℕ → ℝ) (j : ℕ) (h : ∀ i ≤ j, 0 < i → b i = d i) :
    (logJet b).coeff j = (logJet d).coeff j := by
  simp only [logJet_coeff]
  exact Finset.sum_congr rfl fun s _ => congrArg (logCoeff s.length * ·)
    (Finset.prod_congr rfl fun i _ => h _ (s.blocksFun_le i) (s.one_le_blocksFun i))

/-- Taylor truncation is an exact analytic series for the associated polynomial. -/
private theorem truncation_series (b : ℕ → ℝ) (k : ℕ) :
    HasFPowerSeriesAt (fun x : ℝ => ∑ j ∈ Finset.range (k+1),
        (if j = 0 then 0 else b j) * x^j)
      (ofScalars ℝ fun j => if j = 0 ∨ k < j then 0 else b j) 0 := by
  rw [hasFPowerSeriesAt_iff]
  apply Eventually.of_forall
  intro x
  simp only [zero_add, coeff_ofScalars, smul_eq_mul]
  let f (j : ℕ) := x^j * (if j = 0 ∨ k < j then 0 else b j)
  have hs : HasSum f (∑ j ∈ Finset.range (k+1), f j) :=
    hasSum_sum_of_ne_finset_zero (by
      intro j hj
      have hj' : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      simp [f, hj'])
  convert hs using 1 <;> try rfl
  exact Finset.sum_congr rfl fun j hj => by
    have hj' : ¬ k < j := by simp only [Finset.mem_range] at hj; omega
    simp [f, hj', mul_comm]

/-- Positive arguments bounded below by one half give a uniform logarithm bound. -/
private theorem log_close {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x-y| := by
  change ‖Real.log x - Real.log y‖ ≤ 2 * ‖x-y‖
  apply (convex_Ici (𝕜 := ℝ) (1/2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => Real.differentiableAt_log (by have : 1/2 ≤ u := hu; linarith)) _ hy hx
  intro u hu
  have h : 1/2 ≤ u := hu
  rw [Real.deriv_log, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
    ← one_div, div_le_iff₀ (by linarith : 0 < u)]
  linarith

/-- The logarithm series agrees with the composed jet through the given order. -/
private theorem log_truncation (b : ℕ → ℝ) (k : ℕ) :
    let P (x : ℝ) := 1 + ∑ j ∈ Finset.range (k+1), (if j = 0 then 0 else b j) * x^j
    (fun x => Real.log (P x) - ∑ j ∈ Finset.range (k+1), (logJet b).coeff j * x^j)
      =o[𝓝 0] (fun x : ℝ => x^k) := by
  let d (j : ℕ) := if j = 0 ∨ k < j then 0 else b j
  let p (x : ℝ) := ∑ j ∈ Finset.range (k+1), (if j = 0 then 0 else b j) * x^j
  have hp := truncation_series b k
  have hp0 : p 0 = 0 := (hp.coeff_zero (fun _ => 0)).symm.trans (by simp)
  have hl := hasFPowerSeriesAt_log_one_add
  rw [← hp0] at hl
  have h := (hl.comp hp).isBigO_sub_partialSum_pow (k+1)
  have h' := h.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self k))
  rw [← show (fun x : ℝ => ‖x^k‖) = (fun x : ℝ => ‖x‖^k) from
    funext fun x => norm_pow x k, isLittleO_norm_right] at h'
  convert h' using 1 <;> try rfl
  funext x
  simp only [zero_add, Function.comp_apply, FormalMultilinearSeries.partialSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by simpa using hj
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm (x ^ j)]
  change _ = (logJet d).coeff j * x^j
  apply congrArg (· * x^j)
  apply logJet_congr
  intro i hi hip
  simp [d, hip.ne', not_lt_of_ge (hi.trans hj')]

/-- The degree-two logarithm coefficient uses the compositions `2` and `1+1`. -/
private theorem logJet_two (b : ℕ → ℝ) : (logJet b).coeff 2 = b 2 - (b 1)^2/2 := by
  classical
  have hn : Composition.single 2 (by decide) ≠ Composition.ones 2 := by decide
  have h : ({Composition.single 2 (by decide), Composition.ones 2} : Finset _) = .univ := by
    rw [← Finset.card_eq_iff_eq_univ, composition_card]
    simp [hn]
  rw [logJet_coeff, ← h]
  norm_num [hn, logCoeff, Composition.single_length, Composition.single_blocksFun,
    Composition.ones_length, Composition.ones_blocksFun]
  ring

/-- The degree-three logarithm coefficient also uses the two ordered partitions of length two. -/
private theorem logJet_three (b : ℕ → ℝ) :
    (logJet b).coeff 3 = b 3 - b 1*b 2 + (b 1)^3/3 := by
  let x : Composition 3 := ⟨[1,2], by simp +contextual, by decide⟩
  let y : Composition 3 := ⟨[2,1], by simp +contextual, by decide⟩
  let s : Composition 3 := Composition.single 3 (by decide)
  let o : Composition 3 := Composition.ones 3
  have hs : s ∉ ({x, y, o} : Finset _) := by decide
  have hx : x ∉ ({y, o} : Finset _) := by decide
  have hy : y ≠ o := by decide
  have h : ({s, x, y, o} : Finset _) = .univ := by
    rw [← Finset.card_eq_iff_eq_univ, composition_card]
    simp [hs, hx, hy]
  rw [logJet_coeff, ← h, Finset.sum_insert hs, Finset.sum_insert hx,
    Finset.sum_insert (by simpa using hy), Finset.sum_singleton]
  have ex : (∏ i, b (x.blocksFun i)) = b 1 * b 2 := by
    change (∏ i : Fin 2, b (x.blocksFun i)) = _
    rw [Fin.prod_univ_two]
    rfl
  have ey : (∏ i, b (y.blocksFun i)) = b 2 * b 1 := by
    change (∏ i : Fin 2, b (y.blocksFun i)) = _
    rw [Fin.prod_univ_two]
    rfl
  rw [ex, ey]
  change logCoeff 1 * _ + (logCoeff 2 * _ + (logCoeff 2 * _ + logCoeff 3 * _)) = _
  norm_num [logCoeff, s, o, Composition.single_length, Composition.single_blocksFun,
    Composition.ones_length, Composition.ones_blocksFun]
  ring

/-- An expansion of the normalised sequence gives an expansion of its logarithm. -/
theorem OMA.solution : OMA.R_oeis_a393831_R1.H3 := by
  intro g b a hb hbexp
  let c (j : ℕ) := if j = 0 then -a else (logJet b).coeff j
  have hc0 : (logJet b).coeff 0 = 0 := by
    change ((ofScalars ℝ logCoeff).comp (ofScalars ℝ b)) 0 1 = 0
    rw [comp_coeff_zero'', ← coeff, coeff_ofScalars]
    simp [logCoeff]
  have hc1 : (logJet b).coeff 1 = b 1 := by
    change ((ofScalars ℝ logCoeff).comp (ofScalars ℝ b)) 1 1 = b 1
    rw [comp_coeff_one]
    simp [logCoeff, ofScalars]
  refine ⟨c, by simp [c], by simp [c, hc1], by simpa [c] using logJet_two b,
    by simpa [c] using logJet_three b, ?_⟩
  intro k
  let P (x : ℝ) := 1 + ∑ j ∈ Finset.range (k+1), (if j = 0 then 0 else b j) * x^j
  let z (n : ℕ) : ℝ := (n:ℝ)⁻¹
  let f (n : ℕ) := Real.exp a * g n
  have hz : Tendsto z atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hP0 : P 0 = 1 := by
    change 1 + _ = 1
    apply add_eq_left.mpr
    exact Finset.sum_eq_zero fun j _ => by by_cases hj : j = 0 <;> simp [hj]
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hP : Tendsto (P ∘ z) atTop (𝓝 1) := hP0 ▸ hPc.continuousAt.tendsto.comp hz
  have hf : Tendsto f atTop (𝓝 1) := by
    have h : Tendsto (fun n => f n - 1) atTop (𝓝 0) := by simpa [f, hb] using hbexp 0
    simpa using h.add_const 1
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ)^k * (f n - P (z n))) atTop (𝓝 0) := by
    convert hbexp k using 1
    funext n
    congr 2
    simp only [P, z, div_eq_mul_inv, inv_pow]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ k)),
      ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
    simp only [if_true, hb, pow_zero, inv_one, mul_one, add_zero]
    rw [add_comm 1]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  have hfpos : ∀ᶠ n in atTop, (1:ℝ)/2 < f n := hf (Ioi_mem_nhds (by norm_num))
  have hPpos : ∀ᶠ n in atTop, (1:ℝ)/2 < P (z n) := hP (Ioi_mem_nhds (by norm_num))
  have hlogdiff : Tendsto (fun n : ℕ => (n:ℝ)^k * (Real.log (f n) - Real.log (P (z n))))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun n : ℕ => 2 * ‖(n:ℝ)^k * (f n - P (z n))‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hfpos, hPpos] with n hn hm
      have hpow : 0 ≤ (n : ℝ)^k := by positivity
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow]
      calc
        _ ≤ (n : ℝ)^k * (2 * |f n - P (z n)|) :=
          mul_le_mul_of_nonneg_left (log_close hn.le hm.le) hpow
        _ = _ := by ring
    · simpa using (hdiff.norm.const_mul 2)
  have hr := (log_truncation b k).comp_tendsto hz
  have hrem := (isLittleO_iff_tendsto' (f := fun n => Real.log (P (z n)) -
    ∑ j ∈ Finset.range (k+1), (logJet b).coeff j * (z n)^j) (g := fun n => (z n)^k)
    (by filter_upwards [eventually_gt_atTop 0] with n hn using
      fun h => False.elim ((pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hn.ne'))) h))).mp hr
  have hrem' : Tendsto (fun n : ℕ => (n:ℝ)^k * (Real.log (P (z n)) -
      ∑ j ∈ Finset.range (k+1), (logJet b).coeff j / (n:ℝ)^j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, z, div_eq_mul_inv, inv_pow, mul_comm] using hrem
  have htotal := hlogdiff.add hrem'
  rw [add_zero] at htotal
  refine htotal.congr' ?_
  filter_upwards [hfpos] with n hn
  have hgn : g n ≠ 0 := by
    intro h
    norm_num [f, h] at hn
  simp only [f, Real.log_mul (Real.exp_ne_zero _) hgn, Real.log_exp]
  have hsum : (∑ j ∈ Finset.range (k+1), c j / (n:ℝ)^j) =
      -a + ∑ j ∈ Finset.range (k+1), (logJet b).coeff j / (n:ℝ)^j := by
    have h0 : 0 ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
    rw [← Finset.sum_erase_add _ _ h0, ← Finset.sum_erase_add _ _ h0]
    simp only [c, if_pos rfl, pow_zero, div_one, hc0, add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hsum]
  ring
