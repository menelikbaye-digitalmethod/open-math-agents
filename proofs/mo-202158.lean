import OMAStatements.S_mo_202158

namespace Proof_S_mo_202158

open Complex
open scoped Topology BigOperators
open Filter Set

-- Pairing the positive and negative terms gives a summable bound near s = 1.
private lemma rpow_pair_bound {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
    ‖((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s)‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let f : ℝ → ℝ := fun x => x ^ (-s)
  let f' : ℝ → ℝ := fun x => (-s) * x ^ ((-s) - 1)
  have hd (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) : HasDerivAt f (f' x) x := by
    simpa [f, f', mul_comm] using Real.hasDerivAt_rpow_const (p := -s) (Or.inl (by linarith [hx.1] : x ≠ 0))
  have hb (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖f' x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    dsimp [f']
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.1]),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    apply mul_le_mul hs.2 _ (Real.rpow_nonneg (by linarith [hx.1]) _) (by norm_num)
    calc
      x ^ (-s - 1) ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hn'.trans hx.1) (by linarith [hs.1])
      _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)
  have hx : (n : ℝ) + a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hy : (n : ℝ) + 1 - a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖deriv f x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    rw [(hd x hx).deriv]
    exact hb x hx
  refine ((convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (fun x hx => (hd x hx).differentiableAt)
    hb' hy hx).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

private lemma hurwitz_odd_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1 =
      (Real.pi : ℂ) * Complex.cot (Real.pi * (a : ℂ)) / 2 := by
  have hpos (n : ℕ) : 0 < (n : ℝ) + a := by have := ha.1; positivity
  have hpos' (n : ℕ) : 0 < (n : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
  let F (s : ℝ) (n : ℕ) : ℂ :=
    (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s) : ℝ)
  have hF (s : ℝ) (n : ℕ) :
      F s n = 1 / ((n : ℂ) + (a : ℂ)) ^ (s : ℂ) -
        1 / ((n : ℂ) + 1 - (a : ℂ)) ^ (s : ℂ) := by
    simp only [F, Complex.ofReal_sub, Complex.ofReal_cpow (hpos _).le,
      Complex.ofReal_cpow (hpos' _).le, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.cpow_neg, one_div]
  have hc (n : ℕ) : ContinuousAt (fun s => F s n) 1 := by
    apply Complex.continuous_ofReal.continuousAt.comp
    exact ((Real.continuous_const_rpow (hpos _).ne').comp continuous_neg).continuousAt.sub
      ((Real.continuous_const_rpow (hpos' _).ne').comp continuous_neg).continuousAt
  let l := 𝓝[>] (1 : ℝ)
  have hs : ∀ᶠ s in l, s ∈ Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  let bound (n : ℕ) : ℝ := if n = 0 then ‖F 1 0‖ + 1 else 2 * (n : ℝ) ^ (-2 : ℝ)
  have hsum : Summable bound := by
    apply (summable_nat_add_iff 1).mp
    simpa [bound] using
      (summable_nat_add_iff 1).mpr (((Real.summable_nat_rpow).mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 2)
  have hb0 : ∀ᶠ s in l, ‖F s 0‖ < ‖F 1 0‖ + 1 :=
    ((hc 0).norm.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have hb' (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
      ‖F s n‖ ≤ bound n := by
    rw [show ‖F s n‖ = _ from Complex.norm_real _]
    simpa only [bound, if_neg hn] using rpow_pair_bound ha hs n hn
  have hlim : Tendsto (fun s => ∑' n, F s n) l (𝓝 (∑' n, F 1 n)) := by
    apply tendsto_tsum_of_dominated_convergence hsum (fun n => (hc n).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hs, hb0] with s hs h0 n
    by_cases hn : n = 0
    · simpa [bound, hn] using h0.le
    · exact hb' s ⟨hs.1.le, hs.2⟩ n hn
  have hlim' : Tendsto (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ))
      l (𝓝 (2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1)) := by
    have hh := (HurwitzZeta.differentiable_hurwitzZetaOdd (a : UnitAddCircle) 1).continuousAt
    exact tendsto_const_nhds.mul <| hh.tendsto.comp <|
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun s => ∑' n, F s n) =ᶠ[l]
      (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ)) := by
    filter_upwards [hs] with s hs
    have hh := HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le, ha.2.le⟩
      (s := (s : ℂ)) (by simpa using hs.1)
    simpa only [hF, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      (hh.mul_left (2 : ℂ)).tsum_eq
  have htotal := tendsto_nhds_unique (hlim.congr' heq) hlim'
  have hz : (a : ℂ) ∈ integerComplement := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hka : (k : ℝ) = a := by exact_mod_cast hk
    have hk1 : (0 : ℤ) < k := by exact_mod_cast (hka ▸ ha.1)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (hka ▸ ha.2)
    omega
  have hsplit : (∑' n : ℕ, F 1 n) =
      1 / (a : ℂ) + ∑' n : ℕ, (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) := by
    have hp : Summable fun n : ℕ => 1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1)) := by
      simpa only [cotTerm, one_div] using summable_cotTerm hz
    let g (n : ℕ) : ℂ := 1 / ((a : ℂ) + n)
    have hg : Tendsto g atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ht.inv_tendsto_atTop
      simpa [g, Function.comp_def, one_div] using hh
    have hF' (n : ℕ) : F 1 n =
        (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) + (g n - g (n + 1)) := by
      rw [hF, Complex.ofReal_one, Complex.cpow_one, Complex.cpow_one]
      have he : ((a : ℂ) - (n + 1)) = -((n : ℂ) + 1 - (a : ℂ)) := by ring
      simp only [g, Nat.cast_add, Nat.cast_one, he, div_neg]
      abel_nf
    have hFsum : Summable (F 1) := hsum.of_norm_bounded (by
      intro n
      by_cases hn : n = 0
      · subst n
        simp [bound]
      · exact hb' 1 (by norm_num) n hn)
    apply HasSum.tsum_eq
    apply (hFsum.hasSum_iff_tendsto_nat).mpr
    have hh := hp.hasSum.tendsto_sum_nat.add ((tendsto_const_nhds (x := g 0)).sub hg)
    convert hh using 1
    · ext n
      simp only [hF', Finset.sum_add_distrib]
      congr 1
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    · simp [g, add_comm]
  rw [hsplit, ← cot_series_rep' hz] at htotal
  linear_combination - htotal / 2


private noncomputable def cotRatio (z : ℂ) : ℂ := (z + 1) / (Complex.I * (1 - z))

private lemma sum_units_eq {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) : ∑ u : (ZMod N)ˣ, f u = ∑ x, f x := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ.filter IsUnit : Finset (ZMod N)), f x := by
      apply Finset.sum_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N))
      · intro u _
        simp [u.isUnit]
      · intro u _ v _ hv
        exact Units.ext hv
      · intro x hx
        have hu := (Finset.mem_filter.mp hx).2
        exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
      · intros
        rfl
    _ = _ := by
      apply Finset.sum_filter_of_ne
      intro x _ hx
      exact not_not.mp (not_imp_not.mpr (hf x) hx)

-- The cotangent sum is proportional to the odd Dirichlet L-function at 1.
private lemma odd_ratio_sum_std_ne_zero {N : ℕ} [NeZero N] (hN : 1 < N)
    (ψ : DirichletCharacter ℂ N) (hψ : ψ.Odd) :
    (∑ u : (ZMod N)ˣ, ψ u * cotRatio (ZMod.stdAddChar (u : ZMod N))) ≠ 0 := by
  classical
  have hn : ψ ≠ 1 := by
    intro he
    have h : ψ (-1) = -1 := hψ
    rw [he, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod N))] at h
    norm_num at h
  have hnonzero := ψ.LFunction_apply_one_ne_zero hn
  rw [DirichletCharacter.LFunction, ZMod.LFunction_def_odd hψ.to_fun] at hnonzero
  rw [sum_units_eq (fun x => ψ x * cotRatio (ZMod.stdAddChar x))
    (fun x hx => by rw [MulChar.map_nonunit _ hx, zero_mul])]
  intro h
  apply hnonzero
  have hs :
      (∑ j : ZMod N, ψ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 1) =
        ((Real.pi : ℂ) / 2) * ∑ j : ZMod N, ψ j * cotRatio (ZMod.stdAddChar j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hu : IsUnit j
    · have hj : j ≠ 0 := by
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
        exact hu.ne_zero
      have hval : 0 < j.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hj)
      have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hx : (j.val : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast hval) hN',
        (div_lt_one hN').mpr (by exact_mod_cast ZMod.val_lt j)⟩
      rw [ZMod.toAddCircle_apply, hurwitz_odd_one hx, Complex.cot_pi_eq_exp_ratio,
        ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      push_cast
      unfold cotRatio
      ring_nf
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul, mul_zero]
  simp [hs, h]

private lemma pow_mod_period {N : ℕ} {z : ℂ} (hz : z ^ N = 1) {a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) : z ^ a = z ^ b :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff a b N).mp hab) hz

private lemma stdAddChar_eq_pow {N : ℕ} [NeZero N] (j : ZMod N) :
    ZMod.stdAddChar j = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ j.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma odd_ratio_sum_ne_zero {N : ℕ} [NeZero N] (hN : 1 < N)
    (ψ : DirichletCharacter ℂ N) (hψ : ψ.Odd) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ N) :
    (∑ u : (ZMod N)ˣ, ψ u * cotRatio (ξ ^ (u : ZMod N).val)) ≠ 0 := by
  classical
  let z := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨k, -, hk'⟩ := hz.eq_pow_of_pow_eq_one hξ.pow_eq_one
  have hk : k.Coprime N := (hz.pow_iff_coprime (NeZero.pos N) k).mp (hk' ▸ hξ)
  subst ξ
  let v := ZMod.unitOfCoprime k hk
  have hpow (u : (ZMod N)ˣ) : (z ^ k) ^ (u : ZMod N).val = z ^ (↑(v * u) : ZMod N).val := by
    rw [← pow_mul]
    apply pow_mod_period hz.pow_eq_one
    simp [v]
  have hs :
      (∑ u : (ZMod N)ˣ, ψ u * cotRatio ((z ^ k) ^ (u : ZMod N).val)) =
        ψ (↑v⁻¹ : ZMod N) * ∑ u : (ZMod N)ˣ, ψ u * cotRatio (z ^ (u : ZMod N).val) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun u => ?_)
    change _ = ψ (↑v⁻¹ : ZMod N) * (ψ (↑(v * u) : ZMod N) * _)
    rw [hpow, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
    rfl
  rw [hs]
  apply mul_ne_zero (MulChar.apply_ne_zero_iff.mpr v⁻¹.isUnit)
  simpa only [stdAddChar_eq_pow] using odd_ratio_sum_std_ne_zero hN ψ hψ

open OMA.S_mo_202158

private lemma pow_half_eq_neg_one {p : ℕ} (hp : 0 < p) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 * p)) : z ^ p = -1 := by
  have hs : (z ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm p 2, hz.pow_eq_one]
  exact (sq_eq_one_iff.mp hs).resolve_left
    (hz.pow_ne_one_of_pos_of_lt hp.ne' (by omega))

private lemma alpha_telescope (z : ℂ) (hz : z ≠ 0) (h : ℕ) :
    (1 - z) * (1 + ∑ k ∈ Finset.Icc 1 h, (z ^ k + z⁻¹ ^ k)) =
      z⁻¹ ^ h - z ^ (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hI : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp)]
    simp only [pow_succ]
    linear_combination ih - z⁻¹ ^ h * mul_inv_cancel₀ hz

private lemma alpha_mul (p : ℕ) (hp : 0 < p) (hodd : Odd p) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 * p)) :
    (1 - z) * z ^ ((p - 1) / 2) * alpha p z = 2 := by
  let h := (p - 1) / 2
  have hh : h + (h + 1) = p := by dsimp [h]; rcases hodd with ⟨k, hk⟩; omega
  calc
    _ = z ^ h * ((1 - z) * alpha p z) := by ring
    _ = z ^ h * (z⁻¹ ^ h - z ^ (h + 1)) := by
      rw [alpha, alpha_telescope z (hz.ne_zero (by omega)) h]
    _ = 2 := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ (hz.ne_zero (by omega)), one_pow,
        ← pow_add, hh, pow_half_eq_neg_one hp hz]
      norm_num

private lemma square_root_primitive {p : ℕ} (hp : 0 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * p)) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ (4 * p) ∧ ξ ^ 2 = ζ := by
  obtain ⟨k, -, hk, hζk⟩ := (Complex.isPrimitiveRoot_iff ζ (2 * p) (by omega)).mp hζ
  have hk2 := hk.of_dvd_right (dvd_mul_right 2 p)
  have hkp := hk.of_dvd_right (dvd_mul_left p 2)
  have hk4 : k.Coprime (4 * p) := by
    rw [show (4 : ℕ) = 2 * 2 by decide]
    exact (hk2.mul_right hk2).mul_right hkp
  let ξ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / ((4 * p : ℕ) : ℂ)))
  refine ⟨ξ, Complex.isPrimitiveRoot_exp_of_coprime k (4 * p) (by omega) hk4, ?_⟩
  rw [← hζk]
  dsimp [ξ]
  rw [← Complex.exp_nat_mul]
  congr 1
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  ring

private def shiftUnit (p : ℕ) : (ZMod (4 * p))ˣ := by
  let x : ZMod (4 * p) := (2 * p + 1 : ℕ)
  have hx : x * x = 1 := by
    have h : (4 : ZMod (4 * p)) * p = 0 := by
      have h := ZMod.natCast_self (4 * p)
      push_cast at h
      exact h
    dsimp [x]
    push_cast
    linear_combination ((p : ZMod (4 * p)) + 1) * h
  exact ⟨x, x, hx, hx⟩

private lemma shiftUnit_coe (p : ℕ) :
    (shiftUnit p : ZMod (4 * p)) = (2 * p + 1 : ℕ) := rfl

private lemma unit_val_odd {p : ℕ} (u : (ZMod (4 * p))ˣ) :
    Odd (u : ZMod (4 * p)).val :=
  ((ZMod.val_coe_unit_coprime u).of_dvd_right ⟨2 * p, by omega⟩).odd_of_right

private lemma shift_pow {p : ℕ} (hp : 0 < p) [NeZero (4 * p)] {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (4 * p)) (u : (ZMod (4 * p))ˣ) :
    ξ ^ (↑(shiftUnit p * u) : ZMod (4 * p)).val = -(ξ ^ (u : ZMod (4 * p)).val) := by
  let n := (u : ZMod (4 * p)).val
  have hh : ξ ^ (2 * p) = -1 :=
    pow_half_eq_neg_one (p := 2 * p) (by omega) (by simpa only [show 2 * (2 * p) = 4 * p by omega] using hξ)
  have he : ξ ^ (↑(shiftUnit p * u) : ZMod (4 * p)).val = ξ ^ ((2 * p + 1) * n) := by
    apply pow_mod_period hξ.pow_eq_one
    simp [shiftUnit_coe, n]
  rw [he, pow_mul, pow_succ, hh, neg_one_mul, neg_pow]
  obtain ⟨k, hk⟩ := unit_val_odd u
  have ho : Odd n := ⟨k, hk⟩
  simp [ho.neg_one_pow, n]

private lemma chi_four_neg_one : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide

private lemma chi_four_shift {p : ℕ} (hodd : Odd p) :
    ZMod.χ₄ (2 * p + 1 : ℕ) = -1 := by
  apply ZMod.χ₄_nat_three_mod_four
  rcases hodd with ⟨k, hk⟩
  omega

private lemma chi_four_pow {p : ℕ} (hp : 0 < p) [NeZero (4 * p)] {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (4 * p)) (u : (ZMod (4 * p))ˣ) :
    (ZMod.χ₄ ((u : ZMod (4 * p)).val : ℕ) : ℂ) *
      (ξ ^ (u : ZMod (4 * p)).val) ^ p = ξ ^ p := by
  let n := (u : ZMod (4 * p)).val
  let η := ξ ^ p
  have hη2 : η ^ 2 = -1 := by
    rw [show η ^ 2 = ξ ^ (2 * p) by rw [← pow_mul, mul_comm]]
    exact pow_half_eq_neg_one (p := 2 * p) (by omega) (by simpa only [show 2 * (2 * p) = 4 * p by omega] using hξ)
  have hη4 : η ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hη2]; norm_num
  have hn : n % 2 = 1 := (Nat.odd_iff.mp (unit_val_odd u))
  change (ZMod.χ₄ (n : ℕ) : ℂ) * (ξ ^ n) ^ p = η
  rw [pow_right_comm, show ξ ^ p = η from rfl,
    pow_mod_period (N := 4) hη4 (b := n % 4) (by simp [ZMod.natCast_mod]),
    ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
  by_cases hn4 : n % 4 = 1
  · simp [hn4]
  · have hn4' : n % 4 = 3 := by omega
    rw [hn4', if_neg (by decide), Int.cast_neg, Int.cast_one, pow_succ, hη2]
    ring

-- The geometric sum defining the element is a difference of two cotangent values.
private lemma alpha_from_cot {p : ℕ} (hp : 0 < p) (hodd : Odd p) [NeZero (4 * p)]
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (4 * p)) (u : (ZMod (4 * p))ˣ) :
    let q := ξ ^ (u : ZMod (4 * p)).val
    (ZMod.χ₄ ((u : ZMod (4 * p)).val : ℕ) : ℂ) * (cotRatio q - cotRatio (-q)) =
      (2 * ξ ^ p / Complex.I) * alpha p (q ^ 2) := by
  dsimp only
  let q := ξ ^ (u : ZMod (4 * p)).val
  let z := q ^ 2
  let c : ℂ := (ZMod.χ₄ ((u : ZMod (4 * p)).val : ℕ) : ℂ)
  let h := (p - 1) / 2
  have hq : IsPrimitiveRoot q (4 * p) := hξ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hz : IsPrimitiveRoot z (2 * p) := by
    simpa [z, show 4 * p / 2 = 2 * p by omega] using hq.pow_of_dvd (p := 2) (by decide) (by exact ⟨2 * p, by omega⟩)
  have hq2 : q ^ 2 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have hqm : 1 - q ≠ 0 := sub_ne_zero.mpr (fun he => hq2 (by rw [← he, one_pow]))
  have hqp : 1 - -q ≠ 0 := sub_ne_zero.mpr (fun he => hq2 (by
    have he' : q = -1 := by linear_combination he
    rw [he']; norm_num))
  have ha := alpha_mul p hp hodd hz
  have hc : c * (q * z ^ h) = ξ ^ p := by
    have he : 2 * h + 1 = p := by dsimp [h]; rcases hodd with ⟨k, hk⟩; omega
    have hh : q * z ^ h = q ^ p := by
      change q * (q ^ 2) ^ h = q ^ p
      rw [← pow_mul, ← pow_succ', he]
    rw [hh]
    exact chi_four_pow hp hξ u
  have he : cotRatio q - cotRatio (-q) = 4 * q / (Complex.I * (1 - z)) := by
    have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hq2)
    unfold cotRatio
    field_simp
    dsimp [z]
    ring
  have hzh : z ^ h ≠ 0 := pow_ne_zero _ (hz.ne_zero (by omega))
  have halpha : alpha p z = 2 / ((1 - z) * z ^ h) :=
    (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hq2)) hzh)).mpr (by simpa [h, mul_comm] using ha)
  change c * (cotRatio q - cotRatio (-q)) = (2 * ξ ^ p / Complex.I) * alpha p z
  rw [he, halpha, ← hc]
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hq2)
  field_simp
  ring

private lemma cast_val_mod {M N : ℕ} [NeZero N] (h : M ∣ N) (x : ZMod N) :
    (x.cast : ZMod M) = (x.val : ZMod M) := by
  rw [← ZMod.cast_natCast h, ZMod.natCast_zmod_val]

-- Twisting by the character modulo 4 makes the lifted character odd.
private lemma twisted_resolvent_ne_zero {p : ℕ} (hp : 0 < p) (hodd : Odd p) [NeZero (4 * p)]
    {Γ : Type*} [Group Γ]
    (r : (ZMod (4 * p))ˣ →* Γ) (hrneg : r (-1) = 1) (hrs : r (shiftUnit p) = 1)
    (χ : Γ →* ℂ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (4 * p)) :
    (∑ u : (ZMod (4 * p))ˣ, χ (r u) * alpha p ((ξ ^ (u : ZMod (4 * p)).val) ^ 2)) ≠ 0 := by
  classical
  let U := (ZMod (4 * p))ˣ
  let q : U → ℂ := fun u => ξ ^ (u : ZMod (4 * p)).val
  let d : 4 ∣ 4 * p := dvd_mul_right 4 p
  let c₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let C₄ : DirichletCharacter ℂ (4 * p) := c₄.changeLevel d
  let θ : DirichletCharacter ℂ (4 * p) := MulChar.ofUnitHom ((χ.comp r).toHomUnits)
  let ψ : DirichletCharacter ℂ (4 * p) := θ * C₄
  have hθ (u : U) : θ u = χ (r u) := by simp [θ]
  have hC (u : U) : C₄ u = c₄ ((u : ZMod (4 * p)).cast : ZMod 4) :=
    DirichletCharacter.changeLevel_eq_cast_of_dvd c₄ d u
  have hψ (u : U) : ψ u = χ (r u) * (ZMod.χ₄ ((u : ZMod (4 * p)).val : ℕ) : ℂ) := by
    simp only [ψ, MulChar.mul_apply]
    rw [hθ, hC, cast_val_mod d]
    rfl
  have hneg_ψ : ψ.Odd := by
    change ψ ((-1 : U) : ZMod (4 * p)) = -1
    simp only [ψ, MulChar.mul_apply]
    rw [hθ, hrneg, map_one, one_mul, hC]
    have hn : ((((-1 : U) : ZMod (4 * p)).cast) : ZMod 4) = -1 := by
      change ((-1 : ZMod (4 * p)).cast : ZMod 4) = -1
      rw [ZMod.cast_neg d, ZMod.cast_one d]
    rw [hn]
    change (ZMod.χ₄ (-1 : ZMod 4) : ℂ) = -1
    rw [chi_four_neg_one]
    norm_num
  have hshift_ψ : ψ (shiftUnit p : ZMod (4 * p)) = -1 := by
    simp only [ψ, MulChar.mul_apply]
    rw [hθ, hrs, map_one, one_mul, hC, shiftUnit_coe,
      ZMod.cast_natCast d]
    change (ZMod.χ₄ (2 * p + 1 : ℕ) : ℂ) = -1
    rw [chi_four_shift hodd]
    norm_num
  have hnonzero := odd_ratio_sum_ne_zero (by omega : 1 < 4 * p) ψ hneg_ψ hξ
  let S := ∑ u : U, ψ u * cotRatio (q u)
  have hS : S ≠ 0 := hnonzero
  have hpairs : (∑ u : U, ψ u * cotRatio (-q u)) = -S := by
    rw [show -S = ∑ u : U, -(ψ u * cotRatio (q u)) by simp [S, Finset.sum_neg_distrib]]
    refine Fintype.sum_equiv (Equiv.mulLeft (shiftUnit p)) _ _ (fun u => ?_)
    change _ = -(ψ (↑(shiftUnit p * u) : ZMod (4 * p)) * cotRatio (q (shiftUnit p * u)))
    have hq : q (shiftUnit p * u) = -q u := shift_pow hp hξ u
    rw [hq, Units.val_mul, map_mul, hshift_ψ]
    ring
  have ht :
      (∑ u : U, ψ u * (cotRatio (q u) - cotRatio (-q u))) = 2 * S := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hpairs]
    change S - -S = 2 * S
    ring
  have hterm (u : U) :
      ψ u * (cotRatio (q u) - cotRatio (-q u)) =
        (2 * ξ ^ p / Complex.I) * (χ (r u) * alpha p (q u ^ 2)) := by
    rw [hψ, mul_assoc, alpha_from_cot hp hodd hξ u]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at ht
  intro h
  have hh : (∑ u : U, χ (r u) * alpha p (q u ^ 2)) = 0 := h
  rw [hh, mul_zero] at ht
  exact hS ((mul_eq_zero.mp ht.symm).resolve_left two_ne_zero)
open scoped BigOperators IsMulCommutative

private lemma coefficients_zero {Γ : Type*} [Group Γ] [IsMulCommutative Γ] [Fintype Γ]
    (c : Γ → ℚ) (hc : ∀ χ : Γ →* ℂ, ∑ σ, (c σ : ℂ) * χ σ⁻¹ = 0) : ∀ σ, c σ = 0 := by
  classical
  let : Fintype (Γ →* ℂ) :=
    Fintype.ofEquiv Γ ((MonoidHom.toHomUnitsMulEquiv (G := Γ) (M := ℂ)).toEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Γ ℂ).some.toEquiv).symm
  have hcard : Fintype.card (Γ →* ℂ) = Fintype.card Γ :=
    Fintype.card_congr ((MonoidHom.toHomUnitsMulEquiv (G := Γ) (M := ℂ)).toEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Γ ℂ).some.toEquiv)
  let T : (Γ → ℂ) →ₗ[ℂ] ℂ :=
    ∑ σ : Γ, (c σ : ℂ) • LinearMap.proj (R := ℂ) σ⁻¹
  have hT (f : Γ → ℂ) : T f = ∑ σ, (c σ : ℂ) * f σ⁻¹ := by
    simp [T]
  have hspan : Submodule.span ℂ (Set.range fun χ : Γ →* ℂ => (χ : Γ → ℂ)) = ⊤ :=
    (linearIndependent_monoidHom Γ ℂ).span_eq_top_of_card_eq_finrank' (by
      rw [Module.finrank_pi, hcard])
  have hker : (⊤ : Submodule ℂ (Γ → ℂ)) ≤ LinearMap.ker T := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [hT]; exact hc χ)
  intro σ
  have hh := LinearMap.mem_ker.mp (hker (show Pi.single σ⁻¹ (1 : ℂ) ∈
      (⊤ : Submodule ℂ (Γ → ℂ)) from Submodule.mem_top))
  apply (Rat.cast_injective (α := ℂ))
  simpa [hT, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using hh

-- Character sums detect any rational linear relation among the conjugates.
private lemma normal_from_resolvents {K : Type*} [Field K] [Algebra ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] [IsMulCommutative (K ≃ₐ[ℚ] K)]
    {U : Type*} [Group U] [Fintype U]
    (r : U →* (K ≃ₐ[ℚ] K)) (hr : Function.Surjective r) (ι : K →ₐ[ℚ] ℂ) (a : K)
    (ha : ∀ χ : (K ≃ₐ[ℚ] K) →* ℂ, (∑ u, χ (r u) * ι (r u a)) ≠ 0) :
    LinearIndependent ℚ (fun σ : K ≃ₐ[ℚ] K => σ a) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply coefficients_zero
  intro χ
  let R := ∑ u : U, χ (r u) * ι (r u a)
  have hshift (σ : K ≃ₐ[ℚ] K) :
      ∑ u : U, χ (r u) * ι (r u (σ a)) = χ σ⁻¹ * R := by
    obtain ⟨v, rfl⟩ := hr σ
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulRight v)
    intro u
    have hh : χ (r v)⁻¹ * χ (r (u * v)) = χ (r u) := by
      rw [map_mul, map_mul, ← mul_assoc, mul_comm (χ (r v)⁻¹) (χ (r u)), mul_assoc]
      rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    calc
      _ = (χ (r v)⁻¹ * χ (r (u * v))) * ι (r (u * v) a) := by
        rw [hh, map_mul r, AlgEquiv.mul_apply]
      _ = _ := by simp [mul_assoc]
  have hz (u : U) : ∑ σ, (c σ : ℂ) * ι (r u (σ a)) = 0 := by
    have hh := congrArg (fun x => ι (r u x)) hc
    simpa [map_sum, Algebra.smul_def, map_mul] using hh
  have hv : (∑ σ, (c σ : ℂ) * χ σ⁻¹) * R = 0 := by
    calc
      _ = ∑ σ, (c σ : ℂ) * (∑ u, χ (r u) * ι (r u (σ a))) := by
        rw [Finset.sum_mul]
        simp only [hshift, mul_assoc]
      _ = ∑ u, χ (r u) * (∑ σ, (c σ : ℂ) * ι (r u (σ a))) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        ext
        congr 1
        ext
        ring
      _ = 0 := by simp [hz]
  have hsum := (mul_eq_zero.mp hv).resolve_right (ha χ)
  simpa using hsum


open IntermediateField
open scoped IsMulCommutative

private lemma normal_alpha (p : ℕ) (ζ : ℂ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hζ : IsPrimitiveRoot ζ (2 * p)) (a : ℚ⟮ζ + ζ⁻¹⟯) (ha : (a : ℂ) = alpha p ζ) :
    LinearIndependent ℚ (fun σ : ℚ⟮ζ + ζ⁻¹⟯ ≃ₐ[ℚ] ℚ⟮ζ + ζ⁻¹⟯ => σ a) ∧
      Submodule.span ℚ (Set.range fun σ : ℚ⟮ζ + ζ⁻¹⟯ ≃ₐ[ℚ] ℚ⟮ζ + ζ⁻¹⟯ => σ a) = ⊤ := by
  classical
  have hp0 : 0 < p := hp.pos
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let : NeZero (2 * p) := ⟨by omega⟩
  let : NeZero (4 * p) := ⟨by omega⟩
  let K := ℚ⟮ζ + ζ⁻¹⟯
  let L := ℚ⟮ζ⟯
  let Γ := K ≃ₐ[ℚ] K
  let U := (ZMod (4 * p))ˣ
  have hζL : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hKL : K ≤ L := IntermediateField.adjoin_simple_le_iff.mpr (L.add_mem hζL (L.inv_mem hζL))
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let : Algebra K L := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let : IsCyclotomicExtension {2 * p} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 * p) ℚ ℂ L hζ).mpr rfl
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {2 * p} ℚ L
  let : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom ι
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {2 * p} ℚ L
  let : FiniteDimensional ℚ K := FiniteDimensional.of_injective ι.toLinearMap ι.injective
  let : Fintype Γ := Fintype.ofFinite Γ
  let z : L := ⟨ζ, hζL⟩
  have hz : IsPrimitiveRoot z (2 * p) := by
    refine ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l ?_⟩
    exact congrArg (fun w : L => (w : ℂ)) hl
  let C : (L ≃ₐ[ℚ] L) ≃* (ZMod (2 * p))ˣ :=
    IsCyclotomicExtension.autEquivPow L (Polynomial.cyclotomic.irreducible_rat (by omega))
  have hC (σ : L ≃ₐ[ℚ] L) : C σ = hz.autToPow ℚ σ := by
    change (IsCyclotomicExtension.zeta_spec (2 * p) ℚ L).autToPow ℚ σ = hz.autToPow ℚ σ
    rw [(IsCyclotomicExtension.zeta_spec (2 * p) ℚ L).autToPow_eq_modularCyclotomicCharacter
      (2 * p) ℚ σ, hz.autToPow_eq_modularCyclotomicCharacter (2 * p) ℚ σ]
  have hpow (u : (ZMod (2 * p))ˣ) : C.symm u z = z ^ (u : ZMod (2 * p)).val := by
    have hh := (hz.autToPow_spec ℚ (C.symm u)).symm
    rw [← hC, C.apply_symm_apply] at hh
    exact hh
  -- Restrict automorphisms of the cyclotomic field to the real subfield.
  let r₂ : (ZMod (2 * p))ˣ →* Γ :=
    (AlgEquiv.restrictNormalHom K : (L ≃ₐ[ℚ] L) →* Γ).comp C.symm.toMonoidHom
  have hrest (u : (ZMod (2 * p))ˣ) (b : K) :
      ι (r₂ u b) = C.symm u (ι b) :=
    (AlgEquiv.restrictNormal_commutes (C.symm u) K b)
  have hr₂neg : r₂ (-1) = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    have hx' : x = ζ + ζ⁻¹ := Set.mem_singleton_iff.mp hx
    subst x
    let b : K := ⟨ζ + ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    change r₂ (-1) b = b
    have hb : ι b = z + z⁻¹ := Subtype.ext rfl
    have hpow' : C.symm (-1) z = z⁻¹ := by
      rw [hpow]
      have hval : ((-1 : (ZMod (2 * p))ˣ) : ZMod (2 * p)).val = 2 * p - 1 := by
        change (-1 : ZMod (2 * p)).val = _
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * p ≠ 0 by omega)
        rw [hn, ZMod.val_neg_one]
        simp
      rw [hval]
      have hzn : z ≠ 0 := hz.ne_zero (by omega)
      apply mul_right_cancel₀ hzn
      rw [inv_mul_cancel₀ hzn, ← pow_succ, Nat.sub_add_cancel (by omega), hz.pow_eq_one]
    apply ι.injective
    change ι (r₂ (-1) b) = ι b
    rw [hrest, hb, map_add, map_inv₀, hpow', inv_inv, add_comm]
  let d : 2 * p ∣ 4 * p := ⟨2, by omega⟩
  let r : U →* Γ := r₂.comp (ZMod.unitsMap d)
  have hr : Function.Surjective r :=
    (AlgEquiv.restrictNormalHom_surjective L).comp (C.symm.surjective.comp (ZMod.unitsMap_surjective d))
  have hrneg : r (-1) = 1 := by
    have hn : ZMod.unitsMap d (-1) = -1 := by
      apply Units.ext
      change ((-1 : ZMod (4 * p)).cast : ZMod (2 * p)) = -1
      rw [ZMod.cast_neg d, ZMod.cast_one d]
    change r₂ (ZMod.unitsMap d (-1)) = 1
    rw [hn, hr₂neg]
  have hrshift : r (shiftUnit p) = 1 := by
    have hm : ZMod.unitsMap d (shiftUnit p) = 1 := by
      apply Units.ext
      rw [ZMod.unitsMap_val, shiftUnit_coe, ZMod.cast_natCast d]
      simp
    change r₂ (ZMod.unitsMap d (shiftUnit p)) = 1
    rw [hm, map_one]
  obtain ⟨ξ, hξ, hξsq⟩ := square_root_primitive hp0 hζ
  have hι : ι a = 1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (z ^ k + z⁻¹ ^ k) := by
    apply Subtype.ext
    change (a : ℂ) = _
    simpa [z, alpha] using ha
  have hconj (u : U) : (r u a : ℂ) = alpha p ((ξ ^ (u : ZMod (4 * p)).val) ^ 2) := by
    let v := ZMod.unitsMap d u
    have hrest' : (r u a : ℂ) = (C.symm v (ι a) : ℂ) :=
      congrArg (fun w : L => (w : ℂ)) (hrest v a)
    have hz' : ζ ^ (v : ZMod (2 * p)).val = (ξ ^ (u : ZMod (4 * p)).val) ^ 2 := by
      calc
        _ = ζ ^ (u : ZMod (4 * p)).val := by
          apply pow_mod_period hζ.pow_eq_one
          rw [ZMod.natCast_zmod_val, ZMod.unitsMap_val, cast_val_mod d]
        _ = _ := by rw [← hξsq, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hrest', hι, alpha]
    simp only [map_add, map_one, map_sum, map_pow, map_inv₀, hpow]
    change (L.val (1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        ((z ^ (v : ZMod (2 * p)).val) ^ k + ((z ^ (v : ZMod (2 * p)).val)⁻¹) ^ k))) = _
    simp only [map_add, map_one, map_sum, map_pow, map_inv₀]
    change 1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        ((ζ ^ (v : ZMod (2 * p)).val) ^ k + ((ζ ^ (v : ZMod (2 * p)).val)⁻¹) ^ k) = _
    rw [hz']
  have hli : LinearIndependent ℚ (fun σ : Γ => σ a) :=
    normal_from_resolvents r hr K.val a (by
      intro χ
      change (∑ u : U, χ (r u) * (r u a : ℂ)) ≠ 0
      simpa only [hconj] using twisted_resolvent_ne_zero hp0 hodd r hrneg hrshift χ hξ)
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ K)⟩

end Proof_S_mo_202158

theorem OMA.solution : type_of% @OMA.S_mo_202158.main := by
  exact Proof_S_mo_202158.normal_alpha
