import OMAReductions.R_mo_252839_R1

-- Derived from the merged proof of mo-252839.
-- The DoublingDigits declarations below are copied from that proof: its periodic
-- four-adic measure and qc compact set are exactly the data H1 asks for.

namespace DoublingDigits

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology

abbrev qd := Fin 4
abbrev qb (n : ℕ) := Fin n → qd
abbrev qe := ℕ → qd

private noncomputable def q9 (d : qd) : ℝ≥0 :=
  if d.val = 0 ∨ d.val = 3 then 1 / 10 else 7 / 10

private theorem amplitude_bounds (d : qd) : 1 / 10 ≤ q9 d ∧ q9 d ≤ 7 / 10 := by
  fin_cases d <;> norm_num [q9, ← NNReal.coe_le_coe]

private theorem amplitude_sum : (∑ d : qd, q9 d) = 8 / 5 := by
  apply NNReal.coe_injective
  push_cast
  norm_num [Fin.sum_univ_succ, q9]

private theorem mass_sum : (∑ d : qd, (q9 d : ℝ≥0∞)^2) = 1 := by
  have h : (∑ d : qd, (q9 d : ℝ≥0)^2) = 1 := by
    apply NNReal.coe_injective
    push_cast
    norm_num [Fin.sum_univ_succ, q9]
  exact_mod_cast h

private noncomputable def digitMeasure : Measure qd :=
  (PMF.ofFintype (fun d => (q9 d : ℝ≥0∞)^2) mass_sum).toMeasure

private instance : IsProbabilityMeasure digitMeasure := by
  unfold digitMeasure
  infer_instance

private theorem digitMeasure_singleton (d : qd) :
    digitMeasure {d} = (q9 d : ℝ≥0∞)^2 := by
  exact PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)

private noncomputable def digitProduct : Measure qe :=
  Measure.infinitePi (fun _ : ℕ => digitMeasure)

private instance : IsProbabilityMeasure digitProduct := by
  unfold digitProduct
  infer_instance

private def q2 : (n : ℕ) → qb n ≃ Fin (4^n)
  | 0 => (Equiv.ofUnique (qb 0) (Fin 1)).trans (finCongr (pow_zero 4).symm)
  | n + 1 =>
    (Fin.snocEquiv (fun _ => qd)).symm.trans
      ((Equiv.prodComm _ _).trans
        (((q2 n).prodCongr (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ 4 n).symm))))

private theorem wordIndex_step (n : ℕ) (w : qb (n + 1)) :
    (q2 (n + 1) w).val =
      4 * (q2 n (fun i => w i.castSucc)).val + (w (Fin.last n)).val := by
  simp [q2, Fin.snocEquiv, add_comm]
  rfl

private def q5 (a : qe) (n : ℕ) : qb n :=
  fun i => a i.val

private theorem prefix_sum (a : qe) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) =
      ((q2 n (q5 a n)).val : ℝ) / 4^n := by
  induction n with
  | zero =>
    have hz := (q2 0 (q5 a 0)).isLt
    norm_num at hz
    norm_num [show (q2 0 (q5 a 0)).val = 0 by omega]
  | succ n ih =>
    have hprefix : (fun i : Fin n => q5 a (n + 1) i.castSucc) = q5 a n := rfl
    rw [Finset.sum_range_succ, ih, wordIndex_step, hprefix]
    simp only [q5, Fin.val_last, Real.ofDigitsTerm, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp

private noncomputable def qa (n : ℕ) (k : ℤ) : Set ℝ :=
  Icc ((k : ℝ) / 4^n) (((k : ℝ) + 1) / 4^n)

private theorem ofDigits_mem_cell (a : qe) (n : ℕ) :
    Real.ofDigits a ∈ qa n ((q2 n (q5 a n)).val : ℤ) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a n, prefix_sum]
  simp only [qa, Nat.cast_ofNat, Int.cast_natCast, Set.mem_Icc]
  have hlo := Real.ofDigits_nonneg (fun i => a (i + n))
  have hhi := Real.ofDigits_le_one (fun i => a (i + n))
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_div]
    apply add_le_add le_rfl
    simpa only [one_div] using mul_le_of_le_one_right (by positivity) hhi

private noncomputable def q4 {n : ℕ} (w : qb n) : ℝ≥0 := ∏ i, q9 (w i)

private theorem wordAmplitude_sum (n : ℕ) :
    (∑ w : qb n, q4 w) = (8 / 5)^n := by
  simp only [q4]
  rw [← Fintype.prod_sum]
  simp [amplitude_sum, div_pow]

private theorem wordAmplitude_pos {n : ℕ} (w : qb n) : 0 < q4 w := by
  refine Finset.prod_pos fun i _ => ?_
  exact lt_of_lt_of_le (by norm_num) (amplitude_bounds (w i)).1

private theorem wordAmplitude_le {n : ℕ} (w : qb n) : q4 w ≤ (7 / 10)^n := by
  calc
    _ ≤ ∏ _ : Fin n, (7 / 10 : ℝ≥0) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => (amplitude_bounds (w i)).2)
    _ = _ := by simp [div_pow]

private def qf {n : ℕ} (w : qb n) : Set qe :=
  {a | q5 a n = w}

private theorem digitProduct_cylinder {n : ℕ} (w : qb n) :
    digitProduct (qf w) = (q4 w : ℝ≥0∞)^2 := by
  let t (i : ℕ) : Set qd := if hi : i < n then {w ⟨i, hi⟩} else ∅
  have ht {i : ℕ} (hi : i ∈ Finset.range n) : t i = {w ⟨i, Finset.mem_range.mp hi⟩} :=
    dif_pos _
  have hC : qf w = (↑(Finset.range n) : Set ℕ).pi t := by
    ext a
    constructor
    · intro ha i hi
      have h := congrFun (show q5 a n = w from ha) ⟨i, Finset.mem_range.mp hi⟩
      simpa only [ht hi, Set.mem_singleton_iff, q5] using h
    · intro ha
      change q5 a n = w
      funext i
      have hi : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
      simpa only [ht hi, Set.mem_singleton_iff, q5] using ha i.val hi
  rw [hC, digitProduct, Measure.infinitePi_pi (μ := fun _ : ℕ => digitMeasure)
    (s := Finset.range n) (t := t) (fun _ hi => ht hi ▸ measurableSet_singleton _)]
  rw [q4, ENNReal.ofNNReal_finsetProd, ← Finset.prod_pow]
  refine Finset.prod_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin n)) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ _ _ h => congrArg Fin.val h
  · intro j _
    exact ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩
  · intro i hi
    rw [ht hi, digitMeasure_singleton]

-- Push the weighted digit product to the unit interval.
private noncomputable def q8 : Measure ℝ :=
  digitProduct.map (Real.ofDigits (b := 4))

private instance : IsProbabilityMeasure q8 :=
  Measure.isProbabilityMeasure_map Real.continuous_ofDigits.aemeasurable

private theorem qp (n : ℕ) (k : ℤ) :
    digitProduct {a | ((q2 n (q5 a n)).val : ℤ) = k} ≤
      (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
  let S : Set qe := {a | ((q2 n (q5 a n)).val : ℤ) = k}
  rcases Set.eq_empty_or_nonempty S with hempty | ⟨a, ha⟩
  · change digitProduct S ≤ _
    rw [hempty, measure_empty]
    exact bot_le
  · have hS : S = qf (q5 a n) := by
      ext b
      change (((q2 n (q5 b n)).val : ℤ) = k) ↔ q5 b n = q5 a n
      change ((q2 n (q5 a n)).val : ℤ) = k at ha
      rw [← ha]
      exact ⟨fun h => (q2 n).injective (Fin.ext (Int.ofNat.inj h)),
        fun h => congrArg (fun w => ((q2 n w).val : ℤ)) h⟩
    change digitProduct S ≤ _
    rw [hS, digitProduct_cylinder]
    calc
      _ ≤ ((↑((7 / 10 : ℝ≥0)^n) : ℝ≥0∞))^2 := by
        gcongr
        exact wordAmplitude_le _
      _ = _ := by rw [ENNReal.coe_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

private theorem qq {x : ℝ} {n : ℕ} {k : ℤ} (hx : x ∈ qa n k) :
    k ≤ ⌊(4 : ℝ)^n * x⌋ ∧ ⌊(4 : ℝ)^n * x⌋ ≤ k + 1 := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply Int.le_floor.mpr
    have hh := (div_le_iff₀ hp).mp hx.1
    simpa [mul_comm x] using hh
  · have h : x * 4^n ≤ ((k + 1 : ℤ) : ℝ) := by
      simpa using (le_div_iff₀ hp).mp hx.2
    simpa [mul_comm x] using Int.floor_mono h

private instance : NullSingletonClass q8 := by
  constructor
  intro x
  have hle (n : ℕ) : q8 {x} ≤ 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
    let k : ℤ := ⌊(4 : ℝ)^n * x⌋
    let S (j : ℤ) : Set qe := {a | ((q2 n (q5 a n)).val : ℤ) = j}
    have hpre : (Real.ofDigits (b := 4)) ⁻¹' {x} ⊆ S k ∪ S (k - 1) := by
      intro a ha
      have hx : Real.ofDigits a = x := ha
      have hmem := ofDigits_mem_cell a n
      rw [hx] at hmem
      obtain ⟨hl, hr⟩ := qq hmem
      change ((q2 n (q5 a n)).val : ℤ) ≤ k at hl
      change k ≤ (q2 n (q5 a n)).val + 1 at hr
      have hh : ((q2 n (q5 a n)).val : ℤ) = k ∨
          ((q2 n (q5 a n)).val : ℤ) = k - 1 := by omega
      exact hh
    rw [q8, Measure.map_apply Real.continuous_ofDigits.measurable (measurableSet_singleton x)]
    apply (measure_mono hpre).trans
    apply (measure_union_le _ _).trans
    rw [two_mul]
    exact add_le_add (qp n k) (qp n (k - 1))
  have hlt : (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2) < 1 := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  have hlim : Tendsto (fun n : ℕ => 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle))
    bot_le

private theorem qn {n : ℕ} (w : qb n) :
    q8 (qa n ((q2 n w).val : ℤ)) = (q4 w : ℝ≥0∞)^2 := by
  let k := (q2 n w).val
  let l : ℝ := (k : ℝ) / 4^n
  let r : ℝ := ((k : ℝ) + 1) / 4^n
  have hc : qa n (k : ℤ) = Icc l r := by simp [qa, l, r]
  rw [← digitProduct_cylinder]
  apply le_antisymm
  · have heq : q8 (Icc l r) = q8 (Ioo l r) :=
      (measure_congr Ioo_ae_eq_Icc).symm
    rw [hc, heq]
    rw [q8, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Ioo]
    apply measure_mono
    intro a ha
    change Real.ofDigits a ∈ Ioo l r at ha
    have hoa := ofDigits_mem_cell a n
    let j := (q2 n (q5 a n)).val
    change Real.ofDigits a ∈ qa n (j : ℤ) at hoa
    have hp : (0 : ℝ) < 4^n := by positivity
    have hleft : (k : ℝ) < (j : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := ha.1.trans_le hoa.2
      simpa [l] using hh
    have hright : (j : ℝ) < (k : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := hoa.1.trans_lt ha.2
      simpa [r] using hh
    have hj : j = k := by
      norm_cast at hleft hright
      omega
    exact (q2 n).injective (Fin.ext hj)
  · rw [hc, q8, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc]
    apply measure_mono
    intro a ha
    have hw : q5 a n = w := ha
    have hh := ofDigits_mem_cell a n
    rw [hw, hc] at hh
    exact hh

-- Translate to the whole line and compute the mass of every grid qa.
private abbrev qg (z : ℤ) : ℝ → ℝ := fun x => (z : ℝ) + x

private noncomputable def q1 : Measure ℝ :=
  Measure.sum (fun z : ℤ => q8.map (qg z))

private theorem measurable_translate (z : ℤ) : Measurable (qg z) :=
  measurable_const.add measurable_id

private instance : NullSingletonClass q1 := by
  constructor
  intro x
  rw [q1, Measure.sum_apply _ (measurableSet_singleton x)]
  have hz (z : ℤ) : (q8.map (qg z)) {x} = 0 := by
    rw [Measure.map_apply (measurable_translate z) (measurableSet_singleton x)]
    have hpre : (qg z) ⁻¹' {x} = {x - (z : ℝ)} := by
      ext y
      change ((z : ℝ) + y = x) ↔ y = x - (z : ℝ)
      constructor <;> intro h <;> linarith
    rw [hpre, measure_singleton]
  simp [hz]

private theorem qo : q8 (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [q8, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc.compl]
  have hempty : Real.ofDigits (b := 4) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ha ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  rw [hempty, measure_empty]

private theorem qm {l r : ℝ} {z : ℤ}
    (hl : (z : ℝ) ≤ l) (hr : r ≤ (z : ℝ) + 1) :
    q1 (Icc l r) = q8 (Icc (l - (z : ℝ)) (r - (z : ℝ))) := by
  have hleft : q1 (Icc l r) = q1 (Ioo l r) :=
    (measure_congr Ioo_ae_eq_Icc).symm
  have hright : q8 (Ioo (l - (z : ℝ)) (r - (z : ℝ))) =
      q8 (Icc (l - (z : ℝ)) (r - (z : ℝ))) := measure_congr Ioo_ae_eq_Icc
  rw [hleft, ← hright, q1, Measure.sum_apply _ measurableSet_Ioo]
  rw [tsum_eq_single z]
  · rw [Measure.map_apply (measurable_translate z) measurableSet_Ioo]
    congr 1
    ext x
    change ((l < (z : ℝ) + x ∧ (z : ℝ) + x < r) ↔
      (l - (z : ℝ) < x ∧ x < r - (z : ℝ)))
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro j hj
    rw [Measure.map_apply (measurable_translate j) measurableSet_Ioo]
    apply measure_mono_null _ qo
    intro x hx hy
    change l < (j : ℝ) + x ∧ (j : ℝ) + x < r at hx
    change 0 ≤ x ∧ x ≤ 1 at hy
    rcases lt_or_gt_of_ne hj with h | h
    · have hjz : ((j : ℝ) + 1) ≤ (z : ℝ) := by exact_mod_cast (show j + 1 ≤ z by omega)
      linarith [hx.1, hy.2]
    · have hjz : ((z : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (show z + 1 ≤ j by omega)
      linarith [hx.2, hy.1]

private theorem ql (n : ℕ) (z : ℤ) (w : qb n) :
    q1 (qa n (z * 4^n + ((q2 n w).val : ℤ))) =
      (q4 w : ℝ≥0∞)^2 := by
  let k := (q2 n w).val
  let l : ℝ := (z : ℝ) + (k : ℝ) / 4^n
  let r : ℝ := (z : ℝ) + ((k : ℝ) + 1) / 4^n
  have hp : (0 : ℝ) < 4^n := by positivity
  have hcell : qa n (z * 4^n + (k : ℤ)) = Icc l r := by
    have hl : ((z * 4^n + (k : ℤ) : ℤ) : ℝ) / 4^n = l := by
      push_cast
      dsimp only [l]
      rw [add_div, mul_div_cancel_right₀ _ hp.ne']
    have hr : (((z * 4^n + (k : ℤ) : ℤ) : ℝ) + 1) / 4^n = r := by
      push_cast
      dsimp only [r]
      rw [add_assoc, add_div, mul_div_cancel_right₀ _ hp.ne']
    unfold qa
    rw [hl, hr]
  rw [hcell, qm (z := z)]
  · have heq : Icc (l - (z : ℝ)) (r - (z : ℝ)) = qa n (k : ℤ) := by
      simp [l, r, qa]
    rw [heq]
    exact qn w
  · dsimp only [l]
    exact le_add_of_nonneg_right (by positivity)
  · dsimp only [r]
    have hk : ((k : ℝ) + 1) ≤ (4 : ℝ)^n := by
      exact_mod_cast (show k + 1 ≤ 4^n from (q2 n w).isLt)
    linarith [(div_le_one hp).mpr hk]

private def lastDigit (k : ℤ) : qd :=
  ⟨(k % 4).toNat, by omega⟩

private noncomputable def q3 : ℕ → ℤ → ℝ≥0
  | 0, _ => 1
  | n + 1, k => q3 n (k / 4) * q9 (lastDigit k)

private theorem qr (n : ℕ) (k q : ℤ) :
    q3 n (k + q * 4^n) = q3 n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [q3, Int.add_mul_ediv_right _ _ (by decide : (4 : ℤ) ≠ 0),
      lastDigit, Int.add_mul_emod_self_right, ih]

private theorem qs {n : ℕ} (w : qb n) :
    q3 n ((q2 n w).val : ℤ) = q4 w := by
  induction n with
  | zero => simp [q3, q4]
  | succ n ih =>
    let p : qb n := fun i => w i.castSucc
    let d := w (Fin.last n)
    have hstep : ((q2 (n + 1) w).val : ℤ) =
        4 * ((q2 n p).val : ℤ) + (d.val : ℤ) := by
      exact_mod_cast wordIndex_step n w
    have hd := d.isLt
    have hdiv : (4 * ((q2 n p).val : ℤ) + (d.val : ℤ)) / 4 =
        ((q2 n p).val : ℤ) := by omega
    have hmod : lastDigit (4 * ((q2 n p).val : ℤ) + (d.val : ℤ)) = d := by
      apply Fin.ext
      change ((4 * ((q2 n p).val : ℤ) + (d.val : ℤ)) % 4).toNat = d.val
      omega
    rw [hstep, q3, hdiv, hmod, ih]
    unfold q4
    rw [Fin.prod_univ_castSucc]

private theorem periodicMeasure_cell (n : ℕ) (k : ℤ) :
    q1 (qa n k) = (q3 n k : ℝ≥0∞)^2 := by
  let m : ℤ := 4^n
  let j : ℤ := k % m
  let q : ℤ := k / m
  have hm : 0 < m := by positivity
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hm.ne'
  have hj1 : j < m := Int.emod_lt_of_pos _ hm
  let i : Fin (4^n) := ⟨j.toNat, by
    have hj := Int.toNat_of_nonneg hj0
    have hm' : m = ((4^n : ℕ) : ℤ) := by simp [m]
    have hj' : (j.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by rwa [hj, ← hm']
    exact_mod_cast hj' ⟩
  let w := (q2 n).symm i
  have hval : ((q2 n w).val : ℤ) = j := by
    change ((q2 n ((q2 n).symm i)).val : ℤ) = j
    rw [Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg hj0
  have hk : k = j + q * 4^n := by
    have he := Int.ediv_mul_add_emod k m
    change q * 4^n + j = k at he
    linarith
  calc
    _ = (q4 w : ℝ≥0∞)^2 := by
      simpa only [hval, add_comm (q * 4^n) j, ← hk] using ql n q w
    _ = _ := by
      rw [← qs, hval, hk, qr]

-- Equal endpoint weights cancel through base-four carries.
private theorem qu (n : ℕ) (k : ℤ) :
    q3 n (k + 1) ≤ 7 * q3 n k ∧
      q3 n k ≤ 7 * q3 n (k + 1) := by
  induction n generalizing k with
  | zero => norm_num [q3]
  | succ n ih =>
    have hd (a b : qd) : q9 a ≤ 7 * q9 b := by
      calc
        _ ≤ 7 / 10 := (amplitude_bounds _).2
        _ = 7 * (1 / 10) := by ring
        _ ≤ _ := by gcongr; exact (amplitude_bounds _).1
    by_cases h : k % 4 = 3
    · have hdiv : (k + 1) / 4 = k / 4 + 1 := by omega
      have hmod : (k + 1) % 4 = 0 := by omega
      have heq : q9 (lastDigit (k + 1)) = q9 (lastDigit k) := by
        simp [q9, lastDigit, h, hmod]
      rw [q3, q3, hdiv, heq]
      constructor
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).1 bot_le
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).2 bot_le
    · have hdiv : (k + 1) / 4 = k / 4 := by omega
      rw [q3, q3, hdiv]
      constructor
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le

private theorem qv (n : ℕ) (k : ℤ) :
    q1 (qa n (k + 1)) ≤ 49 * q1 (qa n k) ∧
      q1 (qa n k) ≤ 49 * q1 (qa n (k + 1)) := by
  have conv {x y : ℝ≥0} (h : x ≤ 7 * y) : (x : ℝ≥0∞)^2 ≤ 49 * (y : ℝ≥0∞)^2 := by
    rw [show (49 : ℝ≥0∞) = 7 ^ 2 by norm_num, ← mul_pow]
    gcongr
    exact_mod_cast h
  rw [periodicMeasure_cell, periodicMeasure_cell]
  exact ⟨conv (qu n k).1, conv (qu n k).2⟩

private theorem qw (n : ℕ) {k l : ℤ} (N : ℕ) (h : |l - k| ≤ (N : ℤ)) :
    q1 (qa n l) ≤ 49^N * q1 (qa n k) := by
  induction N generalizing l with
  | zero =>
    have he : l - k = 0 := by simpa using h
    have : l = k := by omega
    simp [this]
  | succ N ih =>
    rcases lt_trichotomy l k with hl | he | hl
    · have hl' : |(l + 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * q1 (qa n (l + 1)) := (qv _ _).2
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'
    · rw [he]
      calc
        _ = 1 * q1 (qa n k) := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          exact one_le_pow₀ (by norm_num)
    · have hl' : |(l - 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * q1 (qa n (l - 1)) := by
          simpa using (qv n (l - 1)).1
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'

private noncomputable def q6 (n : ℕ) (x : ℝ) : ℤ := ⌊(4 : ℝ)^n * x⌋

private theorem qx (n : ℕ) (x : ℝ) : x ∈ qa n (q6 n x) := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply (div_le_iff₀ hp).mpr
    simpa only [q6, mul_comm x] using Int.floor_le ((4 : ℝ)^n * x)
  · apply (le_div_iff₀ hp).mpr
    simpa only [q6, mul_comm x] using (Int.lt_floor_add_one ((4 : ℝ)^n * x)).le

private theorem qy {n : ℕ} {a r : ℝ} (hr : 1 / (4 : ℝ)^n ≤ r) :
    qa n (q6 n a) ⊆ Icc (a - r) (a + r) := by
  intro x hx
  have ha := qx n a
  have hwidth : (((q6 n a : ℤ) : ℝ) + 1) / 4^n -
      ((q6 n a : ℤ) : ℝ) / 4^n = 1 / 4^n := by ring
  exact ⟨by linarith [ha.2, hx.1], by linarith [ha.1, hx.2]⟩

private theorem qz {n : ℕ} {a r x : ℝ} (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N)
    (hx : x ∈ Icc (a - r) (a + r)) :
    |q6 n x - q6 n a| ≤ ((N : ℤ) + 1) := by
  have hp : (0 : ℝ) ≤ 4^n := by positivity
  have ha := Int.floor_le ((4 : ℝ)^n * a)
  have ha' := Int.lt_floor_add_one ((4 : ℝ)^n * a)
  have hx₁ := Int.floor_le ((4 : ℝ)^n * x)
  have hx₂ := Int.lt_floor_add_one ((4 : ℝ)^n * x)
  have hlo := mul_le_mul_of_nonneg_left hx.1 hp
  have hhi := mul_le_mul_of_nonneg_left hx.2 hp
  rw [abs_le]
  constructor
  · have hlow : -((N : ℝ) + 1) ≤ (q6 n x : ℝ) - (q6 n a : ℝ) := by
      unfold q6
      nlinarith
    exact_mod_cast hlow
  · have hhigh : (q6 n x : ℝ) - (q6 n a : ℝ) ≤ (N : ℝ) + 1 := by
      unfold q6
      nlinarith
    exact_mod_cast hhigh

private def coverIndex (a : ℤ) {N : ℕ} (i : Fin (2*N+3)) : ℤ :=
  a - ((N : ℤ) + 1) + (i.val : ℤ)

private theorem coverIndex_dist {a : ℤ} {N : ℕ} (i : Fin (2*N+3)) :
    |coverIndex a i - a| ≤ ((N : ℤ) + 1) := by
  rw [abs_le]
  have hi := i.isLt
  unfold coverIndex
  omega

private theorem grid_cover (n : ℕ) (a r : ℝ) (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N) :
    q1 (Icc (a - r) (a + r)) ≤
      ∑ i : Fin (2*N+3), q1 (qa n (coverIndex (q6 n a) i)) := by
  apply (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro x hx
  have hdist := abs_le.mp (qz N hr hx)
  let j : ℤ := q6 n x - q6 n a + ((N : ℤ) + 1)
  have hj : 0 ≤ j := by dsimp [j]; omega
  let i : Fin (2*N+3) := ⟨j.toNat, by dsimp [j]; omega⟩
  have hi : coverIndex (q6 n a) i = q6 n x := by
    have heq : (i.val : ℤ) = j := Int.toNat_of_nonneg hj
    simp only [coverIndex, heq, j]
    omega
  exact Set.mem_iUnion.mpr ⟨i, hi ▸ qx n x⟩

private theorem periodicMeasure_Icc_lt_top (a r : ℝ) :
    q1 (Icc (a - r) (a + r)) < ⊤ := by
  have hr : r * (4 : ℝ)^0 ≤ (⌈r⌉₊ : ℝ) := by simpa using Nat.le_ceil r
  apply (grid_cover 0 a r ⌈r⌉₊ hr).trans_lt
  simp [periodicMeasure_cell, q3]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_lt_top _)

private instance : IsLocallyFiniteMeasure q1 := by
  constructor
  intro x
  exact ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
    periodicMeasure_Icc_lt_top x 1⟩

private theorem choose_scale (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r ∧ r * (4 : ℝ)^n ≤ 4 := by
  have hs : ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (4 : ℝ)⁻¹ < 1)
    exact ⟨n, by simpa only [one_div, inv_pow] using hn.le⟩
  refine ⟨Nat.find hs, Nat.find_spec hs, ?_⟩
  cases h : Nat.find hs with
  | zero => norm_num; linarith
  | succ n =>
    have hprev : ¬ 1 / (4 : ℝ)^n ≤ r := Nat.find_min hs (by omega)
    have hn : r * (4 : ℝ)^n < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4^n)).mp (lt_of_not_ge hprev)
    rw [pow_succ, ← mul_assoc]
    linarith

private theorem qt (n : ℕ) (k : ℤ) : 0 < q3 n k := by
  induction n generalizing k with
  | zero => simp [q3]
  | succ n ih =>
    rw [q3]
    exact mul_pos (ih _) (lt_of_lt_of_le (by norm_num) (amplitude_bounds _).1)

private theorem periodicMeasure_ball_pos (a r : ℝ) (hr : 0 < r) :
    0 < q1 (Icc (a - r) (a + r)) := by
  obtain ⟨n, hn, _⟩ := choose_scale (min r 1) (lt_min hr zero_lt_one) (min_le_right _ _)
  apply lt_of_lt_of_le ?_ (measure_mono (qy (hn.trans (min_le_left _ _))))
  rw [periodicMeasure_cell]
  exact ENNReal.pow_pos (by exact_mod_cast qt n (q6 n a)) _

private noncomputable def q7 : ℝ≥0∞ := 19 * 49^9

set_option maxHeartbeats 800000 in
private theorem small_ball_bound (n : ℕ) (a r : ℝ) (hr : 2 * r * (4 : ℝ)^n ≤ 8) :
    q1 (Icc (a - 2*r) (a + 2*r)) ≤
      q7 * q1 (qa n (q6 n a)) := by
  calc
    _ ≤ ∑ i : Fin 19, q1 (qa n (coverIndex (q6 n a) (N := 8) i)) :=
      grid_cover n a (2*r) 8 (by exact_mod_cast hr)
    _ ≤ ∑ _ : Fin 19, 49^9 * q1 (qa n (q6 n a)) :=
      Finset.sum_le_sum fun i _ => qw n 9 (coverIndex_dist (N := 8) i)
    _ = _ := by simp [q7, nsmul_eq_mul, mul_assoc]

private theorem unitIntervals_mass (k : ℤ) (n : ℕ) :
    q1 (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) = (n : ℝ≥0∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l : ℝ := (k : ℝ)
    let m : ℝ := l + n
    let r : ℝ := m + 1
    have htarget : (k : ℝ) + ((n+1 : ℕ) : ℝ) = r := by simp [m, r, l, add_assoc]
    have hdisj : Disjoint (Ico l m) (Ico m r) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx.2
    have hcell : Icc m r = qa 0 (k + (n : ℤ)) := by simp [qa, l, m, r]
    have hm : q1 (Ico m r) = 1 := by
      rw [measure_congr (μ := q1) Ico_ae_eq_Icc, hcell,
        periodicMeasure_cell, q3]
      simp
    rw [htarget, ← Set.Ico_union_Ico_eq_Ico (show l ≤ m by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (show m ≤ r by dsimp only [r]; linarith), measure_union hdisj measurableSet_Ico, hm]
    change q1 (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) + 1 = _
    simpa only [Nat.cast_succ] using congrArg (fun x : ℝ≥0∞ => x + 1) ih

private theorem periodicMeasure_doubling (a r : ℝ) (hr : 0 < r) :
    q1 (Icc (a - 2*r) (a + 2*r)) ≤
      q7 * q1 (Icc (a - r) (a + r)) := by
  by_cases hs : r ≤ 1
  · obtain ⟨n, hn, hn'⟩ := choose_scale r hr hs
    exact (small_ball_bound n a r (by linarith)).trans
      (by gcongr; exact qy hn)
  · have hr₁ : 1 ≤ r := (lt_of_not_ge hs).le
    let m := ⌊r⌋₊
    let k := ⌊a⌋
    have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast hr₁)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hbelow : (m : ℝ) ≤ r := Nat.floor_le hr.le
    have habove : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
    have hμlower : (m : ℝ≥0∞) ≤ q1 (Icc (a - r) (a + r)) := by
      rw [← unitIntervals_mass k m]
      apply measure_mono
      intro x hx
      have hk := Int.floor_le a
      have hk' := Int.lt_floor_add_one a
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hrad : 2 * r * (4 : ℝ)^0 ≤ ((4*m : ℕ) : ℝ) := by
      push_cast
      norm_num
      linarith
    have hcount : (2*(4*m)+3 : ℕ) ≤ 11 * m := by omega
    have hD : (11 : ℝ≥0∞) ≤ q7 := by norm_num [q7]
    calc
      _ ≤ ∑ i : Fin (2*(4*m)+3),
            q1 (qa 0 (coverIndex (q6 0 a) i)) :=
        grid_cover 0 a (2*r) (4*m) hrad
      _ = ((2*(4*m)+3 : ℕ) : ℝ≥0∞) := by simp [periodicMeasure_cell, q3]
      _ ≤ 11 * (m : ℝ≥0∞) := by exact_mod_cast hcount
      _ ≤ _ := by gcongr

-- Discard a small open neighborhood of cells of excessive density.
private noncomputable def qi {n : ℕ} (w : qb n) : Set ℝ :=
  if (9 / 20 : ℝ≥0)^n < q4 w then
    Ioo (((q2 n w).val - (1 : ℝ)) / 4^n)
      (((q2 n w).val + (2 : ℝ)) / 4^n)
  else ∅

private noncomputable def qh (n : ℕ) : Set ℝ :=
  ⋃ w : qb n, qi w

private theorem isOpen_badLevel (n : ℕ) : IsOpen (qh n) := by
  apply isOpen_iUnion
  intro w
  unfold qi
  split
  · exact isOpen_Ioo
  · exact isOpen_empty

private theorem badCell_bound {n : ℕ} (w : qb n) :
    volume (qi w) ≤ (((3 * (5 / 9)^n * q4 w : ℝ≥0)) : ℝ≥0∞) := by
  unfold qi
  split
  · rename_i hbad
    rw [Real.volume_Ioo]
    have hlen :
        ((q2 n w).val + (2 : ℝ)) / 4^n -
          ((q2 n w).val - (1 : ℝ)) / 4^n = 3 / 4^n := by ring
    rw [hlen, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have ha : (9 / 20 : ℝ)^n ≤ (q4 w : ℝ) := by exact_mod_cast hbad.le
    push_cast
    calc
      (3 : ℝ) / 4^n = 3 * (5 / 9)^n * (9 / 20)^n := by
        rw [mul_assoc, ← mul_pow, show (5 / 9 : ℝ) * (9 / 20) = 1 / 4 by norm_num,
          div_pow, one_pow, mul_one_div]
      _ ≤ _ := by gcongr
  · simp

private theorem badLevel_bound (n : ℕ) :
    volume (qh n) ≤ (((3 * (8 / 9)^n : ℝ≥0)) : ℝ≥0∞) := by
  calc
    _ ≤ ∑ w : qb n, volume (qi w) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ w : qb n, ((3 * (5 / 9)^n * q4 w : ℝ≥0) : ℝ≥0∞) :=
      Finset.sum_le_sum fun w _ => badCell_bound w
    _ = _ := by
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum, wordAmplitude_sum,
        mul_assoc, ← mul_pow]
      congr 3
      norm_num

private noncomputable def qc (N : ℕ) : Set ℝ :=
  Icc (1 / 4 : ℝ) (3 / 4) \ ⋃ n : ℕ, qh (n + N)

private theorem retained_compact (N : ℕ) : IsCompact (qc N) :=
  isCompact_Icc.diff (isOpen_iUnion fun n => isOpen_badLevel (n + N))

private theorem exists_retained_pos : ∃ N : ℕ, 0 < volume (qc N) := by
  let b : ℝ≥0∞ := ((8 / 9 : ℝ≥0) : ℝ≥0∞)
  have hb : b < 1 := by
    change ((8 / 9 : ℝ≥0) : ℝ≥0∞) < 1
    exact_mod_cast (show (8 / 9 : ℝ≥0) < 1 by norm_num)
  have hl : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb
  have htail : (∑' n : ℕ, b^n) = 9 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 - (8 / 9 : ℝ≥0)) = 1 / 9 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by exact_mod_cast (show (8 / 9 : ℝ) ≤ 1 by norm_num))]
      push_cast
      norm_num
    change (1 - ((8 / 9 : ℝ≥0) : ℝ≥0∞))⁻¹ = 9
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hsub, ENNReal.coe_div] <;> norm_num
  have hlim : Tendsto (fun n : ℕ => 27 * b^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (by norm_num : (0 : ℝ≥0∞) ≠ 0 ∨
      (27 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)).exists
  have hsmall : volume (⋃ n : ℕ, qh (n + N)) < (1 / 2 : ℝ≥0∞) := by
    calc
      _ ≤ ∑' n : ℕ, volume (qh (n + N)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, 3 * b^(n + N) := ENNReal.tsum_le_tsum (fun n => by
        exact_mod_cast badLevel_bound (n + N))
      _ = 27 * b^N := by
        simp_rw [pow_add, ← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htail]
        norm_num
      _ < _ := hN
  refine ⟨N, ?_⟩
  by_contra! hz
  have hcover : Icc (1 / 4 : ℝ) (3 / 4) ⊆ qc N ∪ ⋃ n : ℕ, qh (n + N) := by
    intro x hx
    by_cases h : x ∈ ⋃ n : ℕ, qh (n + N)
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
  have ha : volume (Icc (1 / 4 : ℝ) (3 / 4)) = (1 / 2 : ℝ≥0∞) := by
    rw [Real.volume_Icc, show (3 / 4 : ℝ) - 1 / 4 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [ha, le_antisymm hz bot_le, zero_add] at hvol
  exact (not_lt_of_ge hvol) hsmall

private theorem retained_good {N n : ℕ} (hn : N ≤ n) {x : ℝ} (hx : x ∈ qc N)
    {w : qb n} (hcell : x ∈ qa n ((q2 n w).val : ℤ)) :
    q4 w ≤ (9 / 20 : ℝ≥0)^n := by
  by_contra! hbad
  apply hx.2
  apply Set.mem_iUnion.mpr
  refine ⟨n - N, ?_⟩
  rw [Nat.sub_add_cancel hn]
  apply Set.mem_iUnion.mpr
  refine ⟨w, ?_⟩
  rw [qi, if_pos hbad]
  have hp : (0 : ℝ) < 4^n := by positivity
  have hlo := hcell.1
  have hhi := hcell.2
  simp only [Int.cast_natCast] at hlo hhi
  exact ⟨(div_lt_div_iff_of_pos_right hp).mpr (by linarith) |>.trans_le hlo,
    hhi.trans_lt ((div_lt_div_iff_of_pos_right hp).mpr (by linarith))⟩

private theorem retained_cell {N n : ℕ} {x : ℝ} (hx : x ∈ qc N) :
    ∃ w : qb n, ((q2 n w).val : ℤ) = q6 n x := by
  have hx₀ : 0 ≤ x := by linarith [hx.1.1]
  have hx₁ : x < 1 := by linarith [hx.1.2]
  let k : ℤ := q6 n x
  have hk₀ : 0 ≤ k := Int.le_floor.mpr (by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 4^n) hx₀)
  have hk₁ : k < (4 : ℤ)^n := Int.floor_lt.mpr (by
    have h := mul_lt_mul_of_pos_left hx₁ (by positivity : (0 : ℝ) < 4^n)
    simpa using h)
  let i : Fin (4^n) := ⟨k.toNat, by
    have hk : (k.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hk₀]
      simpa using hk₁
    exact_mod_cast hk⟩
  refine ⟨(q2 n).symm i, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Int.toNat_of_nonneg hk₀

private theorem periodic_word_mass {n : ℕ} (w : qb n) :
    q1 (qa n ((q2 n w).val : ℤ)) =
      (q4 w : ℝ≥0∞)^2 := by
  simpa only [zero_mul, zero_add] using ql n 0 w

private noncomputable def qj {n : ℕ} (w : qb n) : Set ℝ :=
  if q4 w ≤ (9 / 20 : ℝ≥0)^n then qa n ((q2 n w).val : ℤ) else ∅

private theorem retained_mass_le {N n : ℕ} (hn : N ≤ n) :
    q1 (qc N) ≤ (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞) := by
  have hcover : qc N ⊆ ⋃ w : qb n, qj w := by
    intro x hx
    obtain ⟨w, hw⟩ := retained_cell (n := n) hx
    have hcell : x ∈ qa n ((q2 n w).val : ℤ) := hw ▸ qx n x
    exact Set.mem_iUnion.mpr ⟨w, by simpa only [qj, if_pos (retained_good hn hx hcell)] using hcell⟩
  calc
    _ ≤ ∑ w : qb n, q1 (qj w) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : qb n, (((9 / 20 : ℝ≥0)^n) : ℝ≥0∞)^2 := by
      apply Finset.sum_le_sum
      intro w _
      unfold qj
      split
      · rename_i h
        rw [periodic_word_mass]
        gcongr
        exact_mod_cast h
      · simp
    _ = _ := by
      have hcard : Fintype.card (qb n) = 4^n := by
        rw [Fintype.card_congr (q2 n), Fintype.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul]
      rw [Nat.mul_comm n 2, pow_mul, ← mul_pow, ← ENNReal.coe_pow]
      congr 1
      have hnum : (4 : ℝ≥0) * (9 / 20)^2 = 81 / 100 := by
        apply NNReal.coe_injective
        push_cast
        norm_num
      rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul, hnum]

private theorem retained_null (N : ℕ) : q1 (qc N) = 0 := by
  have hlim : Tendsto (fun n : ℕ => (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    exact_mod_cast (show (81 / 100 : ℝ≥0) < 1 by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨N, fun n hn => retained_mass_le hn⟩)) bot_le

private theorem qk : q7 ≠ ⊤ := by
  simp [q7, ENNReal.mul_ne_top]

private theorem retained_uniform_density (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ qc N, ∀ r : ℝ, 0 < r → r < δ →
      (q1 (Icc (x - r) (x + r))).toReal ≤ ε * r := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (show 0 < q7.toReal + 1 by positivity))
    (by norm_num : (81 / 100 : ℝ) < 1)
  let L := max M N
  let δ : ℝ := 1 / (4 : ℝ)^L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro x hx r hr hrδ
  obtain ⟨n, hscale, hscale'⟩ := choose_scale (r / 2) (by linarith) (by linarith)
  have hLn : L ≤ n := by
    by_contra! h
    have hh : (4 : ℝ)^n ≤ 4^L := pow_le_pow_right₀ (by norm_num) h.le
    have hδ' : δ ≤ 1 / (4 : ℝ)^n := by
      dsimp [δ]
      exact one_div_le_one_div_of_le (by positivity) hh
    linarith
  have hnN : N ≤ n := (le_max_right M N).trans hLn
  have hnM : M ≤ n := (le_max_left M N).trans hLn
  obtain ⟨w, hw⟩ := retained_cell (n := n) hx
  have hcell : x ∈ qa n ((q2 n w).val : ℤ) := hw ▸ qx n x
  have ha := retained_good hnN hx hcell
  have hμ : q1 (Icc (x - r) (x + r)) ≤
      q7 * ((q4 w : ℝ≥0∞)^2) := by
    have h := small_ball_bound n x (r / 2) (by nlinarith [hscale'])
    rw [← hw, periodic_word_mass] at h
    simpa only [show (2 * (r / 2) : ℝ) = r by ring] using h
  have hmass := ENNReal.toReal_mono
    (ENNReal.mul_ne_top qk (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hμ
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hmass
  have ha' : (q4 w : ℝ) ≤ (9 / 20 : ℝ)^n := by exact_mod_cast ha
  have hnle : (81 / 100 : ℝ)^n ≤ (81 / 100)^M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
  have hfactor : (((9 / 20 : ℝ)^n)^2) = (81 / 100 : ℝ)^n / 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← div_pow]
    norm_num
  calc
    _ ≤ q7.toReal * (q4 w : ℝ)^2 := hmass
    _ ≤ q7.toReal * ((9 / 20 : ℝ)^n)^2 := by gcongr
    _ = (q7.toReal * (81 / 100 : ℝ)^n) * (1 / (4 : ℝ)^n) := by
      rw [hfactor]
      ring
    _ ≤ ε * r := by
      gcongr
      · calc
          _ ≤ (q7.toReal + 1) * (81 / 100 : ℝ)^n := by gcongr; linarith
          _ ≤ (q7.toReal + 1) * (81 / 100 : ℝ)^M := by gcongr
          _ ≤ _ := by
            have hh := (lt_div_iff₀ (show 0 < q7.toReal + 1 by positivity)).mp hM
            nlinarith
      · linarith

end DoublingDigits

open MeasureTheory in
theorem OMA.solution : OMA.R_mo_252839_R1.H1 := by
  obtain ⟨N, hN⟩ := DoublingDigits.exists_retained_pos
  refine ⟨DoublingDigits.q1, DoublingDigits.qc N,
    DoublingDigits.retained_compact N, hN, DoublingDigits.retained_null N, inferInstance,
    ?_, ?_, ?_⟩
  · intro x r hr
    rw [Real.closedBall_eq_Icc]
    exact DoublingDigits.periodicMeasure_ball_pos x r hr
  · refine ⟨DoublingDigits.q7.toNNReal, fun x r hr => ?_⟩
    rw [ENNReal.coe_toNNReal DoublingDigits.qk, Real.closedBall_eq_Icc,
      Real.closedBall_eq_Icc]
    exact DoublingDigits.periodicMeasure_doubling x r hr
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := DoublingDigits.retained_uniform_density N ε hε
    refine ⟨δ, hδ, fun z hz r hr hrδ => ?_⟩
    rw [Real.closedBall_eq_Icc,
      ENNReal.le_ofReal_iff_toReal_le measure_Icc_lt_top.ne (mul_pos hε hr).le]
    exact h z hz r hr hrδ
