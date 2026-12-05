import OMAStatements.S_mo_253198
import Mathlib

namespace OMA_mo_253198

open scoped BigOperators

private lemma rowSum_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {cA cB : ℝ}
    (hcB : 0 ≤ cB)
    (hA : ∀ i, ∑ k, |A i k| ≤ cA) (hB : ∀ i, ∑ k, |B i k| ≤ cB) :
    ∀ i, ∑ k, |(A * B) i k| ≤ cA * cB := by
  intro i
  calc ∑ k, |(A * B) i k|
      = ∑ k, |∑ j, A i j * B j k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]
    _ ≤ ∑ k, ∑ j, |A i j * B j k| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ k, |A i j| * |B j k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ j, |A i j| * ∑ k, |B j k| := by
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, |A i j| * cB :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * cB := (Finset.sum_mul _ _ _).symm
    _ ≤ cA * cB := mul_le_mul_of_nonneg_right (hA i) hcB

private lemma rowSum_one {n : ℕ} (i : Fin n) :
    ∑ k : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i k| = 1 := by
  simp [Matrix.one_apply, apply_ite]

private lemma rowSum_pow {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) :
    ∀ m i, ∑ k, |(E ^ m) i k| ≤ ρ ^ m := by
  intro m
  induction m with
  | zero =>
    intro i
    simp [rowSum_one]
  | succ m ih =>
    intro i
    rw [pow_succ, pow_succ]
    exact rowSum_mul hρ ih hE i

private lemma entry_abs_le_pow {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (m : ℕ) (i j : Fin n) :
    |(E ^ m) i j| ≤ ρ ^ m :=
  (Finset.single_le_sum (fun k _ => abs_nonneg ((E ^ m) i k)) (Finset.mem_univ j)).trans
    (rowSum_pow hρ hE m i)

private noncomputable def resolvent {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑' m : ℕ, t⁻¹ ^ (m + 1) * (E ^ m) i j

private lemma summable_geom_ratio {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ < t) :
    Summable (fun m : ℕ => (ρ / t) ^ m) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  exact summable_geometric_of_lt_one (div_nonneg hρ ht.le) ((div_lt_one ht).mpr hρt)

private lemma resolvent_summable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    Summable (fun m : ℕ => t⁻¹ ^ (m + 1) * (E ^ m) i j) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have hdom : Summable (fun m : ℕ => t⁻¹ * (ρ / t) ^ m) :=
    (summable_geom_ratio hρ hρt).mul_left t⁻¹
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr ht)]
  calc t⁻¹ ^ (m + 1) * |(E ^ m) i j|
      ≤ t⁻¹ ^ (m + 1) * ρ ^ m :=
        mul_le_mul_of_nonneg_left (entry_abs_le_pow hρ hE m i j) (pow_nonneg (inv_nonneg.mpr ht.le) _)
    _ = t⁻¹ * (ρ / t) ^ m := by
        rw [pow_succ', mul_assoc, div_eq_mul_inv, mul_pow, mul_comm (ρ ^ m)]

private lemma resolvent_shifted_summable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    Summable (fun m : ℕ => t⁻¹ ^ m * (E ^ m) i j) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have h1 := (resolvent_summable hρ hE hρt i j).mul_left t
  refine h1.congr fun m => ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private lemma resolvent_tail_summable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    Summable (fun m : ℕ => t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j) :=
  (summable_nat_add_iff 1).mpr (resolvent_shifted_summable hρ hE hρt i j)

private lemma resolvent_tail_abs_summable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    Summable (fun m : ℕ => |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j|) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have hdom : Summable (fun m : ℕ => (ρ / t) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geom_ratio hρ hρt)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hdom
  rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr ht)]
  calc t⁻¹ ^ (m + 1) * |(E ^ (m + 1)) i j|
      ≤ t⁻¹ ^ (m + 1) * ρ ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (entry_abs_le_pow hρ hE (m + 1) i j)
          (pow_nonneg (inv_nonneg.mpr ht.le) _)
    _ = (ρ / t) ^ (m + 1) := by rw [div_eq_mul_inv, mul_pow, mul_comm]

private lemma t_mul_resolvent_eq {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    t * resolvent E t i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j + ∑' m : ℕ, t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have hmul : t * resolvent E t i j = ∑' m : ℕ, t⁻¹ ^ m * (E ^ m) i j := by
    rw [resolvent, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hmul, (resolvent_shifted_summable hρ hE hρt i j).tsum_eq_zero_add]
  simp

private lemma sub_mul_resolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) - E) * resolvent E t = 1 := by
  ext i j
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, t_mul_resolvent_eq hρ hE hρt i j]
  have hEm : (E * resolvent E t) i j = ∑' m : ℕ, t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j := by
    rw [Matrix.mul_apply]
    have h1 : ∀ k : Fin n, E i k * resolvent E t k j =
        ∑' m : ℕ, E i k * (t⁻¹ ^ (m + 1) * (E ^ m) k j) :=
      fun k => (tsum_mul_left).symm
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun k _ => (resolvent_summable hρ hE hρt k j).mul_left (E i k)]
    refine tsum_congr fun m => ?_
    calc ∑ k : Fin n, E i k * (t⁻¹ ^ (m + 1) * (E ^ m) k j)
        = ∑ k : Fin n, t⁻¹ ^ (m + 1) * (E i k * (E ^ m) k j) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = t⁻¹ ^ (m + 1) * ∑ k : Fin n, E i k * (E ^ m) k j := (Finset.mul_sum _ _ _).symm
      _ = t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j := by
          congr 1
          rw [pow_succ', Matrix.mul_apply]
  rw [hEm, add_sub_cancel_right]

private lemma resolvent_mul_sub {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) :
    resolvent E t * (t • (1 : Matrix (Fin n) (Fin n) ℝ) - E) = 1 :=
  mul_eq_one_comm.mp (sub_mul_resolvent hρ hE hρt)

private lemma det_sub_ne_zero {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) - E).det ≠ 0 := by
  have h := congrArg Matrix.det (sub_mul_resolvent hρ hE hρt)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private lemma resolvent_sub_resolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t t₀ : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (hρt₀ : ρ < t₀) :
    resolvent E t - resolvent E t₀ = -(t - t₀) • (resolvent E t * resolvent E t₀) := by
  calc resolvent E t - resolvent E t₀
      = resolvent E t * 1 - 1 * resolvent E t₀ := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = resolvent E t * ((t₀ • 1 - E) * resolvent E t₀) -
          (resolvent E t * (t • 1 - E)) * resolvent E t₀ := by
            rw [sub_mul_resolvent hρ hE hρt₀, resolvent_mul_sub hρ hE hρt]
    _ = resolvent E t * ((t₀ • 1 - E) - (t • 1 - E)) * resolvent E t₀ := by
            simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    _ = -(t - t₀) • (resolvent E t * resolvent E t₀) := by
            have hsub : (t₀ • (1 : Matrix (Fin n) (Fin n) ℝ) - E) - (t • 1 - E) =
                -(t - t₀) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
              ext i j
              simp
              ring
            rw [hsub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

private noncomputable def remMat {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  t • resolvent E t - 1

private lemma remMat_apply {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) (i j : Fin n) :
    remMat E t i j = ∑' m : ℕ, t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j := by
  simp only [remMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [t_mul_resolvent_eq hρ hE hρt i j, add_sub_cancel_left]

private lemma rowSum_remMat {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) :
    ∀ i, ∑ j, |remMat E t i j| ≤ ρ / (t - ρ) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have htsub : 0 < t - ρ := sub_pos.mpr hρt
  intro i
  have habs_le : ∀ j, |remMat E t i j| ≤ ∑' m : ℕ, |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j| := by
    intro j
    rw [remMat_apply hρ hE hρt i j]
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun m : ℕ => t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j)
        (by simpa [Real.norm_eq_abs] using resolvent_tail_abs_summable hρ hE hρt i j)
  have hsum_abs : Summable (fun m : ℕ => ∑ j : Fin n, |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j|) :=
    summable_sum fun j _ => resolvent_tail_abs_summable hρ hE hρt i j
  have hgeom : Summable (fun m : ℕ => (ρ / t) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geom_ratio hρ hρt)
  calc ∑ j, |remMat E t i j|
      ≤ ∑ j, ∑' m : ℕ, |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j| :=
        Finset.sum_le_sum fun j _ => habs_le j
    _ = ∑' m : ℕ, ∑ j, |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j| :=
        (Summable.tsum_finsetSum fun j _ => resolvent_tail_abs_summable hρ hE hρt i j).symm
    _ ≤ ∑' m : ℕ, (ρ / t) ^ (m + 1) := by
        refine hsum_abs.tsum_le_tsum (fun m => ?_) hgeom
        calc ∑ j, |t⁻¹ ^ (m + 1) * (E ^ (m + 1)) i j|
            = ∑ j, t⁻¹ ^ (m + 1) * |(E ^ (m + 1)) i j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr ht)]
          _ = t⁻¹ ^ (m + 1) * ∑ j, |(E ^ (m + 1)) i j| := (Finset.mul_sum _ _ _).symm
          _ ≤ t⁻¹ ^ (m + 1) * ρ ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (rowSum_pow hρ hE (m + 1) i)
                (pow_nonneg (inv_nonneg.mpr ht.le) _)
          _ = (ρ / t) ^ (m + 1) := by rw [div_eq_mul_inv, mul_pow, mul_comm]
    _ = (ρ / t) * ∑' m : ℕ, (ρ / t) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => by rw [pow_succ']
    _ = (ρ / t) * (1 - ρ / t)⁻¹ := by
        rw [tsum_geometric_of_lt_one (div_nonneg hρ ht.le) ((div_lt_one ht).mpr hρt)]
    _ = ρ / (t - ρ) := by
        field_simp [ht.ne', htsub.ne']

private lemma rowSum_resolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt : ρ < t) :
    ∀ i, ∑ j, |resolvent E t i j| ≤ 1 / (t - ρ) := by
  have ht : 0 < t := lt_of_le_of_lt hρ hρt
  have htsub : 0 < t - ρ := sub_pos.mpr hρt
  intro i
  have hmul : t * ∑ j, |resolvent E t i j| ≤ t / (t - ρ) := by
    calc t * ∑ j, |resolvent E t i j|
        = ∑ j, |t * resolvent E t i j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_pos ht]
      _ = ∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j + remMat E t i j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [remMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel]
      _ ≤ ∑ j, (|(1 : Matrix (Fin n) (Fin n) ℝ) i j| + |remMat E t i j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = (∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j|) + ∑ j, |remMat E t i j| :=
          Finset.sum_add_distrib
      _ ≤ 1 + ρ / (t - ρ) := by
          rw [rowSum_one]
          linarith [rowSum_remMat hρ hE hρt i]
      _ = t / (t - ρ) := by field_simp [htsub.ne']; ring
  have hdiv := div_le_div_of_nonneg_right hmul ht.le
  rw [mul_div_cancel_left₀ _ ht.ne', div_div, mul_comm (t - ρ) t, ← div_div, div_self ht.ne'] at hdiv
  exact hdiv

private lemma continuousAt_sum_fin {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {t₀ : ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) t₀ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousAt_const
  | @insert a s ha ih =>
    have hfa : ContinuousAt (f a) t₀ := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousAt (fun t => ∑ i ∈ s, f i t) t₀ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr (Filter.Eventually.of_forall fun t =>
      (Finset.sum_insert (f := fun i => f i t) ha).symm)

private lemma continuousAt_resolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t₀ : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt₀ : ρ < t₀) (i j : Fin n) :
    ContinuousAt (fun t => resolvent E t i j) t₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := (ρ + t₀) / 2
  have hρa : ρ < a := by dsimp [a]; linarith
  have hat₀ : a < t₀ := by dsimp [a]; linarith
  have ha_sub : 0 < a - ρ := sub_pos.mpr hρa
  let C := (1 / (a - ρ)) ^ 2
  have hC : 0 < C := sq_pos_of_pos (div_pos one_pos ha_sub)
  refine ⟨min (t₀ - a) (ε / C), lt_min (sub_pos.mpr hat₀) (div_pos hε hC), ?_⟩
  intro t ht
  rw [Real.dist_eq] at ht ⊢
  have ht_min1 : |t - t₀| < t₀ - a := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_min2 : |t - t₀| < ε / C := lt_of_lt_of_le ht (min_le_right _ _)
  have hat : a < t := by linarith [(abs_lt.mp ht_min1).1]
  have hρt : ρ < t := lt_trans hρa hat
  have hdiff := congrFun (congrFun (resolvent_sub_resolvent hρ hE hρt hρt₀) i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hdiff
  rw [hdiff, abs_mul, abs_neg]
  have hprod : |(resolvent E t * resolvent E t₀) i j| ≤ C := by
    have h1 : ∀ r, ∑ k, |resolvent E t r k| ≤ 1 / (a - ρ) := fun r =>
      (rowSum_resolvent hρ hE hρt r).trans
        (one_div_le_one_div_of_le ha_sub (by linarith))
    have h2 : ∀ r, ∑ k, |resolvent E t₀ r k| ≤ 1 / (a - ρ) := fun r =>
      (rowSum_resolvent hρ hE hρt₀ r).trans
        (one_div_le_one_div_of_le ha_sub (by linarith))
    have hmul := rowSum_mul (div_nonneg zero_le_one ha_sub.le) h1 h2 i
    have hentry := Finset.single_le_sum (fun k _ => abs_nonneg ((resolvent E t * resolvent E t₀) i k))
      (Finset.mem_univ j)
    calc |(resolvent E t * resolvent E t₀) i j|
        ≤ (1 / (a - ρ)) * (1 / (a - ρ)) := hentry.trans hmul
      _ = C := by dsimp [C]; ring
  calc |t - t₀| * |(resolvent E t * resolvent E t₀) i j|
      ≤ |t - t₀| * C := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right ht_min2 hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

private lemma hasDerivAt_resolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ t₀ : ℝ}
    (hρ : 0 ≤ ρ) (hE : ∀ i, ∑ k, |E i k| ≤ ρ) (hρt₀ : ρ < t₀) (i j : Fin n) :
    HasDerivAt (fun t => resolvent E t i j) (-(resolvent E t₀ * resolvent E t₀) i j) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : (fun t => slope (fun s => resolvent E s i j) t₀ t) =ᶠ[nhdsWithin t₀ {t₀}ᶜ]
      (fun t => -(resolvent E t * resolvent E t₀) i j) := by
    have hmem : Set.Ioi ρ ∈ nhds t₀ := isOpen_Ioi.mem_nhds hρt₀
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
    have hne' : t - t₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne)
    rw [slope_def_field]
    have hdiff := congrFun (congrFun (resolvent_sub_resolvent hρ hE ht hρt₀) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hdiff
    rw [hdiff]
    field_simp [hne']
  refine Filter.Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun t => -(resolvent E t * resolvent E t₀) i j) t₀ := by
    simp only [Matrix.mul_apply]
    refine ContinuousAt.neg ?_
    refine continuousAt_sum_fin Finset.univ (fun k t => resolvent E t i k * resolvent E t₀ k j) ?_
    intro k _
    exact (continuousAt_resolvent hρ hE hρt₀ i k).mul continuousAt_const
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma det_one_sub_rankOne {n : ℕ} (w : Fin n → ℝ) :
    (1 - Matrix.of (fun i (_ : Fin n) => w i)).det = 1 - ∑ i : Fin n, w i := by
  let U : Matrix (Fin n) Unit ℝ := Matrix.of (fun i _ => w i)
  let V : Matrix Unit (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  let B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.fromBlocks 1 U V 1
  have : Invertible (1 : Matrix (Fin n) (Fin n) ℝ) := invertibleOne
  have : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have h1 : B.det = (1 - V * U).det := by
    have := Matrix.det_fromBlocks₁₁ (1 : Matrix (Fin n) (Fin n) ℝ) U V (1 : Matrix Unit Unit ℝ)
    simpa [B] using this
  have h2 : B.det = (1 - U * V).det := by
    have := Matrix.det_fromBlocks₂₂ (1 : Matrix (Fin n) (Fin n) ℝ) U V (1 : Matrix Unit Unit ℝ)
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul] at this
    exact this
  have hUV : U * V = Matrix.of (fun i (_ : Fin n) => w i) := by
    ext i j
    simp [U, V, Matrix.mul_apply]
  have hVU : (1 - V * U).det = 1 - ∑ i : Fin n, w i := by
    rw [Matrix.det_unique]
    simp [U, V, Matrix.mul_apply]
  rw [← hUV, ← h2, h1, hVU]

private lemma charpoly_eval_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det := by
  rw [Matrix.charpoly]
  change (Polynomial.evalRingHom t) (Matrix.charmatrix A).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, apply_ite]

private lemma rootMultiplicity_eq_one_of_deriv_ne_zero {p : Polynomial ℝ} {r : ℝ}
    (hroot : p.IsRoot r) (hderiv : p.derivative.eval r ≠ 0) :
    p.rootMultiplicity r = 1 := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.derivative_zero, Polynomial.eval_zero] at hderiv
    exact hderiv rfl
  have hpos : 0 < p.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hp0).mpr hroot
  by_contra hne
  have hge2 : 2 ≤ p.rootMultiplicity r := by omega
  have hdvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣ p :=
    (pow_dvd_pow _ hge2).trans (Polynomial.pow_rootMultiplicity_dvd p r)
  rcases hdvd with ⟨q, rfl⟩
  have h0 : (Polynomial.derivative ((Polynomial.X - Polynomial.C r) ^ 2 * q)).eval r = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  exact hderiv h0

private lemma normalized_case {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i : Fin n, ∑ k : Fin n, |A i k - 1| ≤ (n : ℝ) / 6) :
    ∃ μ₀ : ℝ,
      0 < μ₀ ∧
      A.charpoly.IsRoot μ₀ ∧
      A.charpoly.derivative.eval μ₀ ≠ 0 ∧
      ∃ v : Fin n → ℝ, (∀ i : Fin n, 0 < v i) ∧ A.mulVec v = μ₀ • v := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  let E : Matrix (Fin n) (Fin n) ℝ := A - J
  have hAE : A = J + E := by simp [E]
  let ρ : ℝ := (n : ℝ) / 6
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hρ_pos : 0 < ρ := by positivity
  have hρ_nonneg : 0 ≤ ρ := hρ_pos.le
  have hE : ∀ i : Fin n, ∑ k : Fin n, |E i k| ≤ ρ := by
    intro i
    simpa [E, J] using hA i
  let g : ℝ → ℝ := fun t => 1 - ∑ i : Fin n, ∑ j : Fin n, resolvent E t i j
  let a : ℝ := 3 * (n : ℝ) / 5
  let b : ℝ := 7 * (n : ℝ) / 5
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hρa : ρ < a := by dsimp [ρ, a]; linarith
  have hρb : ρ < b := by dsimp [ρ, b]; linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro t ht
    have hρt : ρ < t := lt_of_lt_of_le hρa ht.1
    have hca : ContinuousAt g t := by
      refine continuousAt_const.sub ?_
      refine continuousAt_sum_fin Finset.univ (fun i s => ∑ j : Fin n, resolvent E s i j) ?_
      intro i _
      refine continuousAt_sum_fin Finset.univ (fun j s => resolvent E s i j) ?_
      intro j _
      exact continuousAt_resolvent hρ_nonneg hE hρt i j
    exact hca.continuousWithinAt
  have hsum_rem_bound : ∀ t : ℝ, ρ < t →
      |∑ i : Fin n, ∑ j : Fin n, remMat E t i j| ≤ (n : ℝ) * (ρ / (t - ρ)) := by
    intro t hρt
    calc |∑ i : Fin n, ∑ j : Fin n, remMat E t i j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, remMat E t i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |remMat E t i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (ρ / (t - ρ)) := Finset.sum_le_sum fun i _ => rowSum_remMat hρ_nonneg hE hρt i
      _ = (n : ℝ) * (ρ / (t - ρ)) := by simp
  have ht_mul_sum : ∀ t : ℝ,
      t * (∑ i : Fin n, ∑ j : Fin n, resolvent E t i j) =
        (n : ℝ) + ∑ i : Fin n, ∑ j : Fin n, remMat E t i j := by
    intro t
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      intro i
      simp [Matrix.one_apply]
    calc t * (∑ i : Fin n, ∑ j : Fin n, resolvent E t i j)
        = ∑ i : Fin n, ∑ j : Fin n, (t * resolvent E t i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j + remMat E t i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [remMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel]
      _ = (∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
            ∑ i : Fin n, ∑ j : Fin n, remMat E t i j := by
          simp_rw [Finset.sum_add_distrib]
      _ = (n : ℝ) + ∑ i : Fin n, ∑ j : Fin n, remMat E t i j := by
          simp [h1]
  have hga : g a < 0 := by
    have hrem : |∑ i : Fin n, ∑ j : Fin n, remMat E a i j| ≤ (n : ℝ) * (5 / 13) := by
      have hratio : ρ / (a - ρ) = 5 / 13 := by
        dsimp only [ρ, a]
        field_simp [hn_pos.ne']
        ring
      rw [← hratio]
      exact hsum_rem_bound a hρa
    have hlb : -(n : ℝ) * (5 / 13) ≤ ∑ i : Fin n, ∑ j : Fin n, remMat E a i j := by
      linarith [(abs_le.mp hrem).1]
    have hts := ht_mul_sum a
    have hsum_ge : 8 / 13 * (n : ℝ) ≤ a * (∑ i : Fin n, ∑ j : Fin n, resolvent E a i j) := by
      linarith
    have hgt1 : 1 < ∑ i : Fin n, ∑ j : Fin n, resolvent E a i j := by
      nlinarith [show a = 3 * (n : ℝ) / 5 from rfl]
    change 1 - ∑ i : Fin n, ∑ j : Fin n, resolvent E a i j < 0
    linarith
  have hgb : 0 < g b := by
    have hrem : |∑ i : Fin n, ∑ j : Fin n, remMat E b i j| ≤ (n : ℝ) * (5 / 37) := by
      have hratio : ρ / (b - ρ) = 5 / 37 := by
        dsimp only [ρ, b]
        field_simp [hn_pos.ne']
        ring
      rw [← hratio]
      exact hsum_rem_bound b hρb
    have hub : ∑ i : Fin n, ∑ j : Fin n, remMat E b i j ≤ (n : ℝ) * (5 / 37) :=
      (abs_le.mp hrem).2
    have hts := ht_mul_sum b
    have hsum_le : b * (∑ i : Fin n, ∑ j : Fin n, resolvent E b i j) ≤ 42 / 37 * (n : ℝ) := by
      linarith
    have hlt1 : ∑ i : Fin n, ∑ j : Fin n, resolvent E b i j < 1 := by
      nlinarith [show b = 7 * (n : ℝ) / 5 from rfl]
    change 0 < 1 - ∑ i : Fin n, ∑ j : Fin n, resolvent E b i j
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨hga.le, hgb.le⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_zero⟩ := intermediate_value_Icc hab hg_cont h0_mem
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le (by positivity : 0 < a) hμ₀_mem.1
  have hρμ₀ : ρ < μ₀ := lt_of_lt_of_le hρa hμ₀_mem.1
  have hchar_eq : ∀ t : ℝ, ρ < t → A.charpoly.eval t = E.charpoly.eval t * g t := by
    intro t hρt
    rw [charpoly_eval_eq_det A t, charpoly_eval_eq_det E t]
    let w : Fin n → ℝ := fun i => ∑ j : Fin n, resolvent E t i j
    have hMJ : resolvent E t * J = Matrix.of (fun i (_ : Fin n) => w i) := by
      ext i k
      simp [J, w, Matrix.mul_apply]
    have hfac : t • (1 : Matrix (Fin n) (Fin n) ℝ) - A =
        (t • 1 - E) * (1 - resolvent E t * J) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_mul_resolvent hρ_nonneg hE hρt,
        Matrix.one_mul, hAE]
      abel
    rw [hfac, Matrix.det_mul, hMJ, det_one_sub_rankOne w]
  have hroot : A.charpoly.IsRoot μ₀ := by
    rw [Polynomial.IsRoot, hchar_eq μ₀ hρμ₀, hμ₀_zero, mul_zero]
  have hg_deriv : HasDerivAt g (∑ i : Fin n, ∑ j : Fin n, (resolvent E μ₀ * resolvent E μ₀) i j) μ₀ := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin n, ∑ j : Fin n, resolvent E t i j)
        (∑ i : Fin n, ∑ j : Fin n, -(resolvent E μ₀ * resolvent E μ₀) i j) μ₀ := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact hasDerivAt_resolvent hρ_nonneg hE hρμ₀ i j
    have hsub := (hasDerivAt_const μ₀ (1 : ℝ)).sub hsum
    simp only [zero_sub, Finset.sum_neg_distrib, neg_neg] at hsub
    exact hsub
  have hS_bound : ∀ i : Fin n, ∑ j : Fin n, |remMat E μ₀ i j| ≤ 5 / 13 := by
    intro i
    have h1 := rowSum_remMat hρ_nonneg hE hρμ₀ i
    have hle : ρ / (μ₀ - ρ) ≤ ρ / (a - ρ) :=
      div_le_div_of_nonneg_left hρ_nonneg (sub_pos.mpr hρa) (by linarith [hμ₀_mem.1])
    have hratio : ρ / (a - ρ) = 5 / 13 := by
      dsimp only [ρ, a]
      field_simp [hn_pos.ne']
      ring
    linarith
  have hg'_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (resolvent E μ₀ * resolvent E μ₀) i j := by
    let S := remMat E μ₀
    have hS2_bound : ∀ i : Fin n, ∑ j : Fin n, |(S * S) i j| ≤ 25 / 169 := by
      intro i
      have h := rowSum_mul (by norm_num : (0 : ℝ) ≤ 5 / 13) hS_bound hS_bound i
      linarith
    have hmat_sq : (μ₀ ^ 2) • (resolvent E μ₀ * resolvent E μ₀) =
        (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • S + S * S := by
      have h1 : μ₀ • resolvent E μ₀ = (1 : Matrix (Fin n) (Fin n) ℝ) + S := by
        simp [S, remMat]
      calc (μ₀ ^ 2) • (resolvent E μ₀ * resolvent E μ₀)
          = (μ₀ • resolvent E μ₀) * (μ₀ • resolvent E μ₀) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        _ = (1 + S) * (1 + S) := by rw [h1]
        _ = 1 + (2 : ℝ) • S + S * S := by
            ext i j
            simp [Matrix.mul_add, Matrix.add_mul]
            ring
    have hsum_sq : μ₀ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (resolvent E μ₀ * resolvent E μ₀) i j =
        (n : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin n, S i j) +
          ∑ i : Fin n, ∑ j : Fin n, (S * S) i j := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
        intro i; simp [Matrix.one_apply]
      calc μ₀ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (resolvent E μ₀ * resolvent E μ₀) i j
          = ∑ i : Fin n, ∑ j : Fin n, ((μ₀ ^ 2) • (resolvent E μ₀ * resolvent E μ₀)) i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ = ∑ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • S + S * S) i j := by
            rw [hmat_sq]
        _ = (∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
              (∑ i : Fin n, ∑ j : Fin n, (2 : ℝ) * S i j) +
              (∑ i : Fin n, ∑ j : Fin n, (S * S) i j) := by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
        _ = (n : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin n, S i j) +
              ∑ i : Fin n, ∑ j : Fin n, (S * S) i j := by
            simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, ← Finset.mul_sum]
    have hS_tot : |∑ i : Fin n, ∑ j : Fin n, S i j| ≤ (n : ℝ) * (5 / 13) := by
      calc |∑ i : Fin n, ∑ j : Fin n, S i j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, S i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |S i j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (5 / 13 : ℝ) := Finset.sum_le_sum fun i _ => hS_bound i
        _ = (n : ℝ) * (5 / 13) := by simp
    have hS2_tot : |∑ i : Fin n, ∑ j : Fin n, (S * S) i j| ≤ (n : ℝ) * (25 / 169) := by
      calc |∑ i : Fin n, ∑ j : Fin n, (S * S) i j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, (S * S) i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(S * S) i j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (25 / 169 : ℝ) := Finset.sum_le_sum fun i _ => hS2_bound i
        _ = (n : ℝ) * (25 / 169) := by simp
    have hpos_prod : 0 < μ₀ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (resolvent E μ₀ * resolvent E μ₀) i j := by
      linarith [(abs_le.mp hS_tot).1, (abs_le.mp hS2_tot).1]
    exact pos_of_mul_pos_right hpos_prod (sq_nonneg μ₀)
  have hderiv_ne : A.charpoly.derivative.eval μ₀ ≠ 0 := by
    have hAd : HasDerivAt (fun t => A.charpoly.eval t) (A.charpoly.derivative.eval μ₀) μ₀ :=
      A.charpoly.hasDerivAt μ₀
    have hEd : HasDerivAt (fun t => E.charpoly.eval t) (E.charpoly.derivative.eval μ₀) μ₀ :=
      E.charpoly.hasDerivAt μ₀
    have hprod := hEd.mul hg_deriv
    have hev : (fun t => A.charpoly.eval t) =ᶠ[nhds μ₀] (fun t => E.charpoly.eval t * g t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hρμ₀] with t ht
      exact hchar_eq t ht
    have hAd' := hprod.congr_of_eventuallyEq hev
    have heq := hAd.unique hAd'
    rw [hμ₀_zero, mul_zero, zero_add] at heq
    rw [heq]
    have hEdet : E.charpoly.eval μ₀ ≠ 0 := by
      rw [charpoly_eval_eq_det]
      exact det_sub_ne_zero hρ_nonneg hE hρμ₀
    exact mul_ne_zero hEdet hg'_pos.ne'
  let v : Fin n → ℝ := (resolvent E μ₀).mulVec (fun _ => 1)
  have hv_pos : ∀ i : Fin n, 0 < v i := by
    intro i
    have hmul : μ₀ * v i = 1 + ∑ j : Fin n, remMat E μ₀ i j := by
      calc μ₀ * v i
          = ∑ j : Fin n, (μ₀ * resolvent E μ₀ i j) := by
            simp only [v, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
        _ = ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j + remMat E μ₀ i j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [remMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel]
        _ = (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j) + ∑ j : Fin n, remMat E μ₀ i j :=
            Finset.sum_add_distrib
        _ = 1 + ∑ j : Fin n, remMat E μ₀ i j := by simp [Matrix.one_apply]
    have hrem_i : |∑ j : Fin n, remMat E μ₀ i j| ≤ 5 / 13 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hS_bound i)
    have hpos : 0 < μ₀ * v i := by linarith [(abs_le.mp hrem_i).1]
    exact pos_of_mul_pos_right hpos hμ₀_pos.le
  have hv_eig : A.mulVec v = μ₀ • v := by
    have hv_sum : ∑ j : Fin n, v j = 1 := by
      have hg0 : 1 - ∑ i : Fin n, ∑ j : Fin n, resolvent E μ₀ i j = 0 := hμ₀_zero
      have hsum : ∑ i : Fin n, ∑ j : Fin n, resolvent E μ₀ i j = 1 := by linarith
      simpa [v, Matrix.mulVec, dotProduct] using hsum
    have hJv : J.mulVec v = fun _ => 1 := by
      ext i
      simp [J, Matrix.mulVec, dotProduct, hv_sum]
    have hsubv : (μ₀ • (1 : Matrix (Fin n) (Fin n) ℝ) - E).mulVec v = fun _ => 1 := by
      rw [show v = (resolvent E μ₀).mulVec (fun _ => 1) from rfl, Matrix.mulVec_mulVec,
        sub_mul_resolvent hρ_nonneg hE hρμ₀, Matrix.one_mulVec]
    ext i
    have h1 := congrFun hsubv i
    have h2 := congrFun hJv i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [hAE, Matrix.add_mulVec, Pi.add_apply, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨μ₀, hμ₀_pos, hroot, hderiv_ne, v, hv_pos, hv_eig⟩

end OMA_mo_253198

theorem OMA.solution : type_of% @OMA.S_mo_253198.main := by
  intro n hn L c hc hL
  let A : Matrix (Fin n) (Fin n) ℝ := c⁻¹ • L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : ∀ i : Fin n, ∑ k : Fin n, |A i k - 1| ≤ (n : ℝ) / 6 := by
    intro i
    have hi := hL i
    have hsum : ∑ k : Fin n, |L i k - c| ≤ (n : ℝ) * (|c| / 6) := by
      have hmul := mul_le_mul_of_nonneg_left hi hn_pos.le
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
      exact hmul
    have hscale : ∑ k : Fin n, |A i k - 1| = |c|⁻¹ * ∑ k : Fin n, |L i k - c| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hEq : A i k - 1 = c⁻¹ * (L i k - c) := by
        simp only [A, Matrix.smul_apply, smul_eq_mul]
        field_simp [hc]
      rw [hEq, abs_mul, abs_inv]
    rw [hscale]
    have hc_abs_pos : 0 < |c| := abs_pos.mpr hc
    calc |c|⁻¹ * ∑ k : Fin n, |L i k - c|
        ≤ |c|⁻¹ * ((n : ℝ) * (|c| / 6)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc_abs_pos.le)
      _ = (n : ℝ) / 6 := by field_simp [hc_abs_pos.ne']
  obtain ⟨μ₀, hμ₀_pos, hrootA, hderivA, v, hv_pos, hv_eigA⟩ :=
    OMA_mo_253198.normalized_case hn A hA
  have hL_eq : L = c • A := by
    simp [A, smul_smul, mul_inv_cancel₀ hc]
  have hchar_scale : ∀ t : ℝ, L.charpoly.eval (c * t) = c ^ n * A.charpoly.eval t := by
    intro t
    rw [OMA_mo_253198.charpoly_eval_eq_det L (c * t), OMA_mo_253198.charpoly_eval_eq_det A t]
    have hmat : (c * t) • (1 : Matrix (Fin n) (Fin n) ℝ) - L =
        c • (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
      rw [hL_eq, smul_sub, ← smul_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  refine ⟨c * μ₀, ?_, ?_, ?_, v, hv_pos, ?_⟩
  · rw [Polynomial.IsRoot, hchar_scale μ₀, hrootA.eq_zero, mul_zero]
  · refine OMA_mo_253198.rootMultiplicity_eq_one_of_deriv_ne_zero ?_ ?_
    · rw [Polynomial.IsRoot, hchar_scale μ₀, hrootA.eq_zero, mul_zero]
    · have h1 : HasDerivAt (fun t => L.charpoly.eval (c * t))
          (L.charpoly.derivative.eval (c * μ₀) * c) μ₀ := by
        have hcomp := (L.charpoly.hasDerivAt (c * μ₀)).comp μ₀
          ((hasDerivAt_id μ₀).const_mul c)
        simpa [Function.comp_def, mul_one] using hcomp
      have h2 : HasDerivAt (fun t => c ^ n * A.charpoly.eval t)
          (c ^ n * A.charpoly.derivative.eval μ₀) μ₀ :=
        (A.charpoly.hasDerivAt μ₀).const_mul (c ^ n)
      have heq := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hchar_scale))
      intro hzero
      rw [hzero, zero_mul] at heq
      exact mul_ne_zero (pow_ne_zero n hc) hderivA heq.symm
  · intro hc_pos
    exact mul_pos hc_pos hμ₀_pos
  · rw [hL_eq, Matrix.smul_mulVec, hv_eigA, smul_smul]
