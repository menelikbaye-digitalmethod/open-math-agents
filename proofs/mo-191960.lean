import OMAStatements.S_mo_191960
import Mathlib.Analysis.Complex.AbelLimit

open Filter Finset
open scoped Topology

namespace OMA.S_mo_191960

variable {S : Type} [Fintype S]

private theorem step_mono {P : S → S → ℝ} (hP : IsStochastic P)
    {v u : S → ℝ} (h : ∀ i, v i ≤ u i) (i : S) :
    step P v i ≤ step P u i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP.1 i j)

private theorem step_const {P : S → S → ℝ} (hP : IsStochastic P) (a : ℝ) (i : S) :
    step P (fun _ => a) i = a := by
  simp [step, ← Finset.sum_mul, hP.2 i]

private theorem step_add_const {P : S → S → ℝ} (hP : IsStochastic P)
    (v : S → ℝ) (a : ℝ) (i : S) :
    step P (fun j => v j + a) i = step P v i + a := by
  simpa [step, mul_add, Finset.sum_add_distrib] using
    congrArg (step P v i + ·) (step_const hP a i)

private theorem timeCost_bound {P : S → S → ℝ} (hP : IsStochastic P)
    {w : S → ℝ} {B : ℝ} (hw : ∀ i, |w i| ≤ B) (n : ℕ) (i : S) :
    |timeCost P w n i| ≤ B := by
  induction n generalizing i with
  | zero => exact hw i
  | succ n ih =>
    change |((step P)^[n+1] w) i| ≤ B
    rw [Function.iterate_succ_apply', abs_le]
    change -B ≤ step P (timeCost P w n) i ∧ step P (timeCost P w n) i ≤ B
    exact ⟨by simpa [step_const hP] using
      step_mono hP (fun j => (abs_le.mp (ih j)).1) i,
      by simpa [step_const hP] using
      step_mono hP (fun j => (abs_le.mp (ih j)).2) i⟩

variable [DecidableEq S]

private theorem step_merge (P : S → S → ℝ) (q s : S) (v : S → ℝ) (i : S) :
    step (merge P q s) v i = step P (fun j => v (redirect q s j)) (redirect q s i) := by
  simp only [step, merge, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem stochastic_merge {P : S → S → ℝ} (hP : IsStochastic P) (q s : S) :
    IsStochastic (merge P q s) := by
  refine ⟨fun i j => Finset.sum_nonneg fun k _ => ?_, fun i => ?_⟩
  · split <;> first | exact hP.1 _ _ | exact le_rfl
  · simpa [step] using (step_merge P q s (fun _ => 1) i).trans (step_const hP 1 _)

private theorem weighted_summable {a : ℕ → ℝ} {B d : ℝ} (ha : ∀ n, |a n| ≤ B)
    (hd : 0 ≤ d) (hd' : d < 1) : Summable (fun n => a n * d ^ n) := by
  apply Summable.of_norm_bounded (g := fun n => B * d ^ n)
    ((summable_geometric_of_lt_one hd hd').mul_left B)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd _)]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hd _)

private noncomputable def value (P : S → S → ℝ) (w : S → ℝ) (d : ℝ) (i : S) : ℝ :=
  ∑' n, timeCost P w n i * d ^ n

omit [DecidableEq S] in
private theorem value_eq {P : S → S → ℝ} (hP : IsStochastic P) {w : S → ℝ}
    {B d : ℝ} (hw : ∀ i, |w i| ≤ B) (hd : 0 ≤ d) (hd' : d < 1) (i : S) :
    value P w d i = w i + d * step P (value P w d) i := by
  have hs (j : S) : Summable (fun n => timeCost P w n j * d ^ n) :=
    weighted_summable (fun n => timeCost_bound hP hw n j) hd hd'
  have hterm (n : ℕ) : timeCost P w (n + 1) i * d ^ (n + 1) =
      (∑ j, P i j * (timeCost P w n j * d ^ n)) * d := by
    change ((step P)^[n+1] w) i * d ^ (n + 1) = _
    rw [Function.iterate_succ_apply']
    unfold step
    rw [Finset.sum_mul]
    simp only [pow_succ, mul_assoc]
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    rfl
  unfold value
  rw [(hs i).tsum_eq_zero_add]
  change w i * d ^ 0 + (∑' n, timeCost P w (n + 1) i * d ^ (n + 1)) = _
  simp only [pow_zero, mul_one]
  congr 1
  simp_rw [hterm]
  rw [tsum_mul_right, Summable.tsum_finsetSum (fun j _ => (hs j).mul_left (P i j))]
  simp_rw [tsum_mul_left]
  exact mul_comm _ _

/-- Redirecting into a state of smaller discounted value makes the old value a
supersolution for the merged chain. A positive maximum of the value difference
would be at most the discount times itself. -/
private theorem value_merge_le {P : S → S → ℝ} (hP : IsStochastic P) {w : S → ℝ}
    {B d : ℝ} (hw : ∀ i, |w i| ≤ B) (hd : 0 ≤ d) (hd' : d < 1)
    (q s : S) (hqs : value P w d s ≤ value P w d q) (i : S) :
    value (merge P q s) (fun j => w (redirect q s j)) d i ≤ value P w d i := by
  let v := value P w d
  let u := value (merge P q s) (fun j => w (redirect q s j)) d
  have hv (j : S) : v (redirect q s j) ≤ v j := by
    by_cases hj : j = q
    · simpa [hj, redirect] using hqs
    · simp [redirect, hj]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun j => u j - v j) ⟨i, Finset.mem_univ i⟩
  let m := u k - v k
  have hbound (j : S) : u j ≤ v j + m := by
    have hj := hk j (Finset.mem_univ j)
    dsimp [m]
    linarith
  have hupper : u k ≤ v k + d * m := calc
    u k = w (redirect q s k) +
        d * step P (fun j => u (redirect q s j)) (redirect q s k) := by
      exact (value_eq (stochastic_merge hP q s) (fun j => hw (redirect q s j))
        hd hd' k).trans (by rw [step_merge])
    _ ≤ w (redirect q s k) +
        d * step P (fun j => v j + m) (redirect q s k) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (step_mono hP (fun j => (hbound (redirect q s j)).trans (add_le_add_left (hv j) m)) _) hd)
        (w (redirect q s k))
    _ = v (redirect q s k) + d * m := by
      rw [step_add_const hP, mul_add, ← add_assoc, ← value_eq hP hw hd hd']
    _ ≤ v k + d * m := add_le_add_left (hv k) _
  have hm : m ≤ 0 := by
    have h : m ≤ d * m := sub_le_iff_le_add.mpr (by simpa [add_comm] using hupper)
    by_contra! hp
    linarith [mul_lt_mul_of_pos_right hd' hp]
  have hfin : v i + m ≤ v i + 0 := add_le_add_right hm (v i)
  exact (hbound i).trans (hfin.trans_eq (add_zero _))

private theorem discounted_limit {a : ℕ → ℝ} {B c : ℝ} (ha : ∀ n, |a n| ≤ B)
    (hc : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun d : ℝ => (1 - d) * ∑' n, a n * d ^ n) (𝓝[<] 1) (𝓝 c) := by
  let b (n : ℕ) := a n - (if n = 0 then 0 else a (n - 1))
  have hsum (n : ℕ) : ∑ j ∈ range (n + 1), b j = a n := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [b]
  have hb : Tendsto (fun n => ∑ j ∈ range n, b j) atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [hsum] using hc
  apply (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb).congr'
  have hpos : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), 0 < d :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos, (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with d h0 h1
  have hs := weighted_summable ha h0.le h1
  have hshift : Summable (fun n => (if n = 0 then 0 else a (n - 1)) * d ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa [pow_succ, mul_assoc] using hs.mul_right d
  have hshift_sum : (∑' n, (if n = 0 then 0 else a (n - 1)) * d ^ n) =
      (∑' n, a n * d ^ n) * d := by
    rw [hshift.tsum_eq_zero_add]
    simp [pow_succ]
    rw [← tsum_mul_right]
    simp_rw [mul_assoc]
  simp only [b, sub_mul]
  rw [hs.tsum_sub hshift, hshift_sum]
  ring

omit [DecidableEq S] in
private theorem expected_weighted {P : S → S → ℝ} (hP : IsStochastic P) {w μ : S → ℝ}
    {B d : ℝ} (hw : ∀ i, |w i| ≤ B) (hd : 0 ≤ d) (hd' : d < 1) :
    expected μ (value P w d) = ∑' n, expected μ (timeCost P w n) * d ^ n := by
  unfold expected value
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum]
  · simp_rw [tsum_mul_left]
  · intro i _
    simpa only [mul_assoc] using
      (weighted_summable (fun n => timeCost_bound hP hw n i) hd hd').mul_left (μ i)

omit [DecidableEq S] in
private theorem expected_bound {P : S → S → ℝ} (hP : IsStochastic P) {w μ : S → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμsum : ∑ i, μ i = 1)
    {B : ℝ} (hw : ∀ i, |w i| ≤ B) (n : ℕ) :
    |expected μ (timeCost P w n)| ≤ B := calc
  _ ≤ ∑ i, |μ i * timeCost P w n i| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, μ i * B := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hμ i)]
    exact mul_le_mul_of_nonneg_left (timeCost_bound hP hw n i) (hμ i)
  _ = B := by rw [← Finset.sum_mul, hμsum, one_mul]

private noncomputable def normalized (P : S → S → ℝ) (w μ : S → ℝ) (d : ℝ) : ℝ :=
  (1 - d) * expected μ (value P w d)

omit [DecidableEq S] in
private theorem normalized_limit {P : S → S → ℝ} (hP : IsStochastic P) {w μ : S → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμsum : ∑ i, μ i = 1) {B c : ℝ}
    (hw : ∀ i, |w i| ≤ B) (hc : Tendsto (fun n => expected μ (timeCost P w n))
      atTop (𝓝 c)) : Tendsto (normalized P w μ) (𝓝[<] 1) (𝓝 c) := by
  apply (discounted_limit (expected_bound hP hμ hμsum hw) hc).congr'
  have hpos : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), 0 < d :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos, (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with d h0 h1
  rw [normalized, expected_weighted hP hw h0.le h1]

end OMA.S_mo_191960

open OMA.S_mo_191960

theorem OMA.solution : type_of% @OMA.S_mo_191960.main := by
  intro S _ _ P hP w μ hμ hμsum q s _ c cqs csq hc hqs hsq
  let W (i : S) : ℝ := w i
  let B : ℝ := ∑ i, W i
  have hw (i : S) : |W i| ≤ B := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg (w j)) (Finset.mem_univ i)
  have hbase := normalized_limit hP hμ hμsum hw hc
  have hleft := normalized_limit (stochastic_merge hP q s) hμ hμsum
    (fun i => hw (redirect q s i)) hqs
  have hright := normalized_limit (stochastic_merge hP s q) hμ hμsum
    (fun i => hw (redirect s q i)) hsq
  have hpos : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), 0 < d :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  have hcompare (a b : S) (d : ℝ) (h0 : 0 < d) (h1 : d < 1)
      (h : value P W d b ≤ value P W d a) :
      normalized (merge P a b) (fun j => W (redirect a b j)) μ d ≤ normalized P W μ d := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1.le)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (value_merge_le hP hw h0.le h1 a b h i) (hμ i)
  have hmin : min cqs csq ≤ c := by
    apply le_of_tendsto_of_tendsto (hleft.min hright) hbase
    filter_upwards [hpos, (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with d h0 h1
    rcases le_total (value P W d s) (value P W d q) with h | h
    · exact (min_le_left _ _).trans (hcompare q s d h0 h1 h)
    · exact (min_le_right _ _).trans (hcompare s q d h0 h1 h)
  exact min_le_iff.mp hmin
