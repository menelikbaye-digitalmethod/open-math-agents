import OMAStatements.S_mo_65931

open scoped BigOperators Topology
open Filter

open OMA.S_mo_65931

namespace RenewalThinning

noncomputable section

private theorem geom_sum_bound {x : ℝ} (hx : 0 ≤ x) (hx₂ : x < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, x ^ j) ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx₂)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hx n]

private theorem inverse_geom (s : ℝ) (hs : 0 < s) (n : ℕ) :
    1 / s ^ n - 1 = (1 - s) * ∑ j ∈ Finset.range n, 1 / s ^ (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    field_simp [hs.ne']; ring

private theorem available_normalized (δ c : ℝ) (u d : ℕ → ℝ) (n : ℕ) (hs : 0 < 1 - δ) :
    available δ u d n / (1 - δ) ^ n =
      c + (d n - c) / (1 - δ) ^ n - δ * ∑ j ∈ Finset.range n, (u j - c) / (1 - δ) ^ (j + 1) := by
  let s := 1 - δ
  have hs' : 0 < s := hs
  have factor (j : ℕ) (hj : j ∈ Finset.range n) :
      δ * s ^ (n - (j + 1)) * u j / s ^ n = δ * (u j / s ^ (j + 1)) := by
    have hn : n - (j + 1) + (j + 1) = n := Nat.sub_add_cancel (Finset.mem_range.mp hj)
    conv_lhs =>
      arg 2
      rw [← hn, pow_add]
    field_simp [hs'.ne']
  have hsum : (∑ j ∈ Finset.range n, δ * s ^ (n - (j + 1)) * u j) / s ^ n =
      δ * ∑ j ∈ Finset.range n, u j / s ^ (j + 1) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl factor
  have hconst : δ * ∑ j ∈ Finset.range n, c / s ^ (j + 1) = c / s ^ n - c := by
    have hδ : 1 - s = δ := by dsimp [s]; ring
    have h := inverse_geom s hs' n
    rw [hδ] at h
    calc
      _ = c * (δ * ∑ j ∈ Finset.range n, 1 / s ^ (j + 1)) := by
        rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← h]; ring
  change (d n - (∑ j ∈ Finset.range n, δ * s ^ (n - (j + 1)) * u j)) / s ^ n = _
  rw [sub_div, hsum]
  change d n / s ^ n - _ = c + (d n - c) / s ^ n - δ * ∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1)
  simp only [sub_div, Finset.sum_sub_distrib, mul_sub]
  rw [hconst]
  ring

private theorem ratio_sum_bound (s ρ K : ℝ) (hs : 0 < s) (hρ : 0 ≤ ρ) (hρs : ρ < s)
    (hK : 0 ≤ K) (n : ℕ) :
    (∑ j ∈ Finset.range n, K * (ρ / s) ^ (j + 1)) ≤ K / (1 - ρ / s) := by
  rw [← Finset.mul_sum, div_eq_mul_inv K (1 - ρ / s), ← one_div]
  have hnonneg : 0 ≤ ρ / s := div_nonneg hρ hs.le
  have hratio : ρ / s < 1 := (div_lt_one hs).2 hρs
  apply mul_le_mul_of_nonneg_left _ hK
  refine (Finset.sum_le_sum fun j _ => ?_).trans (geom_sum_bound hnonneg hratio n)
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hnonneg _) hratio.le

private theorem weighted_error_bound (u : ℕ → ℝ) (c s ρ K : ℝ)
    (hs : 0 < s) (hρ : 0 ≤ ρ) (hρs : ρ < s) (hK : 0 ≤ K)
    (hEnv : ∀ j, |u j - c| ≤ K * ρ ^ (j + 1)) (n : ℕ) :
    |∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1)| ≤ K / (1 - ρ / s) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (ratio_sum_bound s ρ K hs hρ hρs hK n)
  rw [abs_div, abs_of_pos (pow_pos hs _), div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hEnv j) (pow_nonneg hs.le _)

private theorem initial_error_bound (u : ℕ → ℝ) (c s ρ K : ℝ)
    (hs : 0 < s) (hs₂ : s ≤ 1) (hρ : 0 ≤ ρ) (hρs : ρ < s) (hK : 0 ≤ K)
    (hEnv : ∀ j, |u j - c| ≤ K * ρ ^ (j + 1)) (n : ℕ) :
    |(u n - c) * (1 / s ^ n - 1)| ≤ (1 - s) * (K / (1 - ρ / s)) := by
  rw [inverse_geom s hs n, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs₂)
    (Finset.sum_nonneg fun j _ => by positivity))]
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs₂)
  refine (Finset.sum_le_sum fun j hj => ?_).trans (ratio_sum_bound s ρ K hs hρ hρs hK n)
  simp only [div_pow, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
  refine (hEnv n).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact pow_le_pow_of_le_one hρ ((hρs.trans_le hs₂).le) (Nat.succ_le_succ (Nat.le_of_lt (Finset.mem_range.mp hj)))

/-- Both a stationary start and a restart have enough available mass to make a fixed
positive Bernoulli acceptance probability possible at every observation. -/
theorem available_uniform (u : ℕ → ℝ) (c m K ρ : ℝ)
    (hm : 0 < m) (hmc : m ≤ c) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hLow : ∀ n, m ≤ u n) (hEnv : ∀ n, |u n - c| ≤ K * ρ ^ (n + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ n, δ * (1 - δ) ^ n ≤ available δ u u n) ∧
      ∀ n, δ * (1 - δ) ^ n ≤ available δ u (fun _ => c) n := by
  let δ := min ((1 - ρ) / 2) (min (m / 2) (m * (1 - ρ) / (8 * (K + 1))))
  have hK₁ : 0 < K + 1 := by linarith
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hδρ : δ ≤ (1 - ρ) / 2 := min_le_left _ _
  have hδm : δ ≤ m / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ ≤ m * (1 - ρ) / (8 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let s := 1 - δ
  have hsρ : ρ < s := by dsimp [s]; linarith
  have hs : 0 < s := hρ.trans_lt hsρ
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith
  have hδ₁ : δ < 1 := by dsimp [s] at hs; linarith
  have hRatio : 0 < 1 - ρ / s := sub_pos.mpr ((div_lt_one hs).2 hsρ)
  have hDen : (1 - ρ) / 2 ≤ 1 - ρ / s := by
    have h := mul_le_of_le_one_right (sub_nonneg.mpr hsρ.le) hs₁
    have h' : s - ρ ≤ (1 - ρ / s) := by
      calc
        s - ρ ≤ (s - ρ) / s := (le_div_iff₀ hs).2 h
        _ = _ := by rw [sub_div, div_self hs.ne']
    dsimp [s] at h'
    linarith
  have hBound : δ * (K / (1 - ρ / s)) ≤ m / 4 := by
    have hA := (le_div_iff₀ (show 0 < 8 * (K + 1) by positivity)).1 hδK
    have hB := mul_le_mul_of_nonneg_left hDen (show 0 ≤ 2 * m by positivity)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hRatio).2
    nlinarith [mul_nonneg hδ.le hK]
  have hWeight (n : ℕ) :
      δ * |∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1)| ≤ m / 4 :=
    (mul_le_mul_of_nonneg_left (weighted_error_bound u c s ρ K hs hρ hsρ hK hEnv n) hδ.le).trans hBound
  refine ⟨δ, hδ, hδ₁, ?_, ?_⟩
  · intro n
    apply (le_div_iff₀ (pow_pos hs n)).1
    rw [available_normalized δ c u u n hs]
    have hInit := initial_error_bound u c s ρ K hs hs₁ hρ hsρ hK hEnv n
    have hδs : 1 - s = δ := by dsimp [s]; ring
    rw [hδs] at hInit
    have hInit' := (abs_le.mp (hInit.trans hBound)).1
    have hId : c + (u n - c) / s ^ n = u n + (u n - c) * (1 / s ^ n - 1) := by ring
    change δ ≤ c + (u n - c) / s ^ n - δ * ∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1)
    rw [hId]
    have hWeight' := (mul_le_mul_of_nonneg_left
      (le_abs_self (∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1))) hδ.le).trans (hWeight n)
    linarith [hLow n]
  · intro n
    apply (le_div_iff₀ (pow_pos hs n)).1
    rw [available_normalized δ c u (fun _ => c) n hs]
    change δ ≤ c + (c - c) / s ^ n - δ * ∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1)
    have hWeight' := (mul_le_mul_of_nonneg_left
      (le_abs_self (∑ j ∈ Finset.range n, (u j - c) / s ^ (j + 1))) hδ.le).trans (hWeight n)
    simp only [sub_self, zero_div, add_zero]
    linarith

section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [LE M]

private theorem raw_expansion (k : Kernel M) (δ : ℝ) (v : M) (n : ℕ) :
    raw k δ v n = (k.advance^[n]) v - ∑ j ∈ Finset.range n,
      (δ * (1 - δ) ^ (n - (j + 1))) • (k.advance^[j + 1]) k.atom := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [raw, ih, sub_sub, map_sub, map_add, map_sum, map_smul, Function.iterate_succ_apply',
      Finset.sum_range_succ']
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_smul, Function.iterate_succ_apply', Nat.succ_sub_succ_eq_sub]

private theorem hit_raw (k : Kernel M) (δ : ℝ) (v : M) (n : ℕ) :
    k.hit (raw k δ v n) = available δ (hits k (restart k)) (hits k v) n := by
  unfold available hits restart
  rw [raw_expansion, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, Function.iterate_succ_apply]

private theorem total_raw (k : Kernel M) (δ : ℝ) (v : M) (hv : k.total v = 1) (n : ℕ) :
    k.total (raw k δ v n) = (1 - δ) ^ n := by
  induction n with
  | zero => simpa only [raw, pow_zero] using hv
  | succ n ih =>
    rw [raw, k.total_advance, map_sub, map_smul, smul_eq_mul, k.total_atom, ih, pow_succ]
    ring

private theorem raw_nonneg (k : Kernel M) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (v : M) (hv : 0 ≤ v)
    (hEnough : ∀ n, δ * (1 - δ) ^ n ≤ available δ (hits k (restart k)) (hits k v) n)
    (n : ℕ) : 0 ≤ raw k δ v n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [raw]
    apply k.advance_nonneg
    apply k.remove_nonneg _ _ ih (mul_nonneg hδ (pow_nonneg (sub_nonneg.mpr hδ₁) n))
    rw [hit_raw]
    exact hEnough n

private theorem selected_raw (k : Kernel M) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (v : M) (hEnough : ∀ n, δ * (1 - δ) ^ n ≤ available δ (hits k (restart k)) (hits k v) n) (n : ℕ) :
    selected k (accept k δ v n) (raw k δ v n) = (δ * (1 - δ) ^ n) • k.atom := by
  have hmass : 0 < k.hit (raw k δ v n) := by
    rw [hit_raw]
    exact (mul_pos hδ (pow_pos (sub_pos.mpr hδ₁) n)).trans_le (hEnough n)
  unfold selected accept
  rw [div_mul_cancel₀ _ hmass.ne']

private theorem accept_range (k : Kernel M) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (v : M) (hEnough : ∀ n, δ * (1 - δ) ^ n ≤ available δ (hits k (restart k)) (hits k v) n) (n : ℕ) :
    0 < accept k δ v n ∧ accept k δ v n ≤ 1 := by
  have hnum : 0 < δ * (1 - δ) ^ n := mul_pos hδ (pow_pos (sub_pos.mpr hδ₁) n)
  have hav : δ * (1 - δ) ^ n ≤ k.hit (raw k δ v n) := by rw [hit_raw]; exact hEnough n
  exact ⟨div_pos hnum (hnum.trans_le hav), (div_le_one (hnum.trans_le hav)).2 hav⟩

private theorem branch_smul (k : Kernel M) (p a : ℝ) (v : M) (b : Bool) :
    branch k p (a • v) b = a • branch k p v b := by
  have hSel : selected k p (a • v) = a • selected k p v := by
    simp only [selected, map_smul, smul_eq_mul, smul_smul]
    congr 1
    ring
  cases b <;> simp [branch, hSel, smul_sub]

private theorem branch_sum (k : Kernel M) (p : ℝ) (v : M) :
    branch k p v false + branch k p v true = k.advance v := by
  simp only [branch, ← map_add, sub_add_cancel]

private theorem observe_smul (k : Kernel M) (δ : ℝ) (v₀ v : M) (a : ℝ)
    (seen : Bool) (n : ℕ) (w : List Bool) :
    observe k δ v₀ (a • v) seen n w = a • observe k δ v₀ v seen n w := by
  induction w generalizing v seen n with
  | nil => rfl
  | cons b w ih => cases b <;> simp [observe, branch_smul, ih]

private theorem observe_total (k : Kernel M) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (v₀ : M) (hv₀ : k.total v₀ = 1)
    (hEnough : ∀ seen n, δ * (1 - δ) ^ n ≤
      available δ (hits k (restart k)) (hits k (base k v₀ seen)) n)
    (seen : Bool) (n : ℕ) (w : List Bool) :
    k.total (observe k δ v₀ (raw k δ (base k v₀ seen) n) seen n w) =
      (1 - δ) ^ n * coinWord δ w := by
  induction w generalizing seen n with
  | nil =>
    rw [observe, coinWord, mul_one]
    apply total_raw
    cases seen <;> simp [base, hv₀, restart, k.total_advance, k.total_atom]
  | cons b w ih =>
    have hSel := selected_raw k hδ hδ₁ (base k v₀ seen) (hEnough seen) n
    cases b with
    | false =>
      rw [observe, branch, hSel, ← raw, ih, coinWord, pow_succ, mul_assoc]
    | true =>
      rw [observe, branch, hSel, map_smul, observe_smul, map_smul, smul_eq_mul, coinWord]
      have hstart : k.advance k.atom = raw k δ (base k v₀ true) 0 := rfl
      rw [hstart, ih, pow_zero, one_mul]
      ring

/-- Exponential convergence of renewal masses yields strictly positive Bernoulli
thinning on every finite observation window, simultaneously. -/
theorem stationary_thinning (k : Kernel M) (v₀ : M) (hv₀ : 0 ≤ v₀) (hv : k.total v₀ = 1)
    (hStat : k.advance v₀ = v₀)
    (c m K ρ : ℝ) (hc : k.hit v₀ = c) (hm : 0 < m) (hmc : m ≤ c)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hLow : ∀ n, m ≤ hits k (restart k) n)
    (hEnv : ∀ n, |hits k (restart k) n - c| ≤ K * ρ ^ (n + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ seen n,
        0 < accept k δ (base k v₀ seen) n ∧ accept k δ (base k v₀ seen) n ≤ 1 ∧
        0 ≤ raw k δ (base k v₀ seen) n ∧
        0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false ∧
        0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true ∧
        branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false +
          branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true =
          k.advance (raw k δ (base k v₀ seen) n)) ∧
      ∀ w, k.total (observe k δ v₀ v₀ false 0 w) = coinWord δ w := by
  obtain ⟨δ, hδ, hδ₁, hRestart, hStart⟩ :=
    available_uniform (hits k (restart k)) c m K ρ hm hmc hK hρ hρ₁ hLow hEnv
  have hStatHits : hits k v₀ = fun _ => c := by
    funext n
    unfold hits
    rw [Function.iterate_fixed hStat, hc]
  have hEnough (seen : Bool) (n : ℕ) : δ * (1 - δ) ^ n ≤
      available δ (hits k (restart k)) (hits k (base k v₀ seen)) n := by
    cases seen
    · simpa only [base, Bool.false_eq_true, ↓reduceIte, hStatHits] using hStart n
    · exact hRestart n
  refine ⟨δ, hδ, hδ₁, ?_, ?_⟩
  · intro seen n
    have hp := accept_range k δ hδ hδ₁ (base k v₀ seen) (hEnough seen) n
    have hbase : 0 ≤ base k v₀ seen := by
      cases seen
      · exact hv₀
      · exact k.advance_nonneg _ k.atom_nonneg
    have hraw := raw_nonneg k δ hδ.le hδ₁.le _ hbase (hEnough seen) n
    have hSel := selected_raw k hδ hδ₁ (base k v₀ seen) (hEnough seen) n
    refine ⟨hp.1, hp.2, hraw, ?_, ?_, branch_sum _ _ _⟩
    · rw [branch, hSel, ← raw]
      exact raw_nonneg k δ hδ.le hδ₁.le _ hbase (hEnough seen) (n + 1)
    · rw [branch, hSel]
      apply k.advance_nonneg
      have hnonneg : 0 ≤ δ * (1 - δ) ^ n := mul_nonneg hδ.le (pow_nonneg (sub_nonneg.mpr hδ₁.le) n)
      -- The selected atom is a nonnegative distribution at the observed renewal state.
      exact k.smul_nonneg_atom _ hnonneg
  · intro w
    simpa only [raw, base, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul] using
      observe_total k hδ hδ₁ v₀ hv hEnough false 0 w

end

private theorem tail_succ (gap : ℕ → ℝ) (hg : Summable gap) (i : ℕ) :
    gapTail gap i = gap i + gapTail gap (i + 1) := by
  unfold gapTail
  have h := ((summable_nat_add_iff i).2 hg).tsum_eq_zero_add
  simpa only [zero_add, add_right_comm, Nat.add_assoc] using h

private theorem tail_zero (gap : ℕ → ℝ) (hSum : (∑' i, gap i) = 1) : gapTail gap 0 = 1 := by
  simpa [gapTail] using hSum

private theorem tail_nonneg (gap : ℕ → ℝ) (hNonneg : ∀ i, 0 ≤ gap i) (i : ℕ) :
    0 ≤ gapTail gap i := tsum_nonneg fun j => hNonneg (j + i)

private theorem density_pos (gap : ℕ → ℝ) (hNonneg : ∀ i, 0 ≤ gap i) (hSum : (∑' i, gap i) = 1)
    (hTail : Summable (gapTail gap)) : 0 < density gap := by
  unfold density
  apply inv_pos.mpr
  have h := hTail.le_tsum 0 (fun i _ => tail_nonneg gap hNonneg i)
  rw [tail_zero gap hSum] at h
  linarith

private theorem equilibrium_nonneg (gap : ℕ → ℝ) (hNonneg : ∀ i, 0 ≤ gap i) (hSum : (∑' i, gap i) = 1)
    (hTail : Summable (gapTail gap)) : 0 ≤ equilibrium gap hTail :=
  fun i => mul_nonneg (density_pos gap hNonneg hSum hTail).le (tail_nonneg gap hNonneg i)

private theorem equilibrium_total (gap : ℕ → ℝ) (hNonneg : ∀ i, 0 ≤ gap i) (hSum : (∑' i, gap i) = 1)
    (hTail : Summable (gapTail gap)) : total (equilibrium gap hTail) = 1 := by
  change (∑' i, density gap * gapTail gap i) = 1
  have h := (density_pos gap hNonneg hSum hTail).ne'
  rw [Summable.tsum_mul_left _ hTail]
  exact inv_mul_cancel₀ (fun hz => h (by simp [density, hz]))

private theorem equilibrium_fixed (gap : ℕ → ℝ) (hg : Summable gap) (hSum : (∑' i, gap i) = 1)
    (hTail : Summable (gapTail gap)) : countdown gap hg (equilibrium gap hTail) = equilibrium gap hTail := by
  apply Subtype.ext
  funext i
  change density gap * gapTail gap (i + 1) + density gap * gapTail gap 0 * gap i =
    density gap * gapTail gap i
  conv_rhs => rw [tail_succ gap hg i]
  rw [tail_zero gap hSum]
  ring

private theorem equilibrium_hit (gap : ℕ → ℝ) (hSum : (∑' i, gap i) = 1)
    (hTail : Summable (gapTail gap)) : hit (equilibrium gap hTail) = density gap := by
  change density gap * gapTail gap 0 = density gap
  rw [tail_zero gap hSum, mul_one]

/-- Starting at a renewal, the return mass is positive at every integer time
when a unit gap has positive probability. -/
private theorem iterate_atom_hit_pos (gap : ℕ → ℝ) (hg : Summable gap)
    (hNonneg : ∀ i, 0 ≤ gap i) (hSum : (∑' i, gap i) = 1) (hUnit : 0 < gap 0) (n : ℕ) :
    let k := countdownKernel gap hg hNonneg hSum
    0 ≤ (k.advance^[n]) k.atom ∧ 0 < k.hit ((k.advance^[n]) k.atom) := by
  let k := countdownKernel gap hg hNonneg hSum
  change 0 ≤ (k.advance^[n]) k.atom ∧ 0 < k.hit ((k.advance^[n]) k.atom)
  induction n with
  | zero =>
    refine ⟨k.atom_nonneg, ?_⟩
    change (0 : ℝ) < if (0 : ℕ) = 0 then 1 else 0
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨k.advance_nonneg _ ih.1, ?_⟩
    change (0 : ℝ) < ((k.advance^[n]) k.atom).val 1 + ((k.advance^[n]) k.atom).val 0 * gap 0
    exact add_pos_of_nonneg_of_pos (ih.1 1) (mul_pos ih.2 hUnit)

private theorem uniform_positive (u : ℕ → ℝ) (c K ρ : ℝ) (hc : 0 < c) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hPos : ∀ n, 0 < u n) (hEnv : ∀ n, |u n - c| ≤ K * ρ ^ (n + 1)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ ∀ n, m ≤ u n := by
  have hLim : Tendsto (fun n : ℕ => K * ρ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul, mul_zero, mul_assoc, mul_left_comm] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).mul_const ρ).const_mul K
  have hEventually : ∀ᶠ n in atTop, K * ρ ^ (n + 1) < c / 2 := hLim.eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  let S := (Finset.range N).image u ∪ {c / 2}
  have hS : S.Nonempty := ⟨c / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let m := S.min' hS
  have hmS : m ∈ S := Finset.min'_mem _ _
  have hmhalf : m ≤ c / 2 := Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hm : 0 < m := by
    obtain him | heq := Finset.mem_union.mp hmS
    · obtain ⟨n, -, hn⟩ := Finset.mem_image.mp him
      exact hn ▸ hPos n
    · have hh := Finset.mem_singleton.mp heq
      linarith
  refine ⟨m, hm, by linarith, fun n => ?_⟩
  by_cases hn : n < N
  · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  · have he := (abs_le.mp (hEnv n)).1
    have hn' := hN n (le_of_not_gt hn)
    linarith

/-- Concrete countable-state version of stationary Bernoulli thinning. -/
theorem countdown_thinning (gap : ℕ → ℝ) (hg : Summable gap) (hNonneg : ∀ i, 0 ≤ gap i)
    (hSum : (∑' i, gap i) = 1) (hUnit : 0 < gap 0) (hTail : Summable (gapTail gap))
    (K ρ : ℝ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hEnv : ∀ n, |hits (countdownKernel gap hg hNonneg hSum)
      (restart (countdownKernel gap hg hNonneg hSum)) n - density gap| ≤ K * ρ ^ (n + 1)) :
    let k := countdownKernel gap hg hNonneg hSum
    let v₀ := equilibrium gap hTail
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ seen n,
        0 < accept k δ (base k v₀ seen) n ∧ accept k δ (base k v₀ seen) n ≤ 1 ∧
        0 ≤ raw k δ (base k v₀ seen) n ∧
        0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false ∧
        0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true ∧
        branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false +
          branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true =
          k.advance (raw k δ (base k v₀ seen) n)) ∧
      ∀ w, k.total (observe k δ v₀ v₀ false 0 w) = coinWord δ w := by
  let k := countdownKernel gap hg hNonneg hSum
  let v₀ := equilibrium gap hTail
  let u := hits k (restart k)
  have hPos (n : ℕ) : 0 < u n := by
    have hs := (iterate_atom_hit_pos gap hg hNonneg hSum hUnit (n + 1)).2
    rw [Function.iterate_succ_apply] at hs
    exact hs
  obtain ⟨m, hm, hmc, hLow⟩ := uniform_positive u (density gap) K ρ
    (density_pos gap hNonneg hSum hTail) hρ hρ₁ hPos hEnv
  exact stationary_thinning k v₀ (equilibrium_nonneg gap hNonneg hSum hTail)
    (equilibrium_total gap hNonneg hSum hTail) (equilibrium_fixed gap hg hSum hTail)
    (density gap) m K ρ (equilibrium_hit gap hSum hTail) hm hmc hK hρ hρ₁ hLow hEnv

theorem runsGap_summable (α : ℝ) (ones : ℕ → ℝ) (hOnes : Summable ones) :
    Summable (runsGap α ones) :=
  (summable_nat_add_iff 1).1 (hOnes.mul_left _)

theorem runsGap_nonneg (α : ℝ) (ones : ℕ → ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hOnesNonneg : ∀ i, 0 ≤ ones i) (n : ℕ) : 0 ≤ runsGap α ones n := by
  cases n with
  | zero => exact hα
  | succ n => exact mul_nonneg (sub_nonneg.mpr hα₁) (hOnesNonneg n)

theorem runsGap_total (α : ℝ) (ones : ℕ → ℝ) (hOnes : Summable ones)
    (hOnesSum : (∑' i, ones i) = 1) : (∑' i, runsGap α ones i) = 1 := by
  rw [(runsGap_summable α ones hOnes).tsum_eq_zero_add]
  change α + (∑' i : ℕ, ((1 - α) * ones i)) = 1
  rw [Summable.tsum_mul_left _ hOnes, hOnesSum, mul_one]
  ring

theorem runsGap_tail_succ (α : ℝ) (ones : ℕ → ℝ) (hOnes : Summable ones) (i : ℕ) :
    gapTail (runsGap α ones) (i + 1) = (1 - α) * gapTail ones i := by
  simp only [gapTail, runsGap]
  exact Summable.tsum_mul_left _ ((summable_nat_add_iff i).2 hOnes)

theorem runsGap_tail_summable (α β : ℝ) (ones : ℕ → ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hβ : 0 ≤ β) (hβ₁ : β < 1) (hOnes : Summable ones) (hOnesNonneg : ∀ i, 0 ≤ ones i)
    (hGeom : ∀ i, gapTail ones i ≤ β ^ i) : Summable (gapTail (runsGap α ones)) := by
  apply (summable_nat_add_iff 1).1
  refine Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => runsGap_nonneg α ones hα hα₁ hOnesNonneg (j + (i + 1))) ?_
    ((summable_geometric_of_lt_one hβ hβ₁).mul_left (1 - α))
  intro i
  rw [runsGap_tail_succ α ones hOnes]
  exact mul_le_mul_of_nonneg_left (hGeom i) (sub_nonneg.mpr hα₁)

/-- `true` represents a zero site. The prescribed positive Bernoulli two-site marginal
cannot fit inside a process that never has two neighboring zeros. -/
theorem isolated_zeros_obstruction (joint : (Bool × Bool) → (Bool × Bool) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hNonneg : ∀ x y, 0 ≤ joint x y)
    (hSupport : ∀ x y, ¬ ((y.1 = true → x.1 = true) ∧ (y.2 = true → x.2 = true)) → joint x y = 0)
    (hIsolated : (∑ y : Bool × Bool, joint (true, true) y) = 0)
    (hProduct : (∑ x : Bool × Bool, joint x (true, true)) = δ ^ 2) : False := by
  have hTerm : joint (true, true) (true, true) ≤ ∑ y : Bool × Bool, joint (true, true) y :=
    Finset.single_le_sum (f := joint (true, true)) (fun y _ => hNonneg _ y) (Finset.mem_univ (true, true))
  rw [hIsolated] at hTerm
  have hZero : ∀ x : Bool × Bool, joint x (true, true) = 0 := by
    intro x
    by_cases h : x = (true, true)
    · subst x
      exact le_antisymm hTerm (hNonneg _ _)
    · apply hSupport
      intro hImp
      exact h (Prod.ext (hImp.1 rfl) (hImp.2 rfl))
  simp only [hZero, Finset.sum_const_zero] at hProduct
  exact (pow_pos hδ 2).ne' hProduct.symm

end

end RenewalThinning

theorem OMA.solution : type_of% @OMA.S_mo_65931.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro gap hg hNonneg hSum hUnit hTail
    dsimp only
    rintro ⟨K, ρ, hK, hρ, hρ₁, hEnv⟩
    exact RenewalThinning.countdown_thinning gap hg hNonneg hSum hUnit hTail K ρ hK hρ hρ₁ hEnv
  · intro α β ones hα hα₁ hβ hβ₁ hOnes hOnesNonneg hOnesSum hGeom
    exact ⟨RenewalThinning.runsGap_summable α ones hOnes,
      RenewalThinning.runsGap_nonneg α ones hα.le hα₁ hOnesNonneg,
      RenewalThinning.runsGap_total α ones hOnes hOnesSum, hα,
      RenewalThinning.runsGap_tail_summable α β ones hα.le hα₁ hβ hβ₁ hOnes hOnesNonneg hGeom⟩
  · intro joint δ hδ hNonneg hSupport hIsolated hProduct
    exact RenewalThinning.isolated_zeros_obstruction joint δ hδ hNonneg hSupport hIsolated hProduct
