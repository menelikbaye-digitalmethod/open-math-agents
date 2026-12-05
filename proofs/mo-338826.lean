import OMAStatements.S_mo_338826
import Mathlib



namespace OMA.P_mo_338826

open Filter Topology OMA.S_mo_338826

noncomputable def W (C r s : ℝ) : ℝ := (C + 4 * r * (1 - s)) / (C + 4 * r)

noncomputable def sig (p : ℕ) (C r s : ℝ) : ℝ := (s * C / (C + 4 * r * (1 - s))) ^ p

noncomputable def E (A B C r s : ℝ) : ℝ :=
  2 * A * r * (s / (C + 4 * r)) + (B - (2 * A - 4 * B) / C * r) * W C r s - B

/-- the LHS series with A = 0, B = 1, evaluated at a parameter x -/
noncomputable def F (p : ℕ) (C x : ℝ) : ℝ := ∑' k, lhsTerm p 0 1 C k * x ^ k

/-- x times the derivative of F: sum of k a k x^k / C^(pk) -/
noncomputable def Gd (p : ℕ) (C x : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * lhsTerm p 0 1 C k * x ^ k

/-- the RHS coefficient C(2k,k) sum_j r^(k-pj) C(k,pj) C(2j,j) C(pj,j) -/
noncomputable def cc (p : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) *
    (∑ j ∈ Finset.range (k + 1),
      r ^ (k - p * j) * ((Nat.choose k (p * j) * Nat.choose (2 * j) j * Nat.choose (p * j) j : ℕ) : ℝ))

lemma denom_ne (C r s : ℝ) (hC : 0 < C * (C + 4 * r)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < C * (C + 4 * r * (1 - s)) := by
  have e : C * (C + 4 * r * (1 - s)) = s * (C * C) + (1 - s) * (C * (C + 4 * r)) := by ring
  rcases hs with ⟨h0, h1⟩
  have hCC : 0 < C * C := by
    rcases lt_trichotomy C 0 with h | h | h
    · nlinarith
    · subst h; simp at hC
    · nlinarith
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simpa using hC
  · rw [e]; nlinarith [mul_pos h hCC, mul_nonneg (sub_nonneg.2 h1) hC.le]

lemma base_facts (C r s : ℝ) (hC : 0 < C * (C + 4 * r)) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < s * C / (C + 4 * r * (1 - s)) ∧ s * C / (C + 4 * r * (1 - s)) < 1 ∧
      (1 - s) / (1 - s * C / (C + 4 * r * (1 - s))) = W C r s := by
  have hd := denom_ne C r s hC ⟨hs.1.le, hs.2.le⟩
  have hC4 : C + 4 * r ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  set d := C + 4 * r * (1 - s) with hd_def
  have hdne : d ≠ 0 := by rintro h; rw [h] at hd; simp at hd
  have hd2 : 0 < d ^ 2 := lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hdne))
  have hb0 : 0 < s * C / d := by
    have : s * C / d = s * (C * d) / d ^ 2 := by
      field_simp
    rw [this]; exact div_pos (mul_pos hs.1 hd) hd2
  have hdC4 : 0 < (C + 4 * r) * d := by
    have e : (C + 4 * r) * d = s * (C * (C + 4 * r)) + (1 - s) * (C + 4 * r) ^ 2 := by
      rw [hd_def]; ring
    rw [e]
    have : 0 < s * (C * (C + 4 * r)) := mul_pos hs.1 hC
    nlinarith [sq_nonneg (C + 4 * r), mul_nonneg (sub_nonneg.2 hs.2.le) (sq_nonneg (C + 4 * r))]
  have e2 : 1 - s * C / d = (1 - s) * ((C + 4 * r) * d) / d ^ 2 := by
    field_simp; rw [hd_def]; ring
  have h1b : 0 < 1 - s * C / d := by
    rw [e2]; exact div_pos (mul_pos (sub_pos.2 hs.2) hdC4) hd2
  refine ⟨hb0, by linarith, ?_⟩
  have hs1 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
  rw [e2, W, ← hd_def]
  field_simp

private lemma choose_half_step (m n : ℕ) :
    (n + 1 : ℝ) * Ring.choose ((m : ℝ) + 1 / 2 + (n + 1) - 1) (n + 1) =
      ((m : ℝ) + 1 / 2 + n) * Ring.choose ((m : ℝ) + 1 / 2 + n - 1) n := by
  have h := Ring.choose_smul_choose ((m : ℝ) + 1 / 2 + (n + 1) - 1)
    (n := n + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    Nat.add_sub_cancel] at h
  rw [Ring.choose_one_right] at h
  convert h using 1
  congr 1
  · ring
  · congr 1; ring

private lemma central_choose_shift (m n : ℕ) :
    (Nat.centralBinom (m + n) : ℝ) * (Nat.choose (m + n) m : ℝ) =
      (Nat.centralBinom m : ℝ) * 4 ^ n *
        Ring.choose ((m : ℝ) + 1 / 2 + n - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := Nat.succ_mul_centralBinom_succ (m + n)
    have h₂ := Nat.choose_mul_succ_eq (m + n) m
    rw [show m + n + 1 - m = n + 1 by omega] at h₂
    have h₁' := congrArg (fun x : ℕ => (x : ℝ)) h₁
    have h₂' := congrArg (fun x : ℕ => (x : ℝ)) h₂
    push_cast at h₁' h₂'
    have hpos : (0 : ℝ) < (m : ℝ) + n + 1 := by positivity
    refine mul_left_cancel₀ (show (n + 1 : ℝ) ≠ 0 by positivity) ?_
    push_cast
    rw [show m + (n + 1) = m + n + 1 by omega]
    calc
      ((n : ℝ) + 1) * ((Nat.centralBinom (m + n + 1) : ℝ) *
          (Nat.choose (m + n + 1) m : ℝ)) =
        ((m : ℝ) + n + 1) * (Nat.centralBinom (m + n + 1) : ℝ) *
          (Nat.choose (m + n) m : ℝ) := by
        linear_combination -(Nat.centralBinom (m + n + 1) : ℝ) * h₂'
      _ = (4 * ((m : ℝ) + 1 / 2 + n)) *
          ((Nat.centralBinom (m + n) : ℝ) * (Nat.choose (m + n) m : ℝ)) := by
        rw [h₁']
        ring
      _ = ((n : ℝ) + 1) * ((Nat.centralBinom m : ℝ) * 4 ^ (n + 1) *
          Ring.choose ((m : ℝ) + 1 / 2 + ((n : ℝ) + 1) - 1) (n + 1)) := by
        rw [ih, pow_succ]
        linear_combination -(Nat.centralBinom m : ℝ) * 4 ^ n * 4 * choose_half_step m n

private lemma hasSum_shifted_row (m : ℕ) (r t : ℝ) (h : |4 * r * t| < 1) :
    HasSum (fun n : ℕ => (Nat.centralBinom (m + n) : ℝ) *
      (Nat.choose (m + n) m : ℝ) * r ^ n * t ^ (m + n))
      ((Nat.centralBinom m : ℝ) * t ^ m * (1 - 4 * r * t) ^ (-((m : ℝ) + 1 / 2))) := by
  have hm : 4 * r * t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    simpa only [ENNReal.ofReal_lt_one] using h
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((m : ℝ) + 1 / 2)).hasSum hm
  have hs' := hs.mul_left ((Nat.centralBinom m : ℝ) * t ^ m)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs'
  simp only [one_div] at hs'
  rw [← Real.rpow_neg (by linarith [(abs_lt.mp h).2] : 0 ≤ 1 - 4 * r * t)] at hs'
  simp only [one_div] at ⊢
  refine hs'.congr_fun (fun n => ?_)
  rw [central_choose_shift, pow_add, mul_pow, mul_pow]
  ring

private lemma coeff_bound_of_affine (a : ℕ → ℝ) (u v l : ℝ) (hne : u ≠ 0 ∨ v ≠ 0)
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, a k * (u * k + v)) atTop (𝓝 l)) :
    ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M := by
  have ht : Tendsto (fun k : ℕ => a k * (u * k + v)) atTop (𝓝 0) := by
    have hh := (h.comp (tendsto_add_atTop_nat 1)).sub h
    simpa [Function.comp, Finset.sum_range_succ] using hh
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto _ ht)
  have hb (n : ℕ) : ‖a n‖ * ‖u * n + v‖ ≤ M := by
    rw [← norm_mul]
    exact hM _ ⟨n, rfl⟩
  by_cases hu : u = 0
  · have hv : v ≠ 0 := hne.resolve_left (fun h => h hu)
    refine ⟨M / ‖v‖, fun n => (le_div_iff₀ (norm_pos_iff.mpr hv)).2 ?_⟩
    simpa [hu] using hb n
  have ha : ∀ᶠ n : ℕ in atTop, (1 + ‖v‖) / ‖u‖ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  refine ⟨max M (∑ j ∈ Finset.range N, ‖a j‖), fun n => ?_⟩
  by_cases hn : N ≤ n
  · apply le_trans _ (le_max_left _ _)
    have h₁ := (div_le_iff₀ (norm_pos_iff.mpr hu)).1 (hN n hn)
    have h₂ := norm_sub_le (u * n + v) v
    rw [add_sub_cancel_right, norm_mul, Real.norm_natCast] at h₂
    have h₃ : 1 ≤ ‖u * n + v‖ := by linarith
    exact (show ‖a n‖ ≤ ‖a n‖ * ‖u * n + v‖ by
      simpa using mul_le_mul_of_nonneg_left h₃ (norm_nonneg (a n))).trans (hb n)
  · exact (Finset.single_le_sum (f := fun n => ‖a n‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)

private lemma radial_hasSeries (a : ℕ → ℝ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) :
    HasFPowerSeriesOnBall (fun x : ℝ => ∑' n, a n * x ^ n)
      (FormalMultilinearSeries.ofScalars ℝ a) 0 1 := by
  obtain ⟨M, hM⟩ := ha
  set f := FormalMultilinearSeries.ofScalars ℝ a
  have hr : 1 ≤ f.radius := by
    simpa using f.le_radius_of_bound M (r := 1) (fun n => by
      simpa [f, FormalMultilinearSeries.ofScalars_norm] using hM n)
  have h := (f.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr
  change HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum a) f 0 1 at h
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using h

private lemma in_radial_ball {x : ℝ} (hx : ‖x‖ < 1) : x ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_lt_one.mpr hx

private lemma radial_hasSum (a : ℕ → ℝ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    using (radial_hasSeries a ha).hasSum (in_radial_ball hx)

private lemma radial_deriv (a : ℕ → ℝ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    {x : ℝ} (hx : ‖x‖ < 1) :
    HasDerivAt (fun y : ℝ => ∑' n, a n * y ^ n)
      (∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1))) x := by
  obtain ⟨q, hqx, hq⟩ := exists_between hx
  have hq₀ : 0 < q := (norm_nonneg x).trans_lt hqx
  obtain ⟨M, hM⟩ := ha
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgeom : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hq₀] using hq)
  have hu : Summable (fun n : ℕ => M * ((n : ℝ) * q ^ (n - 1))) := by
    apply (hgeom.mul_left (M / q)).congr
    intro n
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ]; field_simp
  have hx' : x ∈ Set.Ioo (-q) q := by
    simpa [Real.norm_eq_abs, abs_lt] using hqx
  have h₀ : (0 : ℝ) ∈ Set.Ioo (-q) q := by constructor <;> linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (y : ℝ) => a n * y ^ n)
    (g' := fun (n : ℕ) (y : ℝ) => a n * ((n : ℝ) * y ^ (n - 1))) hu isOpen_Ioo
    (convex_Ioo (-q) q).isPreconnected ?_ ?_ h₀ ?_ hx'
  · intro n y _
    exact (hasDerivAt_pow n y).const_mul (a n)
  · intro n y hy
    have h : ‖y‖ ≤ q := (abs_lt.2 hy : |y| < q).le
    rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast]
    exact mul_le_mul (hM n) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _)) (by positivity) hM₀
  · exact (radial_hasSum a ⟨M, hM⟩ (by simp : ‖(0 : ℝ)‖ < 1)).summable

private lemma radial_weighted (a : ℕ → ℝ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    {x : ℝ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => (n : ℝ) * a n * x ^ n) := by
  obtain ⟨M, hM⟩ := ha
  have h : Summable (fun n : ℕ => (n : ℝ) * ‖x‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖x‖) (by simpa using hx)
  refine Summable.of_norm_bounded (h.mul_left M) (fun n => ?_)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM n)
    (Nat.cast_nonneg n)) (pow_nonneg (norm_nonneg x) n)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

private noncomputable def rowEntry (p : ℕ) (r t : ℝ) (j k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) * (Nat.choose k (p * j) : ℝ) * r ^ (k - p * j) * t ^ k *
    (Nat.centralBinom j : ℝ) * (Nat.choose (p * j) j : ℝ)

private lemma row_zero (p : ℕ) (r t : ℝ) (j k : ℕ) (h : k < p * j) :
    rowEntry p r t j k = 0 := by
  simp [rowEntry, Nat.choose_eq_zero_of_lt h]

private lemma row_abs (p : ℕ) (r t : ℝ) (j k : ℕ) :
    ‖rowEntry p r t j k‖ = rowEntry p |r| |t| j k := by
  simp [rowEntry, norm_mul, norm_pow, Real.norm_eq_abs]

private lemma row_hasSum (p : ℕ) (r t : ℝ) (j : ℕ) (h : |4 * r * t| < 1) :
    HasSum (rowEntry p r t j)
      ((1 - 4 * r * t) ^ (-((1 : ℝ) / 2)) *
        ((Nat.centralBinom j : ℝ) * (Nat.choose (p * j) j : ℝ) *
          (Nat.centralBinom (p * j) : ℝ)) * (t / (1 - 4 * r * t)) ^ (p * j)) := by
  have hw : 0 < 1 - 4 * r * t := by linarith [(abs_lt.mp h).2]
  have hz : ∑ k ∈ Finset.range (p * j), rowEntry p r t j k = 0 :=
    Finset.sum_eq_zero fun k hk => row_zero p r t j k (Finset.mem_range.1 hk)
  have h₁ := ((hasSum_shifted_row (p * j) r t h).mul_right
    ((Nat.centralBinom j : ℝ) * (Nat.choose (p * j) j : ℝ))).congr_fun
      (g := fun n => rowEntry p r t j (n + p * j)) (fun n => by
        simp [rowEntry, Nat.add_comm n (p * j)]
        ring)
  have h₂ := h₁.sum_range_add
  rw [hz, zero_add] at h₂
  have e : (1 - 4 * r * t) ^ (-((1 : ℝ) / 2)) *
      (t / (1 - 4 * r * t)) ^ (p * j) =
        t ^ (p * j) * (1 - 4 * r * t) ^ (-((p * j : ℕ) + (1 / 2 : ℝ))) := by
    rw [div_pow]
    simp only [div_eq_mul_inv]
    rw [← Real.rpow_natCast (1 - 4 * r * t), ← Real.rpow_neg hw.le,
      mul_left_comm, ← Real.rpow_add hw]
    congr 1
    push_cast
    ring
  let z : ℝ := (Nat.centralBinom j : ℝ) * (Nat.choose (p * j) j : ℝ) *
    (Nat.centralBinom (p * j) : ℝ)
  have hh : HasSum (rowEntry p r t j)
      (z * (t ^ (p * j) * (1 - 4 * r * t) ^ (-((p * j : ℕ) + (1 / 2 : ℝ))))) := by
    simpa only [z, mul_assoc, mul_left_comm, mul_comm] using h₂
  rw [← e] at hh
  simpa only [z, mul_assoc, mul_left_comm, mul_comm] using hh

private lemma row_hasSum_scaled (p : ℕ) (r t C : ℝ) (hC : C ≠ 0) (j : ℕ)
    (h : |4 * r * t| < 1) :
    HasSum (rowEntry p r t j) ((1 - 4 * r * t) ^ (-((1 : ℝ) / 2)) *
      (lhsTerm p 0 1 C j * ((C * (t / (1 - 4 * r * t))) ^ p) ^ j)) := by
  convert row_hasSum p r t j h using 1
  simp only [lhsTerm, Nat.cast_mul, Nat.centralBinom, mul_zero, zero_mul, zero_add,
    mul_one, ← pow_mul, mul_pow]
  rw [Nat.mul_assoc]
  field_simp

private lemma local_exchange (p : ℕ) (hp : 1 ≤ p) (r t C : ℝ) (hC : C ≠ 0)
    (ha : ∃ M : ℝ, ∀ n, ‖lhsTerm p 0 1 C n‖ ≤ M)
    (h : |4 * r * t| < 1) (hx : ‖(C * (|t| / (1 - 4 * |r| * |t|))) ^ p‖ < 1) :
    (∑' k, cc p r k * t ^ k) = (1 - 4 * r * t) ^ (-((1 : ℝ) / 2)) *
      F p C ((C * (t / (1 - 4 * r * t))) ^ p) := by
  have h' : |(4 * |r| * |t|)| < 1 := by
    simpa [abs_mul, abs_abs] using h
  have habs : Summable (fun z : ℕ × ℕ => rowEntry p |r| |t| z.1 z.2) := by
    apply (summable_prod_of_nonneg (fun z => by
      rw [← row_abs]; exact norm_nonneg _)).2
    refine ⟨fun j => (row_hasSum_scaled p |r| |t| C hC j h').summable, ?_⟩
    refine ((radial_hasSum _ ha hx).summable.mul_left ((1 - 4 * |r| * |t|) ^ (-((1 : ℝ) / 2)))).congr (fun j => ?_)
    exact (row_hasSum_scaled p |r| |t| C hC j h').tsum_eq.symm
  have hsum : Summable (Function.uncurry (rowEntry p r t)) := by
    refine Summable.of_norm_bounded habs (fun z => ?_)
    exact (row_abs p r t z.1 z.2).le
  have hk (k : ℕ) : (∑' j, rowEntry p r t j k) = cc p r k * t ^ k := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj => ?_)]
    · simp only [cc, Finset.mul_sum, Finset.sum_mul, rowEntry, Nat.centralBinom, Nat.cast_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · apply row_zero
      have hj' : k < j := by simpa using hj
      exact hj'.trans_le (by simpa using Nat.mul_le_mul_right j hp)
  simp_rw [← hk]
  rw [hsum.tsum_comm]
  simp_rw [(row_hasSum_scaled p r t C hC _ h).tsum_eq]
  rw [tsum_mul_left]
  rfl

private lemma affine_W (C r s : ℝ) (h : C + 4 * r ≠ 0) :
    W C r s = 1 - 4 * r * (s / (C + 4 * r)) := by
  unfold W
  field_simp
  ring

private lemma scaled_sig (p : ℕ) (C r s : ℝ) (h : C + 4 * r ≠ 0) :
    sig p C r s = (C * ((s / (C + 4 * r)) / W C r s)) ^ p := by
  unfold sig W
  rw [div_div_div_cancel_right₀ h]
  ring

private lemma unweighted_identity (p : ℕ) (hp : 1 ≤ p) (C r : ℝ)
    (hC : 0 < C * (C + 4 * r))
    (ha : ∃ M : ℝ, ∀ n, ‖lhsTerm p 0 1 C n‖ ≤ M)
    (hb : ∃ M : ℝ, ∀ n, ‖cc p r n / (C + 4 * r) ^ n‖ ≤ M) :
    Set.EqOn
      (fun s : ℝ => ∑' k, (cc p r k / (C + 4 * r) ^ k) * s ^ k)
      (fun s : ℝ => W C r s ^ (-((1 : ℝ) / 2)) * F p C (sig p C r s))
      (Set.Ico 0 1) := by
  have hc : C ≠ 0 := left_ne_zero_of_mul hC.ne'
  have hd : C + 4 * r ≠ 0 := right_ne_zero_of_mul hC.ne'
  have hLa := radial_hasSeries (fun k => cc p r k / (C + 4 * r) ^ k) hb
  have hFa := radial_hasSeries (lhsTerm p 0 1 C) ha
  have hW : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < W C r s := by
    intro s hs
    have h := denom_ne C r s hC ⟨hs.1, hs.2.le⟩
    have e : W C r s = (C * (C + 4 * r * (1 - s))) / (C * (C + 4 * r)) := by
      unfold W
      field_simp
    rw [e]
    exact div_pos h hC
  have hsig : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖sig p C r s‖ < 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      have hp0 : p ≠ 0 := by omega
      simp [sig, hp0]
    · have hbase := base_facts C r s hC ⟨h, hs.2⟩
      rw [sig, norm_pow, Real.norm_eq_abs, abs_of_pos hbase.1]
      exact pow_lt_one₀ hbase.1.le hbase.2.1 (by omega)
  have hA : AnalyticOnNhd ℝ (fun s : ℝ => ∑' k, (cc p r k / (C + 4 * r) ^ k) * s ^ k)
      (Set.Ico 0 1) := by
    intro s hs
    apply hLa.analyticAt_of_mem
    apply in_radial_ball
    simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hB : AnalyticOnNhd ℝ (fun s : ℝ => W C r s ^ (-((1 : ℝ) / 2)) *
      F p C (sig p C r s)) (Set.Ico 0 1) := by
    intro s hs
    have hw : AnalyticAt ℝ (W C r) s := by
      unfold W
      fun_prop
    have hw₁ : AnalyticAt ℝ (fun z : ℝ => Real.exp (Real.log (W C r z) * (-((1 : ℝ) / 2)))) s :=
      analyticAt_rexp.comp (((analyticAt_log (hW s hs)).comp hw).mul analyticAt_const)
    have hw₂ : AnalyticAt ℝ (fun z : ℝ => W C r z ^ (-((1 : ℝ) / 2))) s := by
      apply hw₁.congr
      filter_upwards [hw.continuousAt.eventually (lt_mem_nhds (hW s hs))] with z hz
      exact (Real.rpow_def_of_pos hz _).symm
    have hs₁ : AnalyticAt ℝ (sig p C r) s := by
      have hd' : C + 4 * r * (1 - s) ≠ 0 := right_ne_zero_of_mul
        (denom_ne C r s hC ⟨hs.1, hs.2.le⟩).ne'
      unfold sig
      fun_prop (disch := assumption)
    exact hw₂.mul ((hFa.analyticAt_of_mem (in_radial_ball (hsig s hs))).comp hs₁)
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_Ico _ _).isPreconnected
    (by simp : (0 : ℝ) ∈ Set.Ico 0 1) ?_
  have hc₁ : ContinuousAt (fun s : ℝ => |4 * r * (s / (C + 4 * r))|) 0 := by fun_prop
  have hc₂ : ContinuousAt (fun s : ℝ =>
      ‖(C * (|s / (C + 4 * r)| / (1 - 4 * |r| * |s / (C + 4 * r)|))) ^ p‖) 0 := by
    fun_prop (disch := simp)
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, |4 * r * (s / (C + 4 * r))| < 1 :=
    hc₁.eventually (gt_mem_nhds (show |4 * r * ((0 : ℝ) / (C + 4 * r))| < 1 by simp))
  have h₂ : ∀ᶠ s : ℝ in 𝓝 0,
      ‖(C * (|s / (C + 4 * r)| / (1 - 4 * |r| * |s / (C + 4 * r)|))) ^ p‖ < 1 :=
    hc₂.eventually (gt_mem_nhds (show ‖(C * (|(0 : ℝ) / (C + 4 * r)| /
      (1 - 4 * |r| * |(0 : ℝ) / (C + 4 * r)|))) ^ p‖ < 1 by
        simp [show p ≠ 0 by omega]))
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  rw [scaled_sig p C r s hd, affine_W C r s hd]
  convert local_exchange p hp r (s / (C + 4 * r)) C hc ha hs₁ hs₂ using 1
  apply tsum_congr
  intro k
  rw [div_pow]
  ring

private lemma scaled_radial_deriv (a : ℕ → ℝ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    {x : ℝ} (hx : ‖x‖ < 1) (hx₀ : x ≠ 0) :
    HasDerivAt (fun y : ℝ => ∑' n, a n * y ^ n)
      ((∑' n : ℕ, (n : ℝ) * a n * x ^ n) / x) x := by
  convert radial_deriv a ha hx using 1
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

private lemma radial_change_deriv (p : ℕ) (C r s : ℝ)
    (hd : C + 4 * r ≠ 0) (hw : 0 < W C r s) (hs : s ≠ 0) :
    HasDerivAt (sig p C r) ((p : ℝ) * sig p C r s / (s * W C r s)) s ∧
      HasDerivAt (fun z : ℝ => W C r z ^ (-((1 : ℝ) / 2)))
        (W C r s ^ (-((3 : ℝ) / 2)) * (2 * r / (C + 4 * r))) s := by
  have hW : HasDerivAt (W C r) (-(4 * r / (C + 4 * r))) s := by
    rw [show W C r = (fun z : ℝ => 1 - 4 * r * (z / (C + 4 * r))) from
      funext (fun z => affine_W C r z hd)]
    have hh := (hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_id s).div_const (C + 4 * r)).const_mul (4 * r))
    refine hh.congr_deriv ?_
    ring
  constructor
  · have hb := ((hasDerivAt_id s).div_const (C + 4 * r)).div hW hw.ne'
    have hv := (hb.const_mul C).pow p
    have heq : sig p C r = (fun z : ℝ => (C * (z / (C + 4 * r) / W C r z)) ^ p) :=
      funext (fun z => scaled_sig p C r z hd)
    rw [heq]
    refine hv.congr_deriv ?_
    change (p : ℝ) * (C * (s / (C + 4 * r) / W C r s)) ^ (p - 1) *
          (C * ((1 / (C + 4 * r) * W C r s - s / (C + 4 * r) *
            -(4 * r / (C + 4 * r))) / W C r s ^ 2)) =
        (p : ℝ) * (C * (s / (C + 4 * r) / W C r s)) ^ p / (s * W C r s)
    cases p with
    | zero => simp
    | succ p =>
        simp only [Nat.succ_sub_one, pow_succ]
        have he : W C r s + s * (4 * r / (C + 4 * r)) = 1 := by
          rw [affine_W C r s hd]
          ring
        have he' : 1 / (C + 4 * r) * W C r s -
            s / (C + 4 * r) * -(4 * r / (C + 4 * r)) = 1 / (C + 4 * r) := by
          linear_combination he / (C + 4 * r)
        rw [he']
        field_simp
  · have he := hW.rpow_const (p := -((1 : ℝ) / 2)) (Or.inl hw.ne')
    rw [show -((1 : ℝ) / 2) - 1 = -((3 : ℝ) / 2) by ring] at he
    refine he.congr_deriv ?_
    ring

lemma gen_G (p : ℕ) (hp : 1 ≤ p) (A B C r : ℝ) (hC : 0 < C * (C + 4 * r)) (L R : ℝ)
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p A B C k) atTop (𝓝 L))
    (hR : Tendsto (fun n => ∑ k ∈ Finset.range n, rhsTerm p A B C r k) atTop (𝓝 R))
    (hAB : ¬ (A = 0 ∧ B = 0)) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k => lhsTerm p 0 1 C k * sig p C r s ^ k) ∧
    Summable (fun k : ℕ => (k : ℝ) * lhsTerm p 0 1 C k * sig p C r s ^ k) ∧
    HasSum (fun k => cc p r k * (s / (C + 4 * r)) ^ k)
      (W C r s ^ (-((1 : ℝ) / 2)) * F p C (sig p C r s)) ∧
    HasSum (fun k : ℕ => (k : ℝ) * cc p r k * (s / (C + 4 * r)) ^ k)
      (W C r s ^ (-((3 : ℝ) / 2)) * (2 * r * (s / (C + 4 * r)) * F p C (sig p C r s) +
        p * Gd p C (sig p C r s))) := by
  have hc : C ≠ 0 := left_ne_zero_of_mul hC.ne'
  have hd : C + 4 * r ≠ 0 := right_ne_zero_of_mul hC.ne'
  let a := lhsTerm p 0 1 C
  let b : ℕ → ℝ := fun k => cc p r k / (C + 4 * r) ^ k
  let B' : ℝ := B - (2 * A - 4 * B) / C * r
  have ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M := by
    refine coeff_bound_of_affine a (p * A) B L ?_ ?_
    · by_cases hA : A = 0
      · exact Or.inr fun hB => hAB ⟨hA, hB⟩
      · exact Or.inl (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hA)
    · refine hL.congr (fun n => ?_)
      apply Finset.sum_congr rfl
      intro k _
      simp only [a, lhsTerm]
      ring
  have hb : ∃ M : ℝ, ∀ k, ‖b k‖ ≤ M := by
    refine coeff_bound_of_affine b A B' R ?_ ?_
    · by_cases hA : A = 0
      · have hB : B ≠ 0 := fun hb => hAB ⟨hA, hb⟩
        right
        have e : B' = B * (C + 4 * r) / C := by
          simp only [B', hA]
          field_simp
          ring
        rw [e]
        exact div_ne_zero (mul_ne_zero hB hd) hc
      · exact Or.inl hA
    · refine hR.congr (fun n => ?_)
      apply Finset.sum_congr rfl
      intro k _
      simp only [b, B', cc, rhsTerm]
      ring
  have hi := unweighted_identity p hp C r hC ha hb
  have hs₀ : s ≠ 0 := hs.1.ne'
  have hsn : ‖s‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hs.1] using hs.2
  have hbase := base_facts C r s hC hs
  have hx₀ : 0 < sig p C r s := pow_pos hbase.1 _
  have hx : ‖sig p C r s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx₀]
    exact pow_lt_one₀ hbase.1.le hbase.2.1 (by omega)
  have hw : 0 < W C r s := by
    rw [← hbase.2.2]
    exact div_pos (sub_pos.2 hs.2) (sub_pos.2 hbase.2.1)
  have hef : (fun z : ℝ => ∑' k, b k * z ^ k) =ᶠ[𝓝 s]
      (fun z : ℝ => W C r z ^ (-((1 : ℝ) / 2)) * F p C (sig p C r z)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
    exact hi ⟨hz.1.le, hz.2⟩
  have hD := scaled_radial_deriv b hb hsn hs₀
  have ⟨hsigD, hwD⟩ := radial_change_deriv p C r s hd hw hs₀
  have hFD : HasDerivAt (F p C) (Gd p C (sig p C r s) / sig p C r s) (sig p C r s) :=
    scaled_radial_deriv a ha hx hx₀.ne'
  have hDS := hwD.mul (hFD.comp s hsigD)
  have hEq := (hDS.congr_of_eventuallyEq hef).unique hD
  refine ⟨(radial_hasSum a ha hx).summable, radial_weighted a ha hx, ?_, ?_⟩
  · have h := radial_hasSum b hb hsn
    have heq : (∑' k, b k * s ^ k) =
        W C r s ^ (-((1 : ℝ) / 2)) * F p C (sig p C r s) := hi ⟨hs.1.le, hs.2⟩
    rw [heq] at h
    refine h.congr_fun (fun k => ?_)
    rw [div_pow]
    simp only [b]
    ring
  · have hE : (∑' k : ℕ, (k : ℝ) * b k * s ^ k) =
        W C r s ^ (-((3 : ℝ) / 2)) * (2 * r * (s / (C + 4 * r)) *
          F p C (sig p C r s) + p * Gd p C (sig p C r s)) := by
      have he : W C r s ^ (-((1 : ℝ) / 2)) =
          W C r s ^ (-((3 : ℝ) / 2)) * W C r s := by
        rw [← Real.rpow_add_one hw.ne']
        norm_num
      simp only [Function.comp_apply, he] at hEq
      calc
        _ = ((∑' k : ℕ, (k : ℝ) * b k * s ^ k) / s) * s := by field_simp
        _ = _ := by
          rw [← hEq]
          field_simp
    have h := (radial_weighted b hb hsn).hasSum
    rw [hE] at h
    refine h.congr_fun (fun k => ?_)
    rw [div_pow]
    simp only [b]
    ring

lemma gen_identity (p : ℕ) (hp : 1 ≤ p) (A B C r : ℝ) (hC : 0 < C * (C + 4 * r)) (L R : ℝ)
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p A B C k) atTop (𝓝 L))
    (hR : Tendsto (fun n => ∑ k ∈ Finset.range n, rhsTerm p A B C r k) atTop (𝓝 R))
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' k, rhsTerm p A B C r k * s ^ k =
      W C r s ^ (-((3 : ℝ) / 2)) *
        (∑' k, lhsTerm p A B C k * sig p C r s ^ k + E A B C r s * F p C (sig p C r s)) := by
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := hAB
    simp [rhsTerm, lhsTerm, E]
  have hC4 : C + 4 * r ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  obtain ⟨hF, hG, h0, h1⟩ := gen_G p hp A B C r hC L R hL hR hAB s hs
  set t := s / (C + 4 * r)
  set B' := B - (2 * A - 4 * B) / C * r
  have hr : ∀ k, rhsTerm p A B C r k * s ^ k =
      A * ((k : ℝ) * cc p r k * t ^ k) + B' * (cc p r k * t ^ k) := by
    intro k; simp only [rhsTerm, cc, t, B', div_pow]; field_simp; ring
  have hl : ∀ k, lhsTerm p A B C k * sig p C r s ^ k =
      p * A * ((k : ℝ) * lhsTerm p 0 1 C k * sig p C r s ^ k) +
        B * (lhsTerm p 0 1 C k * sig p C r s ^ k) := by
    intro k; simp only [lhsTerm]; ring
  rw [funext hr, ((h1.mul_left A).add (h0.mul_left B')).tsum_eq, funext hl,
    ((hG.hasSum.mul_left (p * A)).add (hF.hasSum.mul_left B)).tsum_eq]
  have hWpos : 0 < W C r s := by
    have h := denom_ne C r s hC ⟨hs.1.le, hs.2.le⟩
    have : W C r s = C * (C + 4 * r * (1 - s)) / (C * (C + 4 * r)) := by
      have hC0 : C ≠ 0 := by rintro h; rw [h] at hC; simp at hC
      simp only [W]; field_simp
    rw [this]; exact div_pos h hC
  have hw : W C r s ^ (-((1 : ℝ) / 2)) = W C r s ^ (-((3 : ℝ) / 2)) * W C r s := by
    rw [← Real.rpow_add_one hWpos.ne']; norm_num
  rw [hw]
  simp only [E, F, Gd]
  ring

/-- PROVED (classical Abel-type little-o): if the LHS series converges at x = 1 and
(A, B) is not (0, 0), then (1 - x) F x tends to 0 as x tends to 1 from below. Proof sketch: if A is
nonzero, convergence makes lhsTerm k bounded, so |a k / C^(pk)| is at most M/(k+1) and |F x| is at
most M log(1/(1-x))/x for 0 < x < 1 (absolutely convergent there); if A = 0 and B is nonzero, F
itself converges at 1 (the LHS is B F termwise), so F is bounded near 1 by Abel's theorem. -/
lemma abel_little_o (p : ℕ) (hp : 1 ≤ p) (A B C : ℝ) (_hC : C ≠ 0) (hAB : ¬ (A = 0 ∧ B = 0)) (L : ℝ)
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p A B C k) atTop (𝓝 L)) :
    Tendsto (fun x => (1 - x) * F p C x) (𝓝[<] 1) (𝓝 0) := by
  have hc : ∀ k, lhsTerm p A B C k = lhsTerm p 0 1 C k * (p * A * k + B) := by
    intro k; simp only [lhsTerm]; ring
  have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun h => hAB ⟨hA, h⟩
    subst hA
    have hL' : Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p 0 1 C k) atTop (𝓝 (L / B)) := by
      refine (hL.div_const B).congr (fun n => ?_)
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hc]; field_simp; ring
    have hF := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL'
    simpa [F] using h1.mul hF
  have hterm : Tendsto (fun k => lhsTerm p A B C k) atTop (𝓝 0) := by
    have := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    simpa [Function.comp, Finset.sum_range_succ] using this
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpA : (p : ℝ) * A ≠ 0 := mul_ne_zero hp0 hA
  have hratio : Tendsto (fun k : ℕ => (k : ℝ) / (p * A * k + B)) atTop (𝓝 (1 / (p * A))) := by
    have := (tendsto_natCast_div_add_atTop (B / (p * A))).const_mul (1 / (p * A))
    rw [mul_one] at this
    refine this.congr (fun k => ?_)
    have e : (k : ℝ) + B / (p * A) = (p * A * k + B) / (p * A) := by field_simp
    rw [e, div_div_eq_mul_div, ← mul_div_assoc]
    congr 1
    field_simp
  have hck : Tendsto (fun k : ℕ => lhsTerm p 0 1 C k * (k : ℝ)) atTop (𝓝 0) := by
    have := hterm.mul hratio; rw [zero_mul] at this
    refine this.congr' ?_
    have hev : ∀ᶠ k : ℕ in atTop, (p : ℝ) * A * k + B ≠ 0 := by
      by_cases hex : ∃ k0 : ℕ, (p : ℝ) * A * k0 + B = 0
      · obtain ⟨k0, hk0⟩ := hex
        filter_upwards [eventually_ne_atTop k0] with k hk
        intro hk'
        apply hk
        have : (p : ℝ) * A * k = p * A * k0 := by linarith
        exact_mod_cast mul_left_cancel₀ hpA this
      · push Not at hex
        exact Eventually.of_forall hex
    filter_upwards [hev] with k hk
    rw [hc]; field_simp
  obtain ⟨M1, hM1⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto _ hck)
  set M := max |lhsTerm p 0 1 C 0| (2 * M1)
  have hM : ∀ k : ℕ, |lhsTerm p 0 1 C k| * ((k : ℝ) + 1) ≤ M := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [M]
    · have := hM1 _ ⟨k, rfl⟩
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast] at this
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : |lhsTerm p 0 1 C k| * ((k : ℝ) + 1) ≤ 2 * (|lhsTerm p 0 1 C k| * k) := by
        nlinarith [abs_nonneg (lhsTerm p 0 1 C k)]
      exact le_trans (by linarith) (le_max_right _ _)
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hbound : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ‖(1 - x) * F p C x‖ ≤ 2 * M * (-((1 - x) * Real.log (1 - x))) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have habs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx.2
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const x
    have hs' : HasSum (fun n : ℕ => x ^ n / (n + 1)) (-Real.log (1 - x) / x) := by
      refine hs.congr_fun (fun n => ?_)
      field_simp; ring
    have hbk : ∀ k : ℕ, ‖lhsTerm p 0 1 C k * x ^ k‖ ≤ M * (x ^ k / (k + 1)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 k)]
      have := hM k
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hxk := pow_pos hx0 k
      nlinarith
    have hsum : Summable (fun k => lhsTerm p 0 1 C k * x ^ k) :=
      Summable.of_norm_bounded (hs'.summable.mul_left M) hbk
    have hF : ‖F p C x‖ ≤ M * (-Real.log (1 - x) / x) := by
      unfold F
      calc ‖∑' k, lhsTerm p 0 1 C k * x ^ k‖ ≤ ∑' k, ‖lhsTerm p 0 1 C k * x ^ k‖ :=
            norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' k : ℕ, M * (x ^ k / ((k : ℝ) + 1)) :=
            hsum.norm.tsum_le_tsum hbk (hs'.summable.mul_left M)
        _ = M * (-Real.log (1 - x) / x) := by rw [tsum_mul_left, hs'.tsum_eq]
    have hlog : 0 ≤ -Real.log (1 - x) := by
      have := Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1] : 1 - x ≤ 1)
      linarith
    have h2 : -Real.log (1 - x) / x ≤ 2 * -Real.log (1 - x) := by
      rw [div_le_iff₀ hx0]; nlinarith [hx.1]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hx.2] : (0 : ℝ) < 1 - x)]
    calc (1 - x) * ‖F p C x‖ ≤ (1 - x) * (M * (2 * -Real.log (1 - x))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hx.2])
          exact hF.trans (mul_le_mul_of_nonneg_left h2 hM0)
      _ = 2 * M * (-((1 - x) * Real.log (1 - x))) := by ring
  have hlim : Tendsto (fun x : ℝ => 2 * M * (-((1 - x) * Real.log (1 - x)))) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => 2 * M * (-((1 - x) * Real.log (1 - x))) :=
      continuous_const.mul ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg)
    have := hc.tendsto 1
    simp only [sub_self, zero_mul, neg_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
  exact hbound x hx

lemma W_tendsto (C r : ℝ) (hC : 0 < C * (C + 4 * r)) :
    Tendsto (fun s => W C r s ^ (-((3 : ℝ) / 2))) (𝓝[<] 1) (𝓝 (((C + 4 * r) / C) ^ ((3 : ℝ) / 2))) := by
  have hC4 : C + 4 * r ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  have hC0 : C ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  have hW1 : W C r 1 = C / (C + 4 * r) := by simp [W]
  have hpos : 0 < C / (C + 4 * r) := by
    have : C / (C + 4 * r) = C * (C + 4 * r) / (C + 4 * r) ^ 2 := by field_simp
    rw [this]; positivity
  have hcont : ContinuousAt (fun s => W C r s ^ (-((3 : ℝ) / 2))) 1 := by
    apply ContinuousAt.rpow_const
    · unfold W; fun_prop
    · left; rw [hW1]; exact hpos.ne'
  have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  convert this using 2
  rw [hW1, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]

lemma sig_tendsto (p : ℕ) (hp : 1 ≤ p) (C r : ℝ) (hC : 0 < C * (C + 4 * r)) :
    Tendsto (sig p C r) (𝓝[<] 1) (𝓝[<] 1) := by
  have hC0 : C ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : sig p C r 1 = 1 := by simp [sig, hC0]
    have hcont : ContinuousAt (sig p C r) 1 := by
      unfold sig
      apply ContinuousAt.pow
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using hC0
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [h1] at this
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    obtain ⟨hb0, hb1, -⟩ := base_facts C r s hC hs
    show sig p C r s < 1
    exact pow_lt_one₀ hb0.le hb1 (by omega)

lemma boundary_term (p : ℕ) (hp : 1 ≤ p) (A B C r : ℝ) (hC : 0 < C * (C + 4 * r)) (L : ℝ)
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p A B C k) atTop (𝓝 L)) :
    Tendsto (fun s => E A B C r s * F p C (sig p C r s)) (𝓝[<] 1) (𝓝 0) := by
  have hC4 : C + 4 * r ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  have hC0 : C ≠ 0 := by rintro h; rw [h] at hC; simp at hC
  set e0 := -(2 * A * r - 4 * B * r + 4 * ((2 * A - 4 * B) / C) * r ^ 2) / (C + 4 * r)
  have hE : ∀ s, E A B C r s = (1 - s) * e0 := by
    intro s
    have hD : (2 * A - 4 * B) / C * C = 2 * A - 4 * B := div_mul_cancel₀ _ hC0
    have hy : 1 / (C + 4 * r) * (C + 4 * r) = 1 := one_div_mul_cancel hC4
    simp only [E, W, e0]
    rw [div_eq_mul_one_div s, div_eq_mul_one_div (C + 4 * r * (1 - s)), div_eq_mul_one_div (-_)]
    linear_combination B * hy - 1 / (C + 4 * r) * r * hD
  have hw : 0 < C / (C + 4 * r) := by
    have : C / (C + 4 * r) = C * (C + 4 * r) / (C + 4 * r) ^ 2 := by field_simp
    rw [this]; positivity
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := hAB
    simp [E]
  have hlo := (abel_little_o p hp A B C hC0 hAB L hL).comp (sig_tendsto p hp C r hC)
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ))
      (norm ∘ fun s => e0 * ((1 - s) / (1 - sig p C r s))) := by
    refine ⟨|e0| * (1 + C / (C + 4 * r)), ?_⟩
    simp only [eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    obtain ⟨hb0, hb1, hW⟩ := base_facts C r s hC hs
    set b := s * C / (C + 4 * r * (1 - s))
    have hbp : b ^ p ≤ b := pow_le_of_le_one hb0.le hb1.le (by omega)
    have h1 : 0 < 1 - b := by linarith
    have hq0 : 0 ≤ (1 - s) / (1 - b ^ p) := div_nonneg (sub_pos.2 hs.2).le (by linarith)
    have hq1 : (1 - s) / (1 - b ^ p) ≤ (1 - s) / (1 - b) :=
      div_le_div_of_nonneg_left (sub_pos.2 hs.2).le h1 (by linarith)
    have hWle : W C r s ≤ 1 + C / (C + 4 * r) := by
      have : W C r s = s * (C / (C + 4 * r)) + (1 - s) := by
        simp only [W]; field_simp; ring
      rw [this]; nlinarith [hs.1, hs.2]
    show ‖e0 * ((1 - s) / (1 - b ^ p))‖ ≤ |e0| * (1 + C / (C + 4 * r))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have := hlo.zero_mul_isBoundedUnder_le hbd
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  obtain ⟨hb0, hb1, -⟩ := base_facts C r s hC hs
  have h1 : 1 - sig p C r s ≠ 0 :=
    (sub_pos.2 (pow_lt_one₀ hb0.le hb1 (by omega))).ne'
  simp only [Function.comp, hE]
  field_simp

end OMA.P_mo_338826

open Filter Topology OMA.P_mo_338826 in
theorem OMA.solution : type_of% @OMA.S_mo_338826.main := by
  intro p hp A B C r hC L R hL hR
  have h1 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hR
  have h2 := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL).comp (sig_tendsto p hp C r hC)
  have h3 := (W_tendsto C r hC).mul (h2.add (boundary_term p hp A B C r hC L hL))
  have h4 : Tendsto (fun s => ∑' k, OMA.S_mo_338826.rhsTerm p A B C r k * s ^ k) (𝓝[<] 1)
      (𝓝 (((C + 4 * r) / C) ^ ((3 : ℝ) / 2) * (L + 0))) := by
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    rw [gen_identity p hp A B C r hC L R hL hR s hs]
    rfl
  have := tendsto_nhds_unique h1 h4
  rw [this]; ring
