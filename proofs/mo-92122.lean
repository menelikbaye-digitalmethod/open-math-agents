import OMAStatements.S_mo_92122

namespace OMA.S_mo_92122.Proof

open OMA.S_mo_92122

private lemma rf_zero (a : ℝ) : rf a 0 = 1 := by
  simp [rf]

private lemma rf_one (a : ℝ) : rf a 1 = a := by
  simp [rf]

private lemma rf_succ (a : ℝ) (k : ℕ) : rf a (k + 1) = rf a k * (a + (k : ℝ)) := by
  simp [rf, Finset.prod_range_succ]

private lemma rf_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rf a k := by
  induction k with
  | zero => simp [rf_zero]
  | succ k ih =>
    rw [rf_succ]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private noncomputable def termT (a c μ : ℝ) (m k : ℕ) : ℝ :=
  rf a k * rf (a + μ) (m - k) / (rf c k * rf (c + μ) (m - k)) * (m.choose k : ℝ)

private noncomputable def sumS (a c μ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), termT a c μ m k * ((m : ℝ) - 2 * (k : ℝ) + μ)

private lemma termT_nonneg {a c μ : ℝ} (ha : 0 < a) (hc : 0 < c) (hμ : 0 ≤ μ) (m k : ℕ) :
    0 ≤ termT a c μ m k := by
  unfold termT
  have h1 : 0 < rf a k := rf_pos ha k
  have h2 : 0 < rf (a + μ) (m - k) := rf_pos (by linarith) (m - k)
  have h3 : 0 < rf c k := rf_pos hc k
  have h4 : 0 < rf (c + μ) (m - k) := rf_pos (by linarith) (m - k)
  positivity

private lemma succ_mul_choose (m k : ℕ) (hk : k ≤ m) :
    (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
  exact Nat.add_one_mul_choose_eq m k

private lemma shift_right {a c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (m k : ℕ) (hk : k ≤ m) :
    termT a c μ (m + 1) k * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) * (c + μ + ((m - k : ℕ) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (a + μ + ((m - k : ℕ) : ℝ)) * termT a c μ m k := by
  unfold termT
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  have hcho : ((m + 1).choose k : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    have hnat : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
      have hsym1 : m.choose k = m.choose (m - k) := (Nat.choose_symm hk).symm
      have hsym2 : (m + 1).choose k = (m + 1).choose (m + 1 - k) :=
        (Nat.choose_symm (by omega)).symm
      rw [hsym1, hsym2, hsub]
      exact (succ_mul_choose m (m - k) (Nat.sub_le m k)).symm
    have hcast : ((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at hcast
    exact hcast
  rw [hsub, rf_succ (a + μ) (m - k), rf_succ (c + μ) (m - k)]
  have hne1 : rf c k ≠ 0 := ne_of_gt (rf_pos hc k)
  have hne2 : rf (c + μ) (m - k) ≠ 0 := ne_of_gt (rf_pos (by linarith) (m - k))
  have hne3 : c + μ + ((m - k : ℕ) : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (m - k)]
  field_simp [hne1, hne2, hne3]
  have hmul : (((m + 1).choose k : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ))) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := hcho
  linear_combination
    (rf a k * rf (a + μ) (m - k) * (a + μ + ((m - k : ℕ) : ℝ))) * hmul

private lemma shift_left {a c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (m k : ℕ) (hk : k ≤ m) :
    termT a c μ (m + 1) (k + 1) * ((k + 1 : ℕ) : ℝ) * (c + (k : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (a + (k : ℝ)) * termT a c μ m k := by
  unfold termT
  have hsub : m + 1 - (k + 1) = m - k := by omega
  have hcho : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    have hnat := succ_mul_choose m k hk
    exact_mod_cast hnat.symm
  rw [hsub, rf_succ a k, rf_succ c k]
  have hne1 : rf c k ≠ 0 := ne_of_gt (rf_pos hc k)
  have hne2 : rf (c + μ) (m - k) ≠ 0 := ne_of_gt (rf_pos (by linarith) (m - k))
  have hne3 : c + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hne1, hne2, hne3]
  linear_combination
    (rf a k * (a + (k : ℝ)) * rf (a + μ) (m - k)) * hcho

private lemma sumS_recurrence {a c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) + c - 1) * sumS a c μ (m + 1) =
      ((m + 1 : ℕ) : ℝ) * sumS a c μ m +
        μ * ∑ k ∈ Finset.range (m + 2), termT a c μ (m + 1) k * ((k : ℝ) + c - 1) := by
  have hsum_right :
      ∑ k ∈ Finset.range (m + 2),
        termT a c μ (m + 1) k * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) *
          (c + μ + (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1)) =
      ∑ k ∈ Finset.range (m + 1),
        ((m + 1 : ℕ) : ℝ) * (a + μ + ((m - k : ℕ) : ℝ)) * termT a c μ m k := by
    rw [Finset.sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1) = ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkle]
      push_cast
      ring
    rw [hcast]
    exact shift_right hc hμ m k hkle
  have hsum_left :
      ∑ k ∈ Finset.range (m + 2),
        termT a c μ (m + 1) k * (k : ℝ) * (c + (k : ℝ) - 1) =
      ∑ k ∈ Finset.range (m + 1),
        ((m + 1 : ℕ) : ℝ) * (a + (k : ℝ)) * termT a c μ m k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : c + ((k + 1 : ℕ) : ℝ) - 1 = c + (k : ℝ) := by push_cast; ring
    rw [hcast]
    exact shift_left hc hμ m k hkle
  have hdiff :
      ∑ k ∈ Finset.range (m + 2),
        (termT a c μ (m + 1) k * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) *
          (c + μ + (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1)) -
         termT a c μ (m + 1) k * (k : ℝ) * (c + (k : ℝ) - 1)) =
      ((m + 1 : ℕ) : ℝ) * sumS a c μ m := by
    rw [Finset.sum_sub_distrib, hsum_right, hsum_left, ← Finset.sum_sub_distrib, sumS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hkle]
    ring
  have hpoly :
      ∑ k ∈ Finset.range (m + 2),
        (termT a c μ (m + 1) k * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) *
          (c + μ + (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1)) -
         termT a c μ (m + 1) k * (k : ℝ) * (c + (k : ℝ) - 1)) =
      (((m + 1 : ℕ) : ℝ) + c - 1) * sumS a c μ (m + 1) -
        μ * ∑ k ∈ Finset.range (m + 2), termT a c μ (m + 1) k * ((k : ℝ) + c - 1) := by
    rw [sumS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

private lemma tail_sum_nonneg {a c μ : ℝ} (hc : 1 / 2 ≤ c) (hca : c ≤ a) (hμ : 0 ≤ μ) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (m + 2), termT a c μ (m + 1) k * ((k : ℝ) + c - 1) := by
  have hc_pos : 0 < c := by linarith
  have ha_pos : 0 < a := by linarith
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : 0 ≤ ∑ k ∈ Finset.range m,
      termT a c μ (m + 1) (k + 1 + 1) * (((k + 1 + 1 : ℕ) : ℝ) + c - 1) := by
    refine Finset.sum_nonneg fun k _ => ?_
    have ht := termT_nonneg ha_pos hc_pos hμ (m + 1) (k + 1 + 1)
    have hfac : (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) + c - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_nonneg ht hfac
  have hpair : 0 ≤ termT a c μ (m + 1) 1 * ((1 : ℕ) + c - 1) +
      termT a c μ (m + 1) 0 * ((0 : ℕ) + c - 1) := by
    unfold termT
    simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_one_right,
      rf_zero, rf_one, Nat.cast_one, Nat.cast_zero, one_mul, mul_one, zero_add]
    rw [rf_succ (a + μ) m, rf_succ (c + μ) m]
    have hnum_pos : 0 < rf (a + μ) m := rf_pos (by linarith) m
    have hden_pos : 0 < rf (c + μ) m * (c + μ + (m : ℝ)) :=
      mul_pos (rf_pos (by linarith) m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hden1_ne : rf (c + μ) m ≠ 0 := ne_of_gt (rf_pos (by linarith) m)
    have hden2_ne : c + μ + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hrew :
        a * rf (a + μ) m / (c * rf (c + μ) m) * ((m + 1 : ℕ) : ℝ) * (1 + c - 1) +
          rf (a + μ) m * (a + μ + (m : ℝ)) / (rf (c + μ) m * (c + μ + (m : ℝ))) * (c - 1) =
        rf (a + μ) m / (rf (c + μ) m * (c + μ + (m : ℝ))) *
          (((m + 1 : ℕ) : ℝ) * a * (c + μ + (m : ℝ)) + (c - 1) * (a + μ + (m : ℝ))) := by
      field_simp [hc_ne, hden1_ne, hden2_ne]
      ring
    rw [hrew]
    refine mul_nonneg (div_nonneg (le_of_lt hnum_pos) (le_of_lt hden_pos)) ?_
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcm : (0 : ℝ) ≤ c + μ + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : a * (c + μ + (m : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) * a * (c + μ + (m : ℝ)) := by
      have hmul : 0 ≤ a * (c + μ + (m : ℝ)) := mul_nonneg (le_of_lt ha_pos) hcm
      calc a * (c + μ + (m : ℝ))
          = 1 * (a * (c + μ + (m : ℝ))) := (one_mul _).symm
        _ ≤ ((m + 1 : ℕ) : ℝ) * (a * (c + μ + (m : ℝ))) := mul_le_mul_of_nonneg_right hm1 hmul
        _ = ((m + 1 : ℕ) : ℝ) * a * (c + μ + (m : ℝ)) := by ring
    have h2 : 0 ≤ a * (c + μ + (m : ℝ)) + (c - 1) * (a + μ + (m : ℝ)) := by
      have hid : a * (c + μ + (m : ℝ)) + (c - 1) * (a + μ + (m : ℝ)) =
          a * (2 * c - 1) + (μ + (m : ℝ)) * (a + c - 1) := by ring
      rw [hid]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    linarith
  linarith

private lemma main_proof : ∀ (m : ℕ) (a c μ : ℝ), 1 / 2 ≤ c → c ≤ a → 0 ≤ μ →
    0 ≤ ∑ k ∈ Finset.range (m + 1),
      rf a k * rf (a + μ) (m - k) / (rf c k * rf (c + μ) (m - k)) * (m.choose k : ℝ) *
        ((m : ℝ) - 2 * k + μ) := by
  intro m a c μ hc hca hμ
  change 0 ≤ sumS a c μ m
  have hc_pos : 0 < c := by linarith
  induction m with
  | zero =>
    simp [sumS, termT, rf_zero, hμ]
  | succ m ih =>
    have hrec := sumS_recurrence (a := a) hc_pos hμ m
    have htail := tail_sum_nonneg hc hca hμ m
    have hlhs_pos : 0 < ((m + 1 : ℕ) : ℝ) + c - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hprod_nonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) + c - 1) * sumS a c μ (m + 1) := by
      rw [hrec]
      have h1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * sumS a c μ m := mul_nonneg (by positivity) ih
      have h2 : 0 ≤ μ * ∑ k ∈ Finset.range (m + 2), termT a c μ (m + 1) k * ((k : ℝ) + c - 1) :=
        mul_nonneg hμ htail
      linarith
    exact nonneg_of_mul_nonneg_right hprod_nonneg hlhs_pos

end OMA.S_mo_92122.Proof

theorem OMA.solution : type_of% @OMA.S_mo_92122.main :=
  OMA.S_mo_92122.Proof.main_proof
