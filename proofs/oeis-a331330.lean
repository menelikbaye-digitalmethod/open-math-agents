import OMAStatements.S_oeis_a331330

-- Problem: oeis-a331330 (statement written in this run, statements/oeis-a331330.lean)
-- Credit: @julianibarz


namespace OMA.S_oeis_a331330

lemma compositions_spec (n : ℕ) (l : List ℕ) :
    l ∈ compositions n ↔ l.sum = n ∧ ∀ x ∈ l, 0 < x := by
  induction n generalizing l with
  | zero =>
      simp only [compositions, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hs, hp⟩
        cases l with
        | nil => rfl
        | cons k ks =>
            have : 0 < k := hp k (by simp)
            simp only [List.sum_cons] at hs
            omega
  | succ n ih =>
      simp only [compositions, Finset.mem_biUnion]
      constructor
      · rintro ⟨p, hp, hl⟩
        have hp' := (ih p).mp hp
        cases p with
        | nil =>
            simp only [Finset.mem_singleton] at hl
            subst l
            simp only [List.sum_nil] at hp'
            simp_all [Nat.add_comm]
        | cons k ks =>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl
            · simp_all [List.sum_cons]
              omega
            · simp_all [List.sum_cons]
              omega
      · rintro ⟨hs, hp⟩
        cases l with
        | nil => simp at hs
        | cons k ks =>
            have hk : 0 < k := hp k (by simp)
            by_cases hk1 : k = 1
            · subst k
              refine ⟨ks, (ih ks).mpr ?_, ?_⟩
              · simp only [List.sum_cons] at hs
                exact ⟨by omega, fun x hx => hp x (by simp [hx])⟩
              · cases ks <;> simp
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              refine ⟨j :: ks, (ih (j :: ks)).mpr ?_, ?_⟩
              · constructor
                · simp only [List.sum_cons] at hs ⊢
                  omega
                · simp only [List.mem_cons]
                  rintro x (rfl | hx)
                  · omega
                  · exact hp x (by simp [hx])
              · simp

lemma empty_mem_compositions_iff (n : ℕ) : [] ∈ compositions n ↔ n = 0 := by
  simp [compositions_spec, eq_comm]

lemma mem_compositions_cons (n k : ℕ) (ks : List ℕ) :
    k :: ks ∈ compositions n ↔ 0 < k ∧ k + ks.sum = n ∧ ∀ x ∈ ks, 0 < x := by
  simp only [compositions_spec, List.sum_cons, List.mem_cons]
  aesop

lemma uniqueFirstPart_cons (k : ℕ) (ks : List ℕ) :
    uniqueFirstPart (k :: ks) = true ↔ k ∉ ks := by
  simp [uniqueFirstPart]

def tails (k n : ℕ) : Finset (List ℕ) :=
  (compositions n).filter fun l => k ∉ l

def b (k n : ℕ) : ℕ := (tails k n).card

lemma mem_tails (k n : ℕ) (l : List ℕ) :
    l ∈ tails k n ↔ l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧ k ∉ l := by
  simp [tails, compositions_spec, and_assoc]

lemma tails_zero (k : ℕ) : tails k 0 = {[]} := by
  simp [tails, compositions]

lemma b_zero (k : ℕ) : b k 0 = 1 := by
  simp [b, tails_zero]

lemma tails_succ (k n : ℕ) :
    tails k (n + 1) = ((Finset.Icc 1 (n + 1)).erase k).biUnion
      (fun j => (tails k (n + 1 - j)).image (List.cons j)) := by
  ext l
  cases l with
  | nil => simp [mem_tails]
  | cons j js =>
      simp only [mem_tails, List.sum_cons, List.mem_cons, not_or,
        forall_eq_or_imp, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_image, List.cons.injEq, exists_and_left, exists_eq_left]
      constructor
      · rintro ⟨hs, ⟨hj, hp⟩, hkj, hk⟩
        refine ⟨j, ⟨Ne.symm hkj, hj, by omega⟩, js, ?_, rfl, rfl⟩
        exact ⟨by omega, hp, hk⟩
      · rintro ⟨i, ⟨hik, hi, hin⟩, p, ⟨hs, hp, hk⟩, rfl, rfl⟩
        exact ⟨by omega, ⟨hi, hp⟩, Ne.symm hik, hk⟩

lemma cons_image_disjoint (s t : Finset (List ℕ)) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (s.image (List.cons i)) (t.image (List.cons j)) := by
  apply Finset.disjoint_left.mpr
  intro l hi hj
  rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hj with ⟨q, hq, heq⟩
  exact hij (List.cons.inj heq).1.symm

lemma b_recurrence (k n : ℕ) :
    b k (n + 1) = ∑ j ∈ (Finset.Icc 1 (n + 1)).erase k, b k (n + 1 - j) := by
  unfold b
  rw [tails_succ, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    exact Finset.card_image_of_injective _ List.cons_injective
  · intro i hi j hj hij
    exact cons_image_disjoint _ _ hij

lemma good_compositions_partition (n : ℕ) :
    (compositions n).filter (fun l => uniqueFirstPart l) =
      (Finset.Icc 1 n).biUnion
        (fun k => (tails k (n - k)).image (List.cons k)) := by
  ext l
  cases l with
  | nil => simp [uniqueFirstPart]
  | cons k ks =>
      simp only [Finset.mem_filter, mem_compositions_cons, uniqueFirstPart_cons,
        Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        List.cons.injEq, exists_and_left, exists_eq_left, mem_tails]
      constructor
      · rintro ⟨⟨hk, hs, hp⟩, hu⟩
        exact ⟨k, ⟨hk, by omega⟩, ks, ⟨by omega, hp, hu⟩, rfl, rfl⟩
      · rintro ⟨j, ⟨hj, hjn⟩, p, ⟨hs, hp, hu⟩, rfl, rfl⟩
        exact ⟨⟨hj, by omega, hp⟩, hu⟩

lemma a_eq_sum_b (n : ℕ) :
    a n = ∑ k ∈ Finset.Icc 1 n, b k (n - k) := by
  unfold a
  rw [good_compositions_partition, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k hk
    exact Finset.card_image_of_injective _ List.cons_injective
  · intro i hi j hj hij
    exact cons_image_disjoint _ _ hij

lemma compositions_card (n : ℕ) : (compositions n).card = 2 ^ (n - 1) := by
  have heq : compositions n =
      (Finset.univ : Finset (Composition n)).image Composition.blocks := by
    ext l
    simp only [compositions_spec, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hp⟩
      exact ⟨⟨l, fun hx => hp _ hx, hs⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.blocks_sum, fun _ hx => c.blocks_pos hx⟩
  rw [heq, Finset.card_image_of_injective, Finset.card_univ, composition_card]
  intro c d h
  exact Composition.ext h

lemma a_le_pow (n : ℕ) : a n ≤ 2 ^ (n - 1) := by
  rw [← compositions_card]
  exact Finset.card_filter_le _ _

lemma a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  apply Finset.card_pos.mpr
  refine ⟨[n], Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · simp [compositions_spec, hn]
  · simp [uniqueFirstPart]

lemma sum_zero_of_positive (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) :
    l.sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons x xs =>
      have hx := hp x (by simp)
      simp only [List.sum_cons, List.cons_ne_self, reduceCtorEq, iff_false]
      omega

lemma composition_contains_total {k : ℕ} {l : List ℕ}
    (hl : l ∈ compositions k) (hk : k ∈ l) : l = [k] := by
  obtain ⟨hs, hp⟩ := (compositions_spec k l).mp hl
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hk
  have hsum : p.sum + (k + q.sum) = k := by simpa using hs
  have hp0 : p.sum = 0 := by omega
  have hq0 : q.sum = 0 := by omega
  have hp' : ∀ x ∈ p, 0 < x := by
    intro x hx
    exact hp x (by simp [hx])
  have hq' : ∀ x ∈ q, 0 < x := by
    intro x hx
    exact hp x (by simp [hx])
  rw [(sum_zero_of_positive p hp').mp hp0,
    (sum_zero_of_positive q hq').mp hq0]
  rfl

lemma tails_self (k : ℕ) (hk : 0 < k) :
    tails k k = (compositions k).erase [k] := by
  ext l
  simp only [tails, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨fun heq => hn (by simp [heq]), hl⟩
  · rintro ⟨hne, hl⟩
    exact ⟨hl, fun hmem => hne (composition_contains_total hl hmem)⟩

lemma b_self (k : ℕ) (hk : 0 < k) : b k k = 2 ^ (k - 1) - 1 := by
  unfold b
  rw [tails_self k hk, Finset.card_erase_of_mem, compositions_card]
  simp [compositions_spec, hk]

noncomputable def subgeom (r : ℝ) (n : ℕ) : ℝ :=
  ((r - 1) / r) * r ^ n + if n = 0 then 1 / r else 0

lemma subgeom_zero (r : ℝ) (hr : r ≠ 0) : subgeom r 0 = 1 := by
  simp only [subgeom, pow_zero, mul_one, ite_true, ↓reduceIte]
  field_simp
  <;> ring

lemma subgeom_pos_index (r : ℝ) (n : ℕ) (hn : n ≠ 0) :
    subgeom r n = ((r - 1) / r) * r ^ n := by
  simp [subgeom, hn]

lemma subgeom_sum (r : ℝ) (m : ℕ) (hr : 1 < r) (hm : 0 < m) :
    (∑ j ∈ Finset.Icc 1 m, subgeom r (m - j)) = r ^ (m - 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_reflect (subgeom r) 1 (by omega : m + 1 ≤ m + 1)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.Ico_zero_eq_range]
  simp only [subgeom, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [geom_sum_eq (by linarith : r ≠ 1)]
  have hs : (∑ x ∈ Finset.range m, if x = 0 then 1 / r else 0) = 1 / r := by
    simp [hm]
  rw [hs]
  have hm' : m - 1 + 1 = m := by omega
  have hr0 : r ≠ 0 := by linarith
  have hp : r ^ m = r ^ (m - 1) * r := by
    conv_lhs => rw [← hm', pow_succ]
  rw [hp]
  field_simp [(by linarith : r - 1 ≠ 0)]
  <;> ring

lemma subgeom_eq (r : ℝ) (m : ℕ) (hr : r ≠ 0) (hm : 0 < m) :
    subgeom r m = (r - 1) * r ^ (m - 1) := by
  have hp : r ^ m = r ^ (m - 1) * r := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  rw [subgeom_pos_index r m (by omega), hp]
  field_simp

lemma subgeom_subsolution (k m : ℕ) (r : ℝ) (hk : 0 < k)
    (hm : 0 < m) (hmk : m ≠ k) (hr : 1 < r) (hr2 : r ≤ 2)
    (he : r - 1 ≤ (2 - r) * r ^ k) :
    subgeom r m ≤ ∑ j ∈ (Finset.Icc 1 m).erase k, subgeom r (m - j) := by
  have hr0 : r ≠ 0 := by linarith
  rw [subgeom_eq r m hr0 hm]
  by_cases hkm : k ≤ m
  · have hkS : k ∈ Finset.Icc 1 m := by simp; omega
    have hsum := Finset.sum_erase_add (Finset.Icc 1 m)
      (fun j => subgeom r (m - j)) hkS
    rw [subgeom_sum r m hr hm, subgeom_eq r (m - k) hr0 (by omega)] at hsum
    have hp : r ^ (m - 1) = r ^ k * r ^ (m - k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hmul := mul_le_mul_of_nonneg_right he (pow_nonneg (by linarith : 0 ≤ r) (m - k - 1))
    rw [hp] at hsum ⊢
    nlinarith
  · rw [Finset.erase_eq_of_notMem (by simp; omega), subgeom_sum r m hr hm]
    have hp := pow_nonneg (by linarith : 0 ≤ r) (m - 1)
    nlinarith

lemma b_recurrence_real (k n : ℕ) :
    (b k (n + 1) : ℝ) =
      ∑ j ∈ (Finset.Icc 1 (n + 1)).erase k, (b k (n + 1 - j) : ℝ) := by
  exact_mod_cast b_recurrence k n

lemma subgeom_lower (k : ℕ) (r s : ℝ) (hk : 0 < k)
    (hr : 1 < r) (hr2 : r ≤ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (he : r - 1 ≤ (2 - r) * r ^ k)
    (hself : s * subgeom r k ≤ (b k k : ℝ)) :
    ∀ m : ℕ, s * subgeom r m ≤ (b k m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m = 0
      · subst m
        rw [subgeom_zero r (by linarith), b_zero]
        simpa using hs1
      by_cases hmk : m = k
      · simpa [hmk] using hself
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [b_recurrence_real]
      calc
        s * subgeom r (j + 1) ≤
            s * ∑ a ∈ (Finset.Icc 1 (j + 1)).erase k, subgeom r (j + 1 - a) :=
          mul_le_mul_of_nonneg_left
            (subgeom_subsolution k (j + 1) r hk (by omega) hmk hr hr2 he) hs
        _ = ∑ a ∈ (Finset.Icc 1 (j + 1)).erase k,
            s * subgeom r (j + 1 - a) := Finset.mul_sum _ _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          have ha' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase ha)
          apply ih
          omega

lemma subgeom_self_bound (k : ℕ) (r : ℝ) (hk : 0 < k)
    (hr : 1 < r) (hr2 : r ≤ 2) :
    (1 - 2 / (2 : ℝ) ^ k) * subgeom r k ≤ (b k k : ℝ) := by
  have hp1 : 1 ≤ (2 : ℕ) ^ (k - 1) := by
    have : 0 < (2 : ℕ) ^ (k - 1) := by positivity
    omega
  have hp2 : (2 : ℝ) ≤ 2 ^ k := by
    have hh : (2 : ℝ) ^ 1 ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k by omega)
    simpa using hh
  have hs : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    have : 2 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr hp2
    linarith
  have hcoeff : (r - 1) / r ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < r)).mpr
    linarith
  have hpow : r ^ k ≤ (2 : ℝ) ^ k := by gcongr
  have hsub : subgeom r k ≤ (1 / 2 : ℝ) * 2 ^ k := by
    rw [subgeom_pos_index r k (by omega)]
    exact mul_le_mul hcoeff hpow (pow_nonneg (by linarith) _ ) (by norm_num)
  rw [b_self k hk, Nat.cast_sub hp1]
  push_cast
  apply (mul_le_mul_of_nonneg_left hsub hs).trans_eq
  have hz : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hp : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  field_simp
  nlinarith [hp]

end OMA.S_oeis_a331330

namespace OMA.S_oeis_a331330

open Filter Topology

noncomputable def cc : ℝ := 1000001 / 1000000
noncomputable def rate (k : ℕ) : ℝ := 2 - cc / 2 ^ k
noncomputable def scale (k : ℕ) : ℝ := 1 - 2 / 2 ^ k

lemma inv_pow_tendsto : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop

lemma rate_tendsto : Tendsto rate atTop (𝓝 2) := by
  change Tendsto (fun k : ℕ => 2 - cc / 2 ^ k) atTop (𝓝 2)
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul inv_pow_tendsto :
      Tendsto (fun k : ℕ => cc * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (cc * 0)))

lemma scale_tendsto : Tendsto scale atTop (𝓝 1) := by
  change Tendsto (fun k : ℕ => 1 - 2 / 2 ^ k) atTop (𝓝 1)
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul inv_pow_tendsto :
      Tendsto (fun k : ℕ => (2 : ℝ) * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (2 * 0)))

lemma rate_half_power_tendsto :
    Tendsto (fun k : ℕ => (rate k / 2) ^ k) atTop (𝓝 1) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hg : Tendsto (fun k : ℕ => (k : ℝ) * (-cc / (2 * (2 : ℝ) ^ k))) atTop (𝓝 0) := by
    convert hk.mul_const (-cc / 2) using 1
    · ext k
      ring
    · simp
  convert Real.tendsto_one_add_pow_exp_of_tendsto hg using 1
  · ext k
    congr 1
    unfold rate
    ring
  · simp

lemma root_condition_eventually :
    ∀ᶠ k : ℕ in atTop, 1 < rate k ∧ rate k ≤ 2 ∧
      rate k - 1 ≤ (2 - rate k) * rate k ^ k := by
  have he : ∀ k : ℕ, (2 - rate k) * rate k ^ k = cc * (rate k / 2) ^ k := by
    intro k
    have hp : 2 - rate k = cc / 2 ^ k := by unfold rate; ring
    rw [hp, div_pow]
    ring
  have hh : Tendsto (fun k : ℕ => (2 - rate k) * rate k ^ k - (rate k - 1))
      atTop (𝓝 (cc - 1)) := by
    simp_rw [he]
    convert (tendsto_const_nhds.mul rate_half_power_tendsto).sub
      (rate_tendsto.sub_const 1) using 1 <;> ring
  have hpos : 0 < cc - 1 := by norm_num [cc]
  filter_upwards [rate_tendsto.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hh.eventually (lt_mem_nhds hpos)] with k hk hh
  refine ⟨hk, ?_, by linarith⟩
  unfold rate
  have : 0 ≤ cc / (2 : ℝ) ^ k := by unfold cc; positivity
  linarith

lemma nat_pow_ratio (m i : ℕ) :
    ((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (m + i) = 32 / (2 : ℝ) ^ i := by
  norm_num [Nat.cast_pow, pow_add]
  field_simp

lemma shifted_nat_ratio (i : ℕ) :
    Tendsto (fun m : ℕ => ((m + i : ℕ) : ℝ) / (2 : ℝ) ^ (m + i)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have ht : Tendsto (fun m : ℕ => m + i) atTop atTop := tendsto_add_atTop_nat i
  simpa [Function.comp_def] using h.comp ht

lemma index_le_eventually (i : ℕ) : ∀ᶠ m : ℕ in atTop, m + i ≤ 2 ^ (m + 5) := by
  have ht : Tendsto (fun m : ℕ => ((m + i : ℕ) : ℝ) / (2 : ℝ) ^ (m + 5))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    convert (h1.add (inv_pow_tendsto.const_mul (i : ℝ))).div_const 32 using 1
    · ext m
      simp only [Nat.cast_add, pow_add]
      norm_num
      ring
    · simp
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
  have hp : (0 : ℝ) < 2 ^ (m + 5) := by positivity
  have hh := (div_lt_one hp).mp hm
  exact_mod_cast hh.le

lemma exponent_ratio_tendsto (i : ℕ) :
    Tendsto (fun m : ℕ => ((2 ^ (m + 5) - (m + i) : ℕ) : ℝ) /
      (2 : ℝ) ^ (m + i)) atTop (𝓝 (32 / (2 : ℝ) ^ i)) := by
  have hh : Tendsto (fun m : ℕ => (32 / (2 : ℝ) ^ i) -
      ((m + i : ℕ) : ℝ) / (2 : ℝ) ^ (m + i)) atTop (𝓝 (32 / (2 : ℝ) ^ i)) := by
    simpa using tendsto_const_nhds.sub (shifted_nat_ratio i)
  apply Tendsto.congr' _ hh
  filter_upwards [index_le_eventually i] with m hm
  rw [Nat.cast_sub hm, sub_div, nat_pow_ratio]

lemma rate_power_tendsto (i : ℕ) :
    Tendsto (fun m : ℕ => (rate (m + i) / 2) ^ (2 ^ (m + 5) - (m + i)))
      atTop (𝓝 (Real.exp (-cc * (16 / (2 : ℝ) ^ i)))) := by
  have hp : Tendsto (fun k : ℕ => (rate k / 2) ^ (2 ^ k))
      atTop (𝓝 (Real.exp (-cc / 2))) := by
    have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    convert (Real.tendsto_one_add_div_pow_exp (-cc / 2)).comp ht using 1
    ext k
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    unfold rate
    ring
  have hp' := hp.comp (tendsto_add_atTop_nat i)
  have hlim := hp'.rpow (exponent_ratio_tendsto i) (Or.inl (Real.exp_pos _).ne')
  have htarget : Real.exp (-cc / 2) ^ (32 / (2 : ℝ) ^ i) =
      Real.exp (-cc * (16 / (2 : ℝ) ^ i)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [htarget] at hlim
  apply Tendsto.congr' _ hlim
  filter_upwards [(tendsto_add_atTop_nat i).eventually root_condition_eventually] with m hm
  have hnonneg : 0 ≤ rate (m + i) / 2 := by linarith [hm.1]
  change ((rate (m + i) / 2) ^ (2 ^ (m + i))) ^
    (((2 ^ (m + 5) - (m + i) : ℕ) : ℝ) / (2 : ℝ) ^ (m + i)) = _
  have hz : (2 : ℝ) ^ (m + i) ≠ 0 := by positivity
  conv_lhs =>
    rw [← Real.rpow_natCast (rate (m + i) / 2) (2 ^ (m + i)),
      ← Real.rpow_mul hnonneg, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_div_cancel₀ _ hz, Real.rpow_natCast]

end OMA.S_oeis_a331330

namespace OMA.S_oeis_a331330

private lemma exp_cert_pow {A l x : ℝ} (hl : l ≤ Real.exp x) (hl0 : 0 ≤ l)
    (hA : A ≤ l ^ 32) : A ≤ Real.exp (32 * x) := by
  calc A ≤ l ^ 32 := hA
    _ ≤ Real.exp x ^ 32 := pow_le_pow_left₀ hl0 hl 32
    _ = Real.exp (32 * x) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring

lemma exp_cert_0 : (112533 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 62500 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 2000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  have hl : (606530356447379 / 1000000000000000 : ℝ) ≤ Real.exp (-(1000001 / 2000000 : ℝ)) := by linarith
  have hp := exp_cert_pow hl (by norm_num) (by norm_num : (112533 / 1000000000000 : ℝ) ≤ (606530356447379 / 1000000000000000 : ℝ) ^ 32)
  convert hp using 1
  norm_num

lemma exp_cert_1 : (41932493 / 125000000000 : ℝ) ≤ Real.exp (-(1000001 / 125000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 4000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  have hl : (778800588371233 / 1000000000000000 : ℝ) ≤ Real.exp (-(1000001 / 4000000 : ℝ)) := by linarith
  have hp := exp_cert_pow hl (by norm_num) (by norm_num : (41932493 / 125000000000 : ℝ) ≤ (778800588371233 / 1000000000000000 : ℝ) ^ 32)
  convert hp using 1
  norm_num

lemma exp_cert_2 : (9157782813 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 250000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 8000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  have hl : (882496792272489 / 1000000000000000 : ℝ) ≤ Real.exp (-(1000001 / 8000000 : ℝ)) := by linarith
  have hp := exp_cert_pow hl (by norm_num) (by norm_num : (9157782813 / 500000000000 : ℝ) ≤ (882496792272489 / 1000000000000000 : ℝ) ^ 32)
  convert hp using 1
  norm_num

lemma exp_cert_3 : (67667506283 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 500000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 16000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  have hl : (939413004100161 / 1000000000000000 : ℝ) ≤ Real.exp (-(1000001 / 16000000 : ℝ)) := by linarith
  have hp := exp_cert_pow hl (by norm_num) (by norm_num : (67667506283 / 500000000000 : ℝ) ≤ (939413004100161 / 1000000000000000 : ℝ) ^ 32)
  convert hp using 1
  norm_num

lemma exp_cert_4 : (91969768323 / 250000000000 : ℝ) ≤ Real.exp (-(1000001 / 1000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 32000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  have hl : (193846640837561 / 200000000000000 : ℝ) ≤ Real.exp (-(1000001 / 32000000 : ℝ)) := by linarith
  have hp := exp_cert_pow hl (by norm_num) (by norm_num : (91969768323 / 250000000000 : ℝ) ≤ (193846640837561 / 200000000000000 : ℝ) ^ 32)
  convert hp using 1
  norm_num

lemma exp_cert_5 : (606530356447 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 2000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 2000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_6 : (778800588371 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 4000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 4000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_7 : (55156049517 / 62500000000 : ℝ) ≤ Real.exp (-(1000001 / 8000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 8000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_8 : (9394130041 / 10000000000 : ℝ) ≤ Real.exp (-(1000001 / 16000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 16000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_9 : (969233204187 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 32000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 32000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_10 : (492248210811 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 64000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 64000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_11 : (248054482627 / 250000000000 : ℝ) ≤ Real.exp (-(1000001 / 128000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 128000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_12 : (996101365579 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 256000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 256000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_13 : (499024389579 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 512000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 512000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_14 : (499511956603 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 1024000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 1024000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_15 : (999511837451 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 2048000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 2048000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_16 : (99975588893 / 100000000000 : ℝ) ≤ Real.exp (-(1000001 / 4096000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 4096000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_17 : (199975587403 / 200000000000 : ℝ) ≤ Real.exp (-(1000001 / 8192000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 8192000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_18 : (199987793329 / 200000000000 : ℝ) ≤ Real.exp (-(1000001 / 16384000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 16384000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_19 : (999969482857 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 32768000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 32768000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_20 : (15624761583 / 15625000000 : ℝ) ≤ Real.exp (-(1000001 / 65536000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 65536000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_21 : (499996185313 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 131072000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 131072000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_22 : (499998092653 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 262144000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 262144000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_23 : (999998092651 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 524288000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 524288000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_24 : (39999961853 / 40000000000 : ℝ) ≤ Real.exp (-(1000001 / 1048576000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 1048576000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_25 : (499999761581 / 500000000000 : ℝ) ≤ Real.exp (-(1000001 / 2097152000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 2097152000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_26 : (999999761581 / 1000000000000 : ℝ) ≤ Real.exp (-(1000001 / 4194304000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 4194304000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_27 : (99999988079 / 100000000000 : ℝ) ≤ Real.exp (-(1000001 / 8388608000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 8388608000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_cert_28 : (199999988079 / 200000000000 : ℝ) ≤ Real.exp (-(1000001 / 16777216000000 : ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := -(1000001 / 16777216000000 : ℝ))
    (by norm_num) (n := 20) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma finite_limit_gt_one :
    1 < Real.log 2 * ∑ i ∈ Finset.range 29,
      ((16 : ℝ) / 2 ^ i) * Real.exp (-(1000001 / 1000000 : ℝ) * (16 / 2 ^ i)) := by
  have hlog := Real.log_two_gt_d9
  have hs : (14427 / 10000 : ℝ) ≤ ∑ i ∈ Finset.range 29,
      ((16 : ℝ) / 2 ^ i) * Real.exp (-(1000001 / 1000000 : ℝ) * (16 / 2 ^ i)) := by
    norm_num [Finset.sum_range_succ]
    linarith only [exp_cert_0, exp_cert_1, exp_cert_2, exp_cert_3, exp_cert_4, exp_cert_5, exp_cert_6, exp_cert_7, exp_cert_8, exp_cert_9, exp_cert_10, exp_cert_11, exp_cert_12, exp_cert_13, exp_cert_14, exp_cert_15, exp_cert_16, exp_cert_17, exp_cert_18, exp_cert_19, exp_cert_20, exp_cert_21, exp_cert_22, exp_cert_23, exp_cert_24, exp_cert_25, exp_cert_26, exp_cert_27, exp_cert_28]
  nlinarith

end OMA.S_oeis_a331330
namespace OMA.S_oeis_a331330

open Filter Topology

lemma scale_bounds (k : ℕ) (hk : 0 < k) : 0 ≤ scale k ∧ scale k ≤ 1 := by
  have hp : (2 : ℝ) ≤ 2 ^ k := by
    have hh : (2 : ℝ) ^ 1 ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k by omega)
    simpa using hh
  unfold scale
  constructor
  · have := (div_le_one (by positivity : (0 : ℝ) < 2 ^ k)).mpr hp
    linarith
  · have : 0 ≤ 2 / (2 : ℝ) ^ k := by positivity
    linarith

lemma b_lower_eventually : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
    scale k * ((rate k - 1) / rate k) * rate k ^ n ≤ (b k n : ℝ) := by
  filter_upwards [root_condition_eventually, eventually_ge_atTop 1] with k hk hk1
  have hkp : 0 < k := by omega
  have hs := scale_bounds k hkp
  have hs0 : 0 ≤ scale k := hs.1
  have hrp : 0 < rate k := lt_trans zero_lt_one hk.1
  have hl := subgeom_lower k (rate k) (scale k) hkp hk.1 hk.2.1 hs.1 hs.2 hk.2.2
    (subgeom_self_bound k (rate k) hkp hk.1 hk.2.1)
  intro n
  apply le_trans _ (hl n)
  unfold subgeom
  rw [mul_add]
  have : 0 ≤ scale k * (if n = 0 then 1 / rate k else 0) := by
    split_ifs <;> positivity
  nlinarith

noncomputable def lowerTerm (m i : ℕ) : ℝ :=
  (((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (m + i)) *
    scale (m + i) * ((rate (m + i) - 1) / rate (m + i)) *
    (rate (m + i) / 2) ^ (2 ^ (m + 5) - (m + i))

lemma lowerTerm_tendsto (i : ℕ) :
    Tendsto (fun m => lowerTerm m i) atTop
      (𝓝 ((16 / (2 : ℝ) ^ i) * Real.exp (-cc * (16 / (2 : ℝ) ^ i)))) := by
  have ht := tendsto_add_atTop_nat i
  have hr := rate_tendsto.comp ht
  have hs := scale_tendsto.comp ht
  have hc : Tendsto (fun m : ℕ => (rate (m + i) - 1) / rate (m + i)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hd := (hr.sub_const 1).div hr (by norm_num : (2 : ℝ) ≠ 0)
    change Tendsto (fun m : ℕ => (rate (m + i) - 1) / rate (m + i))
      atTop (𝓝 ((2 - 1) / 2 : ℝ)) at hd
    norm_num at hd
    exact hd
  have hh := (((tendsto_const_nhds : Tendsto (fun _ : ℕ => 32 / (2 : ℝ) ^ i)
    atTop (𝓝 (32 / (2 : ℝ) ^ i))).mul hs).mul hc).mul (rate_power_tendsto i)
  convert hh using 1
  · ext m
    simp only [lowerTerm, nat_pow_ratio, Function.comp_def]
  · ring

lemma lowerTerm_le (m i : ℕ) (hindex : m + i ≤ 2 ^ (m + 5))
    (hlower : ∀ n : ℕ, scale (m + i) * ((rate (m + i) - 1) / rate (m + i)) *
      rate (m + i) ^ n ≤ (b (m + i) n : ℝ)) :
    lowerTerm m i ≤ ((2 ^ (m + 5) : ℕ) : ℝ) *
      (b (m + i) (2 ^ (m + 5) - (m + i)) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) := by
  have hh := mul_le_mul_of_nonneg_left
    (hlower (2 ^ (m + 5) - (m + i)))
    (show 0 ≤ ((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) by positivity)
  have hp : (2 : ℝ) ^ (2 ^ (m + 5)) =
      (2 : ℝ) ^ (m + i) * (2 : ℝ) ^ (2 ^ (m + 5) - (m + i)) := by
    rw [← pow_add, Nat.add_sub_of_le hindex]
  calc
    _ = ((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) *
        (scale (m + i) * ((rate (m + i) - 1) / rate (m + i)) *
          rate (m + i) ^ (2 ^ (m + 5) - (m + i))) := by
      rw [lowerTerm, div_pow, hp]
      field_simp
      <;> ring
    _ ≤ _ := hh
    _ = _ := by ring

lemma a_ge_window (m : ℕ) (hm : 0 < m) (hindex : m + 28 ≤ 2 ^ (m + 5)) :
    (∑ i ∈ Finset.range 29, (b (m + i) (2 ^ (m + 5) - (m + i)) : ℝ)) ≤
      (a (2 ^ (m + 5)) : ℝ) := by
  have hsub : (Finset.range 29).image (fun i => m + i) ⊆ Finset.Icc 1 (2 ^ (m + 5)) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => show 0 ≤ (b k (2 ^ (m + 5) - k) : ℝ) by positivity)
  rw [Finset.sum_image] at hh
  · rw [a_eq_sum_b]
    push_cast
    exact hh
  · intro x hx y hy hxy
    change m + x = m + y at hxy
    omega

lemma normalized_lower_eventually : ∀ᶠ m : ℕ in atTop,
    Real.log 2 * (∑ i ∈ Finset.range 29, lowerTerm m i) ≤
      ((2 ^ (m + 5) : ℕ) : ℝ) * Real.log 2 * (a (2 ^ (m + 5)) : ℝ) /
        (2 : ℝ) ^ (2 ^ (m + 5)) := by
  have hall : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Finset.range 29,
      ∀ n : ℕ, scale (m + i) * ((rate (m + i) - 1) / rate (m + i)) *
        rate (m + i) ^ n ≤ (b (m + i) n : ℝ) := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    exact (tendsto_add_atTop_nat i).eventually b_lower_eventually
  filter_upwards [hall, index_le_eventually 28, eventually_ge_atTop 1] with m hm hi hm1
  have hs : (∑ i ∈ Finset.range 29, lowerTerm m i) ≤
      ((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) *
        (a (2 ^ (m + 5)) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 29, ((2 ^ (m + 5) : ℕ) : ℝ) *
          (b (m + i) (2 ^ (m + 5) - (m + i)) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) := by
        apply Finset.sum_le_sum
        intro i hi'
        apply lowerTerm_le m i (by have := Finset.mem_range.mp hi'; omega) (hm i hi')
      _ = ((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) *
          (∑ i ∈ Finset.range 29, (b (m + i) (2 ^ (m + 5) - (m + i)) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi'
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (a_ge_window m (by omega) hi) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hs (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  calc
    _ ≤ Real.log 2 * (((2 ^ (m + 5) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ (m + 5)) *
      (a (2 ^ (m + 5)) : ℝ)) := hh
    _ = _ := by ring

lemma normalization (h : type_of% @OMA.S_oeis_a331330.main) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2 * (a n : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 1) := by
  have hz : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_ne_zero (by positivity)
    apply mul_ne_zero
    · exact_mod_cast (by omega : n ≠ 0)
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hh := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp h
  convert hh using 1
  ext n
  simp only [Pi.div_apply, div_div_eq_mul_div]
  ring

end OMA.S_oeis_a331330

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331330.main) := by
  intro h
  have ht : Filter.Tendsto (fun m : ℕ => (2 : ℕ) ^ (m + 5)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp (Filter.tendsto_add_atTop_nat 5)
  have hu := OMA.S_oeis_a331330.normalization h |>.comp ht
  have hl := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => Real.log 2) Filter.atTop _).mul
    (tendsto_finset_sum (Finset.range 29) (fun i _ => OMA.S_oeis_a331330.lowerTerm_tendsto i))
  have hh := le_of_tendsto_of_tendsto hl hu OMA.S_oeis_a331330.normalized_lower_eventually
  have hc := OMA.S_oeis_a331330.finite_limit_gt_one
  change _ ≤ (1 : ℝ) at hh
  unfold OMA.S_oeis_a331330.cc at hh
  linarith
