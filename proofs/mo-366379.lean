import OMAStatements.S_mo_366379

open OMA.S_mo_366379 Set Finset Filter Topology
open scoped BigOperators

namespace OMA_mo_366379_Proof

/-! ### Part 1: Additivity of Young integrals on `[a, b]` -/

private noncomputable def unifPart (a b : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (n : ℝ))

private lemma isPartition_unifPart {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    IsPartition a b n (unifPart a b n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨by simp [unifPart], ?_, fun i _ => ?_⟩
  · unfold unifPart; field_simp; ring
  · unfold unifPart
    have hstep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
    push_cast
    linarith

private lemma unifPart_step (a b : ℝ) (n : ℕ) (i : ℕ) :
    unifPart a b n (i + 1) - unifPart a b n i = (b - a) / (n : ℝ) := by
  unfold unifPart; push_cast; ring

private lemma hasYoungIntegral_sub {X Y : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hIa : HasYoungIntegral X Y 0 a (Y a)) (hIb : HasYoungIntegral X Y 0 b (Y b)) :
    HasYoungIntegral X Y a b (Y b - Y a) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hIa (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hIb (ε / 2) (by linarith)
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨δ, hδ_pos, fun n p hp hmesh => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (a / δ)
  set m := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hq_mesh : a / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm_real]
    have h1 : a / δ < (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact (div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith
  let q : ℕ → ℝ := unifPart 0 a m
  let r : ℕ → ℝ := fun i => if i ≤ m then q i else p (i - m)
  have hqm : q m = a := (isPartition_unifPart ha hm_pos).2.1
  have hr_eq : ∀ i ≤ m, r i = q i := fun i hi => if_pos hi
  have hr_eq_ge : ∀ j, r (m + j) = p j := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [r, hqm, hp.1]
    · have hgt : ¬ (m + j ≤ m) := by omega
      simp [r, hgt]
  have hr_part : IsPartition 0 b (m + n) r := by
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [hr_eq 0 (Nat.zero_le m)]; exact (isPartition_unifPart ha hm_pos).1
    · rw [hr_eq_ge n]; exact hp.2.1
    · by_cases him : i < m
      · rw [hr_eq i him.le, hr_eq (i + 1) him]
        exact (isPartition_unifPart ha hm_pos).2.2 i him
      · have hge : m ≤ i := not_lt.mp him
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [hr_eq_ge j, show m + j + 1 = m + (j + 1) by omega, hr_eq_ge (j + 1)]
        exact hp.2.2 j (by omega)
  have hr_mesh : ∀ i < m + n, r (i + 1) - r i < δ := by
    intro i hi
    by_cases him : i < m
    · rw [hr_eq i him.le, hr_eq (i + 1) him]
      dsimp [q]
      rw [unifPart_step, sub_zero]
      exact hq_mesh
    · have hge : m ≤ i := not_lt.mp him
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [hr_eq_ge j, show m + j + 1 = m + (j + 1) by omega, hr_eq_ge (j + 1)]
      exact hmesh j (by omega)
  have hsum_split : youngSum X Y (m + n) r = youngSum X Y m q + youngSum X Y n p := by
    unfold youngSum
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hr_eq i hi.le, hr_eq (i + 1) hi]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hr_eq_ge j, show m + j + 1 = m + (j + 1) by omega, hr_eq_ge (j + 1)]
  have h1 : |youngSum X Y m q - Y a| < ε / 2 :=
    hδ₁ m q (isPartition_unifPart ha hm_pos) fun i _ => by
      dsimp [q]; rw [unifPart_step, sub_zero]; exact lt_of_lt_of_le hq_mesh (min_le_left _ _)
  have h2 : |youngSum X Y (m + n) r - Y b| < ε / 2 :=
    hδ₂ (m + n) r hr_part fun i hi => lt_of_lt_of_le (hr_mesh i hi) (min_le_right _ _)
  have htri : |youngSum X Y n p - (Y b - Y a)| ≤
      |youngSum X Y (m + n) r - Y b| + |youngSum X Y m q - Y a| := by
    have : youngSum X Y n p - (Y b - Y a) =
        (youngSum X Y (m + n) r - Y b) - (youngSum X Y m q - Y a) := by linarith
    rw [this]
    exact abs_sub _ _
  linarith

/-! ### Part 2: Dyadic refinement and Young remainder estimate -/

private lemma youngSum_dyadic_step {X Y : ℝ → ℝ} {α β CX CY a b : ℝ}
    (hαβ : 1 < α + β) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |X t - X s| ≤ CX * |t - s| ^ β)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |Y t - Y s| ≤ CY * |t - s| ^ α)
    (k : ℕ) :
    |youngSum X Y (2 ^ (k + 1)) (unifPart a b (2 ^ (k + 1))) -
     youngSum X Y (2 ^ k) (unifPart a b (2 ^ k))| ≤
      (2 : ℝ) ^ k * (CY * CX * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ (α + β)) := by
  set p := unifPart a b (2 ^ k)
  set q := unifPart a b (2 ^ (k + 1))
  have hq_even : ∀ i : ℕ, q (2 * i) = p i := by
    intro i; dsimp [p, q, unifPart]; push_cast; rw [pow_succ]; field_simp
  have hpair : youngSum X Y (2 ^ (k + 1)) q =
      ∑ i ∈ Finset.range (2 ^ k),
        (Y (q (2 * i)) * (X (q (2 * i + 1)) - X (q (2 * i))) +
         Y (q (2 * i + 1)) * (X (q (2 * i + 2)) - X (q (2 * i + 1)))) := by
    unfold youngSum
    rw [pow_succ, mul_comm (2 ^ k) 2]
    induction (2 ^ k) with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have hdiff : youngSum X Y (2 ^ (k + 1)) q - youngSum X Y (2 ^ k) p =
      ∑ i ∈ Finset.range (2 ^ k),
        (Y (q (2 * i + 1)) - Y (q (2 * i))) * (X (q (2 * i + 2)) - X (q (2 * i + 1))) := by
    rw [hpair]
    unfold youngSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq_even i, show 2 * i + 2 = 2 * (i + 1) by omega, hq_even (i + 1)]
    ring
  rw [hdiff]
  have hq_mem : ∀ j ≤ 2 ^ (k + 1), q j ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    dsimp [q, unifPart]
    push_cast
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hj' : (j : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hj
    constructor
    · have : 0 ≤ (j : ℝ) * ((b - a) / (2 : ℝ) ^ (k + 1)) := by positivity
      linarith
    · have : (j : ℝ) * ((b - a) / (2 : ℝ) ^ (k + 1)) ≤ b - a := by
        rw [mul_div_assoc', div_le_iff₀ hpow]
        nlinarith [sub_nonneg.mpr hab]
      linarith
  have hstep_len : ∀ j, q (j + 1) - q j = (b - a) / (2 : ℝ) ^ (k + 1) := fun j => by
    dsimp [q]; rw [unifPart_step]; push_cast; rfl
  have hstep_nn : 0 ≤ (b - a) / (2 : ℝ) ^ (k + 1) := by positivity
  calc |∑ i ∈ Finset.range (2 ^ k),
        (Y (q (2 * i + 1)) - Y (q (2 * i))) * (X (q (2 * i + 2)) - X (q (2 * i + 1)))|
      ≤ ∑ i ∈ Finset.range (2 ^ k),
        |(Y (q (2 * i + 1)) - Y (q (2 * i))) * (X (q (2 * i + 2)) - X (q (2 * i + 1)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (2 ^ k),
        (CY * CX * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ (α + β)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have h1 : 2 * i ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
        have h2 : 2 * i + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
        have h3 : 2 * i + 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
        have hY_bd := hY (q (2 * i)) (hq_mem _ h1) (q (2 * i + 1)) (hq_mem _ h2)
        have hX_bd := hX (q (2 * i + 1)) (hq_mem _ h2) (q (2 * i + 2)) (hq_mem _ h3)
        rw [hstep_len (2 * i), abs_of_nonneg hstep_nn] at hY_bd
        rw [hstep_len (2 * i + 1), abs_of_nonneg hstep_nn] at hX_bd
        rw [abs_mul]
        calc |Y (q (2 * i + 1)) - Y (q (2 * i))| * |X (q (2 * i + 2)) - X (q (2 * i + 1))|
            ≤ (CY * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ α) *
              (CX * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ β) :=
              mul_le_mul hY_bd hX_bd (abs_nonneg _) (by positivity)
          _ = CY * CX * (((b - a) / (2 : ℝ) ^ (k + 1)) ^ α *
                ((b - a) / (2 : ℝ) ^ (k + 1)) ^ β) := by ring
          _ = CY * CX * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ (α + β) := by
              rw [← Real.rpow_add' hstep_nn (by linarith)]
    _ = (2 : ℝ) ^ k * (CY * CX * ((b - a) / (2 : ℝ) ^ (k + 1)) ^ (α + β)) := by
        simp

private lemma young_remainder_bound {X Y : ℝ → ℝ} {α β CX CY a b : ℝ}
    (hαβ : 1 < α + β) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |X t - X s| ≤ CX * |t - s| ^ β)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |Y t - Y s| ≤ CY * |t - s| ^ α)
    (hIab : HasYoungIntegral X Y a b (Y b - Y a)) :
    |Y b - Y a - Y a * (X b - X a)| ≤
      (CY * CX / ((2 : ℝ) ^ (α + β) - 2)) * (b - a) ^ (α + β) := by
  set S : ℕ → ℝ := fun k => youngSum X Y (2 ^ k) (unifPart a b (2 ^ k))
  have hS0 : S 0 = Y a * (X b - X a) := by
    dsimp [S, youngSum, unifPart]
    simp
  have h2_gt : (2 : ℝ) < (2 : ℝ) ^ (α + β) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ (α + β) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hαβ
  set r : ℝ := (2 : ℝ) / (2 : ℝ) ^ (α + β)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; exact h2_gt
  have hstep_r : ∀ k : ℕ, |S (k + 1) - S k| ≤
      (CY * CX * (b - a) ^ (α + β) / (2 : ℝ) ^ (α + β)) * r ^ k := by
    intro k
    have h1 := youngSum_dyadic_step hαβ hCX hCY ha0 hab hb1 hX hY k
    refine h1.trans_eq ?_
    rw [Real.div_rpow (sub_nonneg.mpr hab) (by positivity)]
    have hpow : ((2 : ℝ) ^ (k + 1)) ^ (α + β) = (2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ (α + β)) ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), mul_comm,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow]
    dsimp [r]
    rw [div_pow]
    have hne1 : (2 : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hne2 : ((2 : ℝ) ^ (α + β)) ^ k ≠ 0 := pow_ne_zero k hne1
    field_simp
  have hbound_k : ∀ k : ℕ, |S k - S 0| ≤ (CY * CX / ((2 : ℝ) ^ (α + β) - 2)) * (b - a) ^ (α + β) := by
    intro k
    have htele : S k - S 0 = ∑ j ∈ Finset.range k, (S (j + 1) - S j) := by
      induction k with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [htele]
    calc |∑ j ∈ Finset.range k, (S (j + 1) - S j)|
        ≤ ∑ j ∈ Finset.range k, |S (j + 1) - S j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, ((CY * CX * (b - a) ^ (α + β) / (2 : ℝ) ^ (α + β)) * r ^ j) :=
          Finset.sum_le_sum fun j _ => hstep_r j
      _ = (CY * CX * (b - a) ^ (α + β) / (2 : ℝ) ^ (α + β)) * ∑ j ∈ Finset.range k, r ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (CY * CX * (b - a) ^ (α + β) / (2 : ℝ) ^ (α + β)) * (1 / (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hr_lt.ne]
          have h1 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
            have : r - 1 ≠ 0 := by linarith
            have : 1 - r ≠ 0 := by linarith
            field_simp; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le k]) (by linarith)
      _ = (CY * CX / ((2 : ℝ) ^ (α + β) - 2)) * (b - a) ^ (α + β) := by
          dsimp [r]
          have hne1 : (2 : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have hne2 : (2 : ℝ) ^ (α + β) - 2 ≠ 0 := by linarith
          have hne3 : 1 - (2 : ℝ) / (2 : ℝ) ^ (α + β) ≠ 0 := by
            rw [sub_ne_zero]; exact hr_lt.ne'
          field_simp
  -- Show S k → Y b - Y a
  have hlim : Tendsto S atTop (𝓝 (Y b - Y a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hIab ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_gt : (b - a) / δ < (2 : ℝ) ^ k := by
      have hk_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      linarith
    have hmesh : (b - a) / ((2 ^ k : ℕ) : ℝ) < δ := by
      push_cast
      rw [div_lt_iff₀ hpow_pos]
      have := (div_lt_iff₀ hδ_pos).mp hpow_gt
      linarith
    exact hδ (2 ^ k) (unifPart a b (2 ^ k)) (isPartition_unifPart hab (by positivity))
      fun i _ => by rw [unifPart_step]; exact hmesh
  have hlim_abs : Tendsto (fun k => |S k - S 0|) atTop (𝓝 |Y b - Y a - S 0|) :=
    ((hlim.sub tendsto_const_nhds).abs)
  rw [← hS0]
  exact le_of_tendsto hlim_abs (Eventually.of_forall hbound_k)

end OMA_mo_366379_Proof

open OMA_mo_366379_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_366379.main := by
  intro X Y α β hβ_pos _ hαβ ⟨M, hM⟩ ⟨CX, hCX_nn, hX⟩ ⟨CY, hCY_nn, hY⟩
  have hαβ_gt : 1 < α + β := by linarith
  constructor
  · rintro ⟨hY0, hYI⟩ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hY0
    set CR : ℝ := CY * CX / ((2 : ℝ) ^ (α + β) - 2)
    have h2_gt : (2 : ℝ) < (2 : ℝ) ^ (α + β) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ (α + β) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hαβ_gt
    have hCR_nn : 0 ≤ CR := div_nonneg (mul_nonneg hCY_nn hCX_nn) (by linarith)
    set Z : ℝ → ℝ := fun s => Real.exp (-X s) * |Y s|
    have hZ0 : Z 0 = 0 := by simp [Z, hY0]
    -- One-step inequality for Z on any [a, b] ⊆ [0, 1] with |X b - X a| ≤ 1/2
    have hZ_step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → |X b - X a| ≤ 1 / 2 →
        Z b - Z a ≤ Real.exp M * CR * (b - a) ^ (α + β) := by
      intro a b ha0 hab hb1 hXab
      have hIab : HasYoungIntegral X Y a b (Y b - Y a) :=
        hasYoungIntegral_sub ha0 hab (hYI a ⟨ha0, hab.trans hb1⟩) (hYI b ⟨ha0.trans hab, hb1⟩)
      have hrem := young_remainder_bound hαβ_gt hCX_nn hCY_nn ha0 hab hb1 hX hY hIab
      have h1plus_nn : 0 ≤ 1 + (X b - X a) := by linarith [(abs_le.mp hXab).1]
      have h1plus_exp : 1 + (X b - X a) ≤ Real.exp (X b - X a) := by
        linarith [Real.add_one_le_exp (X b - X a)]
      have hYb : |Y b| ≤ |Y a| * Real.exp (X b - X a) + CR * (b - a) ^ (α + β) := by
        have hdecomp : Y b = Y a * (1 + (X b - X a)) + (Y b - Y a - Y a * (X b - X a)) := by ring
        calc |Y b|
            ≤ |Y a * (1 + (X b - X a))| + |Y b - Y a - Y a * (X b - X a)| := by
              conv_lhs => rw [hdecomp]
              exact abs_add_le _ _
          _ = |Y a| * (1 + (X b - X a)) + |Y b - Y a - Y a * (X b - X a)| := by
              rw [abs_mul, abs_of_nonneg h1plus_nn]
          _ ≤ |Y a| * Real.exp (X b - X a) + CR * (b - a) ^ (α + β) :=
              add_le_add (mul_le_mul_of_nonneg_left h1plus_exp (abs_nonneg _)) hrem
      have hexp_mul := mul_le_mul_of_nonneg_left hYb (Real.exp_pos (-X b)).le
      have hexp_cancel : Real.exp (-X b) * (|Y a| * Real.exp (X b - X a)) = Z a := by
        dsimp [Z]
        rw [show Real.exp (-X b) * (|Y a| * Real.exp (X b - X a)) =
            (Real.exp (-X b) * Real.exp (X b - X a)) * |Y a| by ring, ← Real.exp_add]
        congr 2; ring
      have hexp_bd : Real.exp (-X b) ≤ Real.exp M :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hM b ⟨ha0.trans hab, hb1⟩)).1])
      have hterm_bd : Real.exp (-X b) * (CR * (b - a) ^ (α + β)) ≤
          Real.exp M * CR * (b - a) ^ (α + β) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp_bd hCR_nn) (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
      dsimp [Z]
      rw [mul_add, hexp_cancel] at hexp_mul
      linarith
    -- Telescope over N uniform subintervals of [0, t] for large N
    have hZt_le : ∀ N : ℕ, 0 < N → CX * (t / (N : ℝ)) ^ β ≤ 1 / 2 →
        Z t ≤ Real.exp M * CR * t ^ (α + β) * (N : ℝ) ^ (1 - (α + β)) := by
      intro N hN hN_small
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      set p := unifPart 0 t N
      have hp_mem : ∀ i ≤ N, p i ∈ Icc (0 : ℝ) 1 := by
        intro i hi
        dsimp [p, unifPart]
        have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
        constructor
        · positivity
        · have : (i : ℝ) * ((t - 0) / (N : ℝ)) ≤ t := by
            rw [sub_zero, mul_div_assoc', div_le_iff₀ hN_pos]; nlinarith
          linarith [ht.2]
      have htele : Z t = ∑ i ∈ Finset.range N, (Z (p (i + 1)) - Z (p i)) := by
        have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (Z (p (i + 1)) - Z (p i)) = Z (p m) - Z (p 0) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [hsum N]
        dsimp [p]
        rw [(isPartition_unifPart ht.1 hN).2.1, (isPartition_unifPart ht.1 hN).1, hZ0, sub_zero]
      rw [htele]
      calc ∑ i ∈ Finset.range N, (Z (p (i + 1)) - Z (p i))
          ≤ ∑ _i ∈ Finset.range N, (Real.exp M * CR * (t / (N : ℝ)) ^ (α + β)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have hstep : p (i + 1) - p i = t / (N : ℝ) := by dsimp [p]; rw [unifPart_step, sub_zero]
            have ha0 : 0 ≤ p i := (hp_mem i hi.le).1
            have hab : p i ≤ p (i + 1) := by linarith [show (0 : ℝ) ≤ t / (N : ℝ) by positivity]
            have hb1 : p (i + 1) ≤ 1 := (hp_mem (i + 1) hi).2
            have hXstep : |X (p (i + 1)) - X (p i)| ≤ 1 / 2 := by
              have h1 := hX (p i) (hp_mem i hi.le) (p (i + 1)) (hp_mem (i + 1) hi)
              rw [hstep, abs_of_nonneg (div_nonneg ht.1 hN_pos.le)] at h1
              exact h1.trans hN_small
            simpa [hstep] using hZ_step ha0 hab hb1 hXstep
        _ = (N : ℝ) * (Real.exp M * CR * (t / (N : ℝ)) ^ (α + β)) := by simp
        _ = Real.exp M * CR * t ^ (α + β) * (N : ℝ) ^ (1 - (α + β)) := by
            rw [Real.div_rpow ht_pos.le hN_pos.le, Real.rpow_sub hN_pos, Real.rpow_one]
            field_simp
    -- Take N → ∞ to get Z t ≤ 0
    have hZt_nonpos : Z t ≤ 0 := by
      have hlim_zero : Tendsto (fun N : ℕ => Real.exp M * CR * t ^ (α + β) * (N : ℝ) ^ (1 - (α + β)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - (α + β))) atTop (𝓝 0) := by
          have h := (tendsto_rpow_neg_atTop (show 0 < (α + β) - 1 by linarith)).comp
            tendsto_natCast_atTop_atTop
          simpa [Function.comp_def, neg_sub] using h
        simpa using h1.const_mul (Real.exp M * CR * t ^ (α + β))
      have hlim_beta : Tendsto (fun N : ℕ => CX * (t / (N : ℝ)) ^ β) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => t / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun x : ℝ => CX * x ^ β) (𝓝 0) (𝓝 (CX * (0 : ℝ) ^ β)) :=
          (continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)))
        rw [Real.zero_rpow hβ_pos.ne', mul_zero] at h2
        exact h2.comp h1
      have hev_small : ∀ᶠ N : ℕ in atTop, 0 < N ∧ CX * (t / (N : ℝ)) ^ β ≤ 1 / 2 :=
        (eventually_gt_atTop 0).and (hlim_beta.eventually (ge_mem_nhds (by norm_num)))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero ?_
      filter_upwards [hev_small] with N ⟨hN, hNs⟩
      exact hZt_le N hN hNs
    have hYt0 : |Y t| ≤ 0 := nonpos_of_mul_nonpos_right hZt_nonpos (Real.exp_pos _)
    exact abs_eq_zero.mp (le_antisymm hYt0 (abs_nonneg _))
  · intro hY0
    refine ⟨hY0 0 ⟨le_refl 0, zero_le_one⟩, fun t ht => ?_⟩
    rw [hY0 t ht]
    intro ε hε
    refine ⟨1, one_pos, fun n p hp _ => ?_⟩
    have hsum0 : youngSum X Y n p = 0 := by
      unfold youngSum
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hp_mono : ∀ j ≤ n, p 0 ≤ p j ∧ p j ≤ p n := by
        intro j hj
        constructor
        · clear hi; induction j with
          | zero => exact le_refl _
          | succ m ih => exact (ih (by omega)).trans (hp.2.2 m (by omega))
        · clear hi; induction h : n - j generalizing j with
          | zero =>
            have hjn : j = n := by omega
            rw [hjn]
          | succ d ih =>
            have h1 : j < n := by omega
            exact (hp.2.2 j h1).trans (ih (j + 1) (by omega) (by omega))
      have hmem : p i ∈ Icc (0 : ℝ) 1 := by
        have h1 := hp_mono i hi.le
        rw [hp.1, hp.2.1] at h1
        exact ⟨h1.1, h1.2.trans ht.2⟩
      rw [hY0 (p i) hmem, zero_mul]
    rw [hsum0, sub_zero, abs_zero]
    exact hε

