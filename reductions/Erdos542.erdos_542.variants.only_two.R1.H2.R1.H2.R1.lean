import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1

/-! The six-anchor case of Dolcruz's H2, using a four-band divisor cover. -/

open scoped BigOperators

namespace Erdos542

open Finset

theorem reciprocal_sum_le_divisor_cover (n : ℕ) (A : Finset ℕ) (w : ℕ → ℚ)
    (separated : (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b)
    (nonneg : ∀ m ∈ Finset.Icc 1 n, 0 ≤ w m)
    (cover : ∀ a ∈ A, (1 : ℚ) / a ≤ ∑ m ∈ (Finset.Icc 1 n).filter (a ∣ ·), w m) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ m ∈ Finset.Icc 1 n, w m := by
  calc
    _ ≤ ∑ a ∈ A, ∑ m ∈ Finset.Icc 1 n, if a ∣ m then w m else 0 :=
      Finset.sum_le_sum (fun a ha ↦ by simpa only [Finset.sum_filter] using cover a ha)
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ a ∈ A, if a ∣ m then w m else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have atMostOne : (A.filter (· ∣ m)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨haA, ham⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbA, hbm⟩ := Finset.mem_filter.mp hb
        by_contra hne
        have hle := Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 (Nat.lcm_dvd ham hbm)
        exact (not_lt_of_ge (hle.trans (Finset.mem_Icc.mp hm).2)) (separated haA hbA hne)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (nonneg m hm) (by exact_mod_cast atMostOne)


private def coefficient (q : ℕ) : ℕ :=
  if q = 1 then 6 else if q = 2 then 3 else if q = 3 ∨ q = 4 then 1 else 0

private def allowedResidues (q : ℕ) : Finset ℕ :=
  if q = 1 then {1, 2, 3, 4, 5} else if q = 2 then {1, 2, 4, 5} else {1, 5}

private def window (lo hi q : ℕ) : Finset ℕ :=
  (Ioc (lo / (q + 1)) (hi / q)).filter fun m => m % 6 ∈ allowedResidues q

private def budget (lo hi : ℕ) : ℚ :=
  ∑ q ∈ Icc 1 4, ∑ m ∈ window lo hi q, (coefficient q : ℚ) / m

private def mass (n m : ℕ) : ℚ :=
  if n < Nat.lcm 6 m then (coefficient (n / m) : ℚ) / (6 * m) else 0

private theorem localCoverage :
    ∀ q ∈ Icc 1 5, (6 : ℚ) ≤ ∑ j ∈ Icc 1 q, (coefficient (q / j) : ℚ) / j := by
  decide +kernel

private theorem mass_nonneg (n m : ℕ) : 0 ≤ mass n m := by
  unfold mass
  split <;> positivity

private theorem cover_term {n a : ℕ} (ha : 0 < a) (han : a ≤ n)
    (hsep : n < Nat.lcm 6 a) :
    (1 : ℚ) / a ≤ ∑ m ∈ (Icc 1 n).filter (a ∣ ·), mass n m := by
  let q := n / a
  have hq : q ∈ Icc 1 5 := by
    have hmul := Nat.le_of_dvd (by omega : 0 < 6*a) (Nat.lcm_dvd_mul 6 a)
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr (by simpa), ?_⟩
    have h := (Nat.div_lt_iff_lt_mul ha).mpr (hsep.trans_le hmul)
    omega
  have hfit (j : ℕ) (hj : j ∈ Icc 1 q) : a*j ∈ (Icc 1 n).filter (a ∣ ·) := by
    have hj' := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hj'.1, ?_⟩, dvd_mul_right a j⟩
    exact (Nat.mul_le_mul_left a hj'.2).trans (Nat.mul_div_le n a)
  have hinj : Set.InjOn (fun j : ℕ => a*j) (Icc 1 q : Finset ℕ) := by
    intro j _ i _ eq
    exact Nat.eq_of_mul_eq_mul_left ha eq
  have hval (j : ℕ) (hj : j ∈ Icc 1 q) :
      mass n (a*j) = ((coefficient (q/j) : ℚ) / j) / (6*a) := by
    have hlcm : Nat.lcm 6 a ∣ Nat.lcm 6 (a*j) :=
      Nat.lcm_dvd (Nat.dvd_lcm_left 6 _) ((dvd_mul_right a j).trans (Nat.dvd_lcm_right 6 _))
    have hlcmpos : 0 < Nat.lcm 6 (a*j) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) (Nat.mul_pos ha (mem_Icc.mp hj).1).ne')
    rw [mass, if_pos (hsep.trans_le (Nat.le_of_dvd hlcmpos hlcm)),
      ← Nat.div_div_eq_div_mul n a j]
    push_cast
    rw [div_div]
    dsimp [q]
    ring
  have hpos : (0 : ℚ) < 6*a := by positivity
  calc
    _ = (6 : ℚ) / (6*a) := by field_simp
    _ ≤ (∑ j ∈ Icc 1 q, ((coefficient (q/j) : ℚ) / j)) / (6*a) :=
      div_le_div_of_nonneg_right (localCoverage q hq) hpos.le
    _ = ∑ m ∈ (Icc 1 q).image (fun j => a*j), mass n m := by
      rw [sum_image hinj, Finset.sum_div]
      exact sum_congr rfl fun j hj => (hval j hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hfit)
      (fun m _ _ => mass_nonneg n m)

private theorem site_of_mass {n m : ℕ} (hm : m ∈ Icc 1 n)
    (hl : n < Nat.lcm 6 m) (hq : n / m ∈ Icc 1 4) :
    m ∈ window n n (n/m) := by
  obtain ⟨mp, mn⟩ := mem_Icc.mp hm
  let q := n / m
  have qpos : 0 < q := (mem_Icc.mp hq).1
  have upper : m ≤ n / q := (Nat.le_div_iff_mul_le qpos).mpr (by simpa [q] using Nat.mul_div_le n m)
  have lower : n / (q+1) < m := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self q)
  have no6 : ¬ 6 ∣ m := by
    intro h
    have := Nat.le_of_dvd mp (Nat.lcm_dvd h (dvd_refl m))
    omega
  have no3 (h : 2 ≤ q) : ¬ 3 ∣ m := by
    rintro ⟨k, rfl⟩
    have div6 : 6 ∣ 2*(3*k) := ⟨k, by omega⟩
    have h1 := Nat.le_of_dvd (by omega : 0 < 2*(3*k))
      (Nat.lcm_dvd div6 (dvd_mul_left (3*k) 2))
    have h2 := (Nat.le_div_iff_mul_le mp).mp h
    omega
  have no2 (h : 3 ≤ q) : ¬ 2 ∣ m := by
    rintro ⟨k, rfl⟩
    have div6 : 6 ∣ 3*(2*k) := ⟨k, by omega⟩
    have h1 := Nat.le_of_dvd (by omega : 0 < 3*(2*k))
      (Nat.lcm_dvd div6 (dvd_mul_left (2*k) 3))
    have h2 := (Nat.le_div_iff_mul_le mp).mp h
    omega
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨lower,upper⟩, ?_⟩
  change m % 6 ∈ allowedResidues q
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt qpos) with he | he
  · have hz := (Nat.dvd_iff_mod_eq_zero.not.mp no6)
    simp [allowedResidues, ← he]
    omega
  · have hz := (Nat.dvd_iff_mod_eq_zero.not.mp (no3 he))
    have hnot : q ≠ 1 := by omega
    by_cases h : q = 2
    · simp [allowedResidues, h]
      omega
    · have ht := (Nat.dvd_iff_mod_eq_zero.not.mp (no2 (by omega)))
      simp [allowedResidues, h, hnot]
      omega

private theorem mass_le_budget (n : ℕ) :
    (∑ m ∈ Icc 1 n, mass n m) ≤ budget n n / 6 := by
  have hsub (q : ℕ) (hq : q ∈ Icc 1 4) : window n n q ⊆ Icc 1 n := by
    intro m hm
    have hi := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hi.1, hi.2.trans (Nat.div_le_self _ _)⟩
  unfold budget
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ m ∈ Icc 1 n, ∑ q ∈ Icc 1 4,
          if m ∈ window n n q then (coefficient q : ℚ) / m / 6 else 0 := by
      apply sum_le_sum
      intro m hm
      by_cases h : n < Nat.lcm 6 m
      · by_cases hq : n/m ∈ Icc 1 4
        · calc
            _ = (if m ∈ window n n (n/m) then
              (coefficient (n/m) : ℚ) / m / 6 else 0) := by
                rw [mass, if_pos h, if_pos (site_of_mass hm h hq), div_div, mul_comm 6]
            _ ≤ _ := single_le_sum (f := fun j =>
                if m ∈ window n n j then (coefficient j : ℚ) / m / 6 else 0)
                (fun j _ => by
                  by_cases hm : m ∈ window n n j
                  · rw [if_pos hm]
                    positivity
                  · rw [if_neg hm]) hq
        · have zeroCoeff : coefficient (n/m) = 0 := by
            simp only [mem_Icc] at hq
            unfold coefficient
            split_ifs <;> omega
          simp [mass, h, zeroCoeff]
          exact sum_nonneg fun _ _ => by split <;> positivity
      · simp [mass, h]
        exact sum_nonneg fun _ _ => by split <;> positivity
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, sum_div]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub q hq h,h⟩⟩

private def reciprocalBlock (a b r k : ℕ) : ℚ :=
  ∑ j ∈ Ico (a*k) (b*(k+1)), (1 : ℚ) / (6*j+r : ℕ)

private theorem reciprocalBlock_decreases {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 < r) (hr' : r ≤ 6) (k : ℕ) :
    reciprocalBlock a b r (k+1) ≤ reciprocalBlock a b r k := by
  have hmid : a*(k+1) ≤ b*(k+1) := Nat.mul_le_mul_right _ hab
  have hstart : a*k ≤ a*(k+1) := Nat.mul_le_mul_left _ (by omega)
  have hend : b*(k+1) ≤ b*(k+1+1) := Nat.mul_le_mul_left _ (by omega)
  have hb : 0 < b := ha.trans_le hab
  have htail :
      (∑ j ∈ Ico (b*(k+1)) (b*(k+1+1)), (1 : ℚ) / (6*j+r : ℕ)) ≤
        (1 : ℚ) / (6*(k+1) : ℕ) := by
    calc
      _ ≤ ∑ _j ∈ Ico (b*(k+1)) (b*(k+1+1)), (1 : ℚ) / (6*(b*(k+1)) : ℕ) := by
        apply sum_le_sum
        intro j hj
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by have := (mem_Ico.mp hj).1; omega : 6*(b*(k+1)) ≤ 6*j+r)
      _ = _ := by
        have card : (Ico (b*(k+1)) (b*(k+1+1))).card = b := by
          rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
        rw [sum_const, card, nsmul_eq_mul]
        push_cast
        have hb' : (b : ℚ) ≠ 0 := by positivity
        field_simp
  have hhead : (1 : ℚ) / (6*(k+1) : ℕ) ≤
      (∑ j ∈ Ico (a*k) (a*(k+1)), (1 : ℚ) / (6*j+r : ℕ)) := by
    calc
      _ = ∑ _j ∈ Ico (a*k) (a*(k+1)), (1 : ℚ) / (6*(a*(k+1)) : ℕ) := by
        have card : (Ico (a*k) (a*(k+1))).card = a := by
          rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
        rw [sum_const, card, nsmul_eq_mul]
        push_cast
        have ha' : (a : ℚ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by have := (mem_Ico.mp hj).2; omega : 6*j+r ≤ 6*(a*(k+1)))
  unfold reciprocalBlock
  rw [← sum_Ico_consecutive _ hmid hend, ← sum_Ico_consecutive _ hstart hmid]
  linarith

private def blockBudget (k : ℕ) : ℚ :=
  ∑ q ∈ Icc 1 4, ∑ r ∈ allowedResidues q,
    (coefficient q : ℚ) * reciprocalBlock (60/(q+1)) (60/q) r k

private theorem residue_bounds {q r : ℕ} (hr : r ∈ allowedResidues q) :
    0 < r ∧ r < 6 := by
  unfold allowedResidues at hr
  split_ifs at hr <;> simp_all <;> omega

private theorem budget_le_block (n : ℕ) : budget n n ≤ blockBudget (n/360) := by
  apply sum_le_sum
  intro q hq
  have hmap : ∀ m ∈ window n n q, m % 6 ∈ allowedResidues q :=
    fun _ hm => (mem_filter.mp hm).2
  rw [← sum_fiberwise_of_maps_to hmap (fun m => (coefficient q : ℚ) / m)]
  apply sum_le_sum
  intro r hr
  let s := (window n n q).filter fun m => m % 6 = r
  have ij (m : ℕ) (hm : m ∈ s) :
      m / 6 ∈ Ico ((60/(q+1))*(n/360)) ((60/q)*(n/360+1)) := by
    have hband := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    rcases mem_Icc.mp hq with ⟨hql, hqu⟩
    apply mem_Ico.mpr
    interval_cases q <;> norm_num at * <;> omega
  have inj : Set.InjOn (fun m : ℕ => m/6) s := by
    intro a ha b hb eq
    change a/6 = b/6 at eq
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  have term (m : ℕ) (hm : m ∈ s) : 6*(m/6)+r = m := by
    have eq := (mem_filter.mp hm).2
    omega
  change (∑ m ∈ s, (coefficient q : ℚ) / m) ≤ _
  rw [reciprocalBlock, Finset.mul_sum]
  calc
    _ = ∑ j ∈ s.image (fun m : ℕ => m/6),
        (coefficient q : ℚ) * ((1 : ℚ) / (6*j+r : ℕ)) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro m hm
      rw [term m hm, mul_one_div]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ij)
      (fun _ _ _ => by positivity)

private theorem blockBudget_decreases (k : ℕ) : blockBudget (k+1) ≤ blockBudget k := by
  apply sum_le_sum
  intro q hq
  have bounds : 0 < 60/(q+1) ∧ 60/(q+1) ≤ 60/q := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hq
    interval_cases q <;> decide
  apply sum_le_sum
  intro r hr
  obtain ⟨hr0, hr6⟩ := residue_bounds hr
  exact mul_le_mul_of_nonneg_left
    (reciprocalBlock_decreases bounds.1 bounds.2 hr0 hr6.le k) (by positivity)

private def rounded (c m : ℕ) : ℕ := (1000000*c + (m-1))/m

private theorem le_rounded (c m : ℕ) (hm : 0 < m) :
    (c : ℚ)/m ≤ (rounded c m : ℚ)/1000000 := by
  have hm' : (0 : ℚ) < m := by positivity
  apply (div_le_div_iff₀ hm' (by norm_num)).mpr
  have h := Nat.div_add_mod (1000000*c + (m-1)) m
  have hmod := Nat.mod_lt (1000000*c + (m-1)) hm
  have hle : c*1000000 ≤ (rounded c m)*m := by
    unfold rounded
    rw [Nat.mul_comm ((1000000*c + (m-1))/m)]
    omega
  exact_mod_cast hle

private def roundedBlock (k : ℕ) : ℕ :=
  ∑ q ∈ Icc 1 4, ∑ r ∈ allowedResidues q,
    ∑ j ∈ Ico ((60/(q+1))*k) ((60/q)*(k+1)), rounded (coefficient q) (6*j+r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem blockBase : roundedBlock 14 ≤ 5000000 := by
  decide +kernel

private theorem block_row_le_rounded (c a b r k : ℕ) (hr : 0 < r) :
    (c : ℚ) * reciprocalBlock a b r k ≤
      ((∑ j ∈ Ico (a*k) (b*(k+1)), rounded c (6*j+r) : ℕ) : ℚ)/1000000 := by
  unfold reciprocalBlock
  rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro j _
  rw [mul_one_div]
  exact le_rounded _ _ (by omega)

private theorem block_le_rounded (k : ℕ) :
    blockBudget k ≤ (roundedBlock k : ℚ)/1000000 := by
  unfold blockBudget roundedBlock
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro q _
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro r hr
  exact block_row_le_rounded _ _ _ _ _ (residue_bounds hr).1

private theorem rounded_bound_to_rat {u : ℕ} (h : u ≤ 5000000) :
    (u : ℚ)/1000000 ≤ 5 := by
  have h' : (u : ℚ) ≤ 5000000 := by exact_mod_cast h
  linarith

private theorem blockBound (k : ℕ) (hk : 14 ≤ k) : blockBudget k ≤ 5 := by
  induction k, hk using Nat.le_induction with
  | base => exact (block_le_rounded 14).trans (rounded_bound_to_rat blockBase)
  | succ k _ ih => exact (blockBudget_decreases k).trans ih

private def roundedWindow (lo hi : ℕ) : ℕ :=
  ∑ q ∈ Icc 1 4, ∑ m ∈ window lo hi q, rounded (coefficient q) m

private theorem window_le_rounded (lo hi : ℕ) :
    budget lo hi ≤ (roundedWindow lo hi : ℚ)/1000000 := by
  unfold budget roundedWindow
  push_cast
  simp only [Finset.sum_div]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro m hm
  exact le_rounded _ _ ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1)

private theorem budget_le_window {lo hi n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) :
    budget n n ≤ budget lo hi := by
  apply sum_le_sum
  intro q _
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨band, res⟩ := mem_filter.mp hm
    obtain ⟨lower, upper⟩ := mem_Ioc.mp band
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_le_div_right hlo).trans_lt lower, upper.trans (Nat.div_le_div_right hhi)⟩,res⟩
  · intro m _ _
    positivity

private def finiteWindows : List (ℕ × ℕ) :=
  [
    (36, 38), (39, 42), (43, 45), (46, 50), (51, 54),
    (55, 58), (59, 63), (64, 68), (69, 75), (76, 81),
    (82, 88), (89, 94), (95, 103), (104, 111), (112, 120),
    (121, 128), (129, 139), (140, 151), (152, 164), (165, 177),
    (178, 193), (194, 207), (208, 223), (224, 241), (242, 259),
    (260, 279), (280, 301), (302, 324), (325, 348), (349, 374),
    (375, 403), (404, 435), (436, 469), (470, 504), (505, 541),
    (542, 580), (581, 625), (626, 673), (674, 723), (724, 777),
    (778, 837), (838, 901), (902, 968), (969, 1041), (1042, 1120),
    (1121, 1203), (1204, 1294), (1295, 1393), (1394, 1497), (1498, 1611),
    (1612, 1731), (1732, 1861), (1862, 2000), (2001, 2150), (2151, 2310),
    (2311, 2484), (2485, 2668), (2669, 2868), (2869, 3081), (3082, 3313),
    (3314, 3560), (3561, 3828), (3829, 4113), (4114, 4420), (4421, 4749),
    (4750, 5039)
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem finiteWindowBound :
    ∀ ab ∈ finiteWindows.toFinset, roundedWindow ab.1 ab.2 ≤ 5000000 := by
  decide +kernel

private def contiguous (hi : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => decide (hi < lo)
  | lo, ab :: tail => decide (lo = ab.1) && contiguous hi (ab.2+1) tail

private theorem locate_window {hi n : ℕ} (windows : List (ℕ × ℕ)) {lo : ℕ}
    (h : contiguous hi lo windows = true) (lower : lo ≤ n) (upper : n ≤ hi) :
    ∃ ab ∈ windows, ab.1 ≤ n ∧ n ≤ ab.2 := by
  induction windows generalizing lo with
  | nil =>
    simp [contiguous] at h
    omega
  | cons ab tail ih =>
    simp only [contiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases fits : n ≤ ab.2
    · exact ⟨ab, by simp, h.1 ▸ lower, fits⟩
    · obtain ⟨cd, hc, hcl, hch⟩ := ih h.2 (by omega)
      exact ⟨cd, List.mem_cons_of_mem _ hc, hcl, hch⟩

private theorem finiteWindowsCover {n : ℕ} (hn : n ∈ Icc 36 5039) :
    ∃ ab ∈ finiteWindows.toFinset, ab.1 ≤ n ∧ n ≤ ab.2 := by
  have h : contiguous 5039 36 finiteWindows = true := by decide +kernel
  obtain ⟨ab, hm, hlo, hhi⟩ := locate_window finiteWindows h
    (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  exact ⟨ab, by simpa using hm, hlo, hhi⟩

private theorem sixBudget_bound {n : ℕ} (hn : 36 ≤ n) : budget n n ≤ 5 := by
  by_cases large : 5040 ≤ n
  · exact (budget_le_block n).trans (blockBound (n/360) (by omega))
  obtain ⟨ab, mem, hlo, hhi⟩ :=
    finiteWindowsCover (mem_Icc.mpr ⟨hn, by omega⟩)
  have hb := (budget_le_window hlo hhi).trans (window_le_rounded ab.1 ab.2)
  exact hb.trans (rounded_bound_to_rat (finiteWindowBound ab mem))

/-- A four-band divisor cover works for every threshold at least 36
when six belongs to the admissible family. -/
theorem six_mem_reciprocal_le_one {n : ℕ} {A : Finset ℕ}
    (hn : 36 ≤ n) (hA : IsLcmFree n A) (h6 : 6 ∈ A) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have bound := reciprocal_sum_le_divisor_cover n (A.erase 6) (mass n)
    (fun _ ha _ hb ne => hA.2 (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne)
    (fun m _ => mass_nonneg n m)
    (fun a ha => by
      obtain ⟨ne, mem⟩ := mem_erase.mp ha
      obtain ⟨pos, le⟩ := mem_Icc.mp (hA.1 mem)
      exact cover_term pos le (hA.2 h6 mem ne.symm))
  have budget := (mass_le_budget n).trans
    (div_le_div_of_nonneg_right (sixBudget_bound hn) (by norm_num : (0 : ℚ) ≤ 6))
  rw [← Finset.sum_erase_add A (fun a => (1 : ℚ)/a) h6]
  linarith


private theorem upper_multiple_eq {n u x : ℕ}
    (above : n/2 < u) (pos : 0 < x) (le : x ≤ n) (dvd : u ∣ x) : x = u := by
  obtain ⟨j, rfl⟩ := dvd
  have jpos : 0 < j := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
  have jlt : j < 2 := by
    by_contra! h
    have := (Nat.mul_le_mul_left u h).trans le
    omega
  have : j = 1 := by omega
  simp [this]

/-- Filling all compatible upper-half integers preserves LCM separation. -/
theorem dolcruz_upper_completion {n : ℕ} {B : Finset ℕ}
    (hB : IsLcmFree n B) :
    IsLcmFree n (B ∪ ((Icc (n/2+1) n).filter fun m => ∀ b ∈ B, ¬ b ∣ m)) := by
  let U := (Icc (n/2+1) n).filter fun m => ∀ b ∈ B, ¬ b ∣ m
  change IsLcmFree n (B ∪ U)
  have up (u : ℕ) (hu : u ∈ U) : n/2 < u ∧ u ≤ n ∧ ∀ b ∈ B, ¬ b ∣ u := by
    obtain ⟨⟨lo, hi⟩, avoid⟩ := (mem_Icc.mp (mem_filter.mp hu).1), (mem_filter.mp hu).2
    exact ⟨by omega, hi, avoid⟩
  have posB (b : ℕ) (hb : b ∈ B) : 0 < b := (mem_Icc.mp (hB.1 hb)).1
  have large (u : ℕ) (hu : u ∈ U) (a : ℕ) (ha : 0 < a) (avoid : ¬ a ∣ u) :
      n < Nat.lcm a u := by
    by_contra! fit
    have high := (up u hu).1
    have pos : 0 < Nat.lcm a u :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.ne' (by omega : u ≠ 0))
    have eq := upper_multiple_eq high pos fit (Nat.dvd_lcm_right a u)
    exact avoid (eq ▸ Nat.dvd_lcm_left a u)
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact hB.1 ha
    · obtain ⟨lo, hi, _⟩ := up a ha
      exact mem_Icc.mpr ⟨by omega, hi⟩
  · intro a ha b hb different
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hB.2 ha hb different
    · exact large b hb a (posB a ha) ((up b hb).2.2 a ha)
    · rw [Nat.lcm_comm]
      exact large a ha b (posB b hb) ((up a ha).2.2 b hb)
    · have ha' := up a ha
      have hb' := up b hb
      exact large b hb a (by omega) (fun dv => different (upper_multiple_eq ha'.1
        (by omega) hb'.2.1 dv).symm)

/-- Dolcruz's exact H2 inequality for every lower-half family containing six. -/
theorem dolcruz_h2_of_six (n : ℕ) (B : Finset ℕ) (hB : IsLcmFree n B)
    (band : ∀ b ∈ B, 6 ≤ b ∧ b ≤ n/2) (small : ∃ a ∈ B, a*a ≤ n) (six : 6 ∈ B) :
    ∑ a ∈ B, (1 : ℚ)/a +
      ∑ m ∈ (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ)/m ≤ 1 := by
  obtain ⟨a, ha, sq⟩ := small
  have hn : 36 ≤ n := (Nat.mul_le_mul (band a ha).1 (band a ha).1).trans sq
  let U := (Icc (n/2+1) n).filter fun m => ∀ b ∈ B, ¬ b ∣ m
  have disjoint : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro b hb hu
    have lo := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi := (band b hb).2
    omega
  have result := six_mem_reciprocal_le_one hn (dolcruz_upper_completion hB) (mem_union.mpr (Or.inl six) : 6 ∈ B ∪ U)
  rw [sum_union disjoint] at result
  exact result


end Erdos542

-- Credit: @mrnato255
namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1

open Finset Erdos542

set_option maxHeartbeats 3000000 in
private theorem bound_full {n : ℕ}
    (hyp : ∀ B : Finset ℕ, IsLcmFree n B → (∀ b ∈ B, 6 ≤ b ∧ b ≤ n/2) →
      (∃ a ∈ B, a*a ≤ n) → ∑ b ∈ B, (1 : ℚ)/b +
        ∑ m ∈ (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m),
          (1 : ℚ)/m ≤ 1)
    {A : Finset ℕ} (hA : IsLcmFree n A) (minimum : ∀ a ∈ A, 6 ≤ a)
    (small : ∃ a ∈ A, a*a ≤ n) : ∑ a ∈ A, (1 : ℚ)/a ≤ 1 := by
  let B := A.filter fun b => b ≤ n/2
  have hsub : B ⊆ A := filter_subset _ _
  have hB : IsLcmFree n B :=
    ⟨hsub.trans hA.1, fun _ ha _ hb ne => hA.2 (hsub ha) (hsub hb) ne⟩
  obtain ⟨a, ha, sq⟩ := small
  have twice : 2*a ≤ n := by
    have h := minimum a ha
    nlinarith
  have smallB : ∃ a ∈ B, a*a ≤ n :=
    ⟨a, mem_filter.mpr ⟨ha, by omega⟩, sq⟩
  have htop : A.filter (fun m => ¬ m ≤ n/2) ⊆
      (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m) := by
    intro m hm
    obtain ⟨hmA, high⟩ := mem_filter.mp hm
    have bounds := mem_Icc.mp (hA.1 hmA)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, bounds.2⟩, ?_⟩
    intro b hb dvd
    have ne : b ≠ m := fun eq => high (eq ▸ (mem_filter.mp hb).2)
    have fit := Nat.le_of_dvd bounds.1 (Nat.lcm_dvd dvd (dvd_refl m))
    exact not_lt_of_ge (fit.trans bounds.2) (hA.2 (hsub hb) hmA ne)
  have tail :
      (∑ m ∈ A.filter (fun m => ¬ m ≤ n/2), (1 : ℚ)/m) ≤
      ∑ m ∈ (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ)/m :=
    sum_le_sum_of_subset_of_nonneg htop (fun _ _ _ => by positivity)
  rw [← sum_filter_add_sum_filter_not A (fun m => m ≤ n/2) (fun a => (1 : ℚ)/a)]
  exact (add_le_add le_rfl tail).trans
    (hyp B hB (fun b hb => ⟨minimum b (hsub hb), (mem_filter.mp hb).2⟩) smallB)

/-- The distinguished member is exactly the square root of the threshold. -/
def H1 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 7 ≤ b ∧ b ≤ n/2) → (∃ a ∈ B, a*a = n) →
    ∑ b ∈ B, (1 : ℚ)/b +
      ∑ m ∈ (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ)/m ≤ 1

/-- In the strict case the threshold itself is present in the completion
of a least counterexample, so none of the lower-half members divides it. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), IsLcmFree n B →
    (∀ b ∈ B, 7 ≤ b ∧ b ≤ n/2) → (∃ a ∈ B, a*a < n) →
    (∀ b ∈ B, ¬ b ∣ n) →
    ∑ b ∈ B, (1 : ℚ)/b +
      ∑ m ∈ (Icc (n/2+1) n).filter (fun m => ∀ b ∈ B, ¬ b ∣ m), (1 : ℚ)/m ≤ 1

section

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hB band small
    by_cases six : 6 ∈ B
    · exact dolcruz_h2_of_six n B hB band small six
    have minB : ∀ b ∈ B, 7 ≤ b ∧ b ≤ n/2 := by
      intro b hb
      have h := band b hb
      have ne : b ≠ 6 := fun eq => six (eq ▸ hb)
      exact ⟨by omega,h.2⟩
    by_cases square : ∃ a ∈ B, a*a = n
    · exact h1 n B hB minB square
    obtain ⟨a, ha, sq⟩ := small
    have strict : a*a < n := lt_of_le_of_ne sq (fun eq => square ⟨a,ha,eq⟩)
    by_cases endpoint : ∀ b ∈ B, ¬ b ∣ n
    · exact h2 n B hB minB ⟨a,ha,strict⟩ endpoint
    let U := (Icc (n/2+1) n).filter fun m => ∀ b ∈ B, ¬ b ∣ m
    let A := B ∪ U
    have free : IsLcmFree n A := dolcruz_upper_completion hB
    have npos : 0 < n := by omega
    have noEnd : n ∉ A := by
      intro hm
      rcases mem_union.mp hm with hb | hu
      · have := (band n hb).2
        omega
      · exact endpoint (mem_filter.mp hu).2
    have old : IsLcmFree (n-1) A := by
      refine ⟨?_, fun _ hx _ hy ne => (Nat.sub_le n 1).trans_lt (free.2 hx hy ne)⟩
      intro x hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp (free.1 hx)
      have ne : x ≠ n := fun eq => noEnd (eq ▸ hx)
      exact mem_Icc.mpr ⟨lo,by omega⟩
    have minA : ∀ b ∈ A, 6 ≤ b := by
      intro b hb
      rcases mem_union.mp hb with hb | hu
      · exact (band b hb).1
      · have lo := (mem_Icc.mp (mem_filter.mp hu).1).1
        have h := (band a ha).1
        have hn : 36 ≤ n := (Nat.mul_le_mul h h).trans sq
        omega
    have res := bound_full (ih (n-1) (by omega)) old minA
      ⟨a, mem_union.mpr (Or.inl ha), by omega⟩
    have disjoint : Disjoint B U := by
      apply Finset.disjoint_left.mpr
      intro b hb hu
      have lo := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hi := (band b hb).2
      omega
    change (∑ b ∈ B ∪ U, (1 : ℚ)/b) ≤ 1 at res
    rw [sum_union disjoint] at res
    exact res

end

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R1
