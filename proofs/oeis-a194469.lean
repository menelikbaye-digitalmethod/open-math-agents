import OMAStatements.S_oeis_a194469

namespace OMA.P_oeis_a194469

lemma fract_half_add_sub (u : ℝ) :
    Int.fract ((1 : ℝ) / 2 + u) - Int.fract u =
      if Even ⌊2 * u⌋ then (1 : ℝ) / 2 else -((1 : ℝ) / 2) := by
  set q : ℤ := ⌊u⌋
  have hq_le : (q : ℝ) ≤ u := Int.floor_le u
  have hq_lt : u < (q : ℝ) + 1 := Int.lt_floor_add_one u
  have hf : Int.fract u = u - q := rfl
  by_cases h : u - q < 1 / 2
  · have hfl2 : ⌊2 * u⌋ = 2 * q := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfl1 : ⌊(1 : ℝ) / 2 + u⌋ = q := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hev : Even (2 * q) := ⟨q, by ring⟩
    rw [hfl2, if_pos hev, Int.fract, hfl1, hf]
    ring
  · push_neg at h
    have hfl2 : ⌊2 * u⌋ = 2 * q + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfl1 : ⌊(1 : ℝ) / 2 + u⌋ = q + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hodd : ¬ Even (2 * q + 1) := by
      rintro ⟨k, hk⟩
      omega
    rw [hfl2, if_neg hodd, Int.fract, hfl1, hf]
    push_cast
    ring

noncomputable def signFloor (x : ℝ) (k : ℕ) : ℤ :=
  if Even ⌊(k : ℝ) * x⌋ then 1 else -1

noncomputable def S (x : ℝ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, signFloor x k

lemma S_zero (x : ℝ) : S x 0 = 0 := by
  simp [S]

lemma S_succ (x : ℝ) (n : ℕ) : S x (n + 1) = S x n + signFloor x (n + 1) := by
  unfold S
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

lemma S_sub_eq_sum (x : ℝ) {u v : ℕ} (huv : u ≤ v) :
    S x v - S x u = ∑ k ∈ Finset.Icc (u + 1) v, signFloor x k := by
  unfold S
  have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) v) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 u ∪ Finset.Icc (u + 1) v = Finset.Icc 1 v := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsum : ∑ k ∈ Finset.Icc 1 v, signFloor x k =
      (∑ k ∈ Finset.Icc 1 u, signFloor x k) + ∑ k ∈ Finset.Icc (u + 1) v, signFloor x k := by
    rw [← hunion, Finset.sum_union hdisj]
  linarith

lemma not_isSquare_sq_add_one (a : ℕ) (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  by_cases h : r ≤ a
  · have : r * r ≤ a * a := Nat.mul_le_mul h h
    nlinarith
  · have : a + 1 ≤ r := by omega
    have : (a + 1) * (a + 1) ≤ r * r := Nat.mul_le_mul this this
    nlinarith

lemma nat_mul_sqrt_sq_add_one_ne (a : ℕ) (ha : 1 ≤ a) (q p : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) ≠ (p : ℝ) := by
  intro heq
  have hsq : ((q : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) ^ 2 = (p : ℝ) ^ 2 := by
    rw [heq]
  have hnonneg : (0 : ℝ) ≤ ((a ^ 2 + 1 : ℕ) : ℝ) := by positivity
  rw [mul_pow, Real.sq_sqrt hnonneg] at hsq
  have hnat : q ^ 2 * (a ^ 2 + 1) = p ^ 2 := by
    exact_mod_cast hsq
  have hdvd2 : q ^ 2 ∣ p ^ 2 := ⟨a ^ 2 + 1, hnat.symm⟩
  have hdvd : q ∣ p := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
  rcases hdvd with ⟨t, rfl⟩
  have hq2pos : 0 < q ^ 2 := by positivity
  have hmul : q ^ 2 * (a ^ 2 + 1) = q ^ 2 * t ^ 2 := by
    calc q ^ 2 * (a ^ 2 + 1) = (q * t) ^ 2 := hnat
    _ = q ^ 2 * t ^ 2 := by ring
  have hsq_eq : a ^ 2 + 1 = t ^ 2 := Nat.eq_of_mul_eq_mul_left hq2pos hmul
  exact not_isSquare_sq_add_one a ha ⟨t, by simpa [pow_two] using hsq_eq⟩

section FixedA

variable (a : ℕ) (ha : 1 ≤ a)

noncomputable def rVal (a : ℕ) : ℝ := Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)
noncomputable def xVal (a : ℕ) : ℝ := 2 * (rVal a - (a : ℝ))
noncomputable def yVal (a : ℕ) : ℝ := xVal a / 4
noncomputable def cSeq (a : ℕ) (j : ℕ) : ℕ := Nat.floor ((j : ℝ) / xVal a)
noncomputable def dSeq (a : ℕ) (j : ℕ) : ℕ := Nat.floor ((j : ℝ) * yVal a)

lemma rVal_sq (a : ℕ) : (rVal a) ^ 2 = (a : ℝ) ^ 2 + 1 := by
  unfold rVal
  have h0 : (0 : ℝ) ≤ ((a ^ 2 + 1 : ℕ) : ℝ) := by positivity
  rw [Real.sq_sqrt h0]
  push_cast
  ring

lemma rVal_gt_a (a : ℕ) : (a : ℝ) < rVal a := by
  have hsq := rVal_sq a
  have hr0 : 0 ≤ rVal a := Real.sqrt_nonneg _
  nlinarith

lemma xVal_pos (a : ℕ) : 0 < xVal a := by
  unfold xVal
  linarith [rVal_gt_a a]

lemma xVal_lt_one (a : ℕ) (ha : 1 ≤ a) : xVal a < 1 := by
  unfold xVal
  have hsq := rVal_sq a
  have hr0 : 0 ≤ rVal a := Real.sqrt_nonneg _
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  nlinarith

lemma yVal_pos (a : ℕ) : 0 < yVal a := by
  unfold yVal
  linarith [xVal_pos a]

lemma yVal_lt_one (a : ℕ) (ha : 1 ≤ a) : yVal a < 1 := by
  unfold yVal
  linarith [xVal_lt_one a ha]

lemma inv_xVal (a : ℕ) : 1 / xVal a = (a : ℝ) + yVal a := by
  have hx : xVal a ≠ 0 := ne_of_gt (xVal_pos a)
  rw [div_eq_iff hx]
  unfold yVal xVal
  have hsq := rVal_sq a
  nlinarith

lemma inv_yVal (a : ℕ) : 1 / yVal a = 4 * (a : ℝ) + xVal a := by
  have hy : yVal a ≠ 0 := ne_of_gt (yVal_pos a)
  rw [div_eq_iff hy]
  unfold yVal xVal
  have hsq := rVal_sq a
  nlinarith

lemma mul_xVal_ne_nat (a : ℕ) (ha : 1 ≤ a) (k j : ℕ) (hj : 1 ≤ j) :
    (k : ℝ) * xVal a ≠ (j : ℝ) := by
  intro heq
  by_cases hk : k = 0
  · subst hk
    simp at heq
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  · have h2k : 1 ≤ 2 * k := by omega
    have hmain : ((2 * k : ℕ) : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) = ((2 * k * a + j : ℕ) : ℝ) := by
      unfold xVal rVal at heq
      push_cast at heq ⊢
      linarith
    exact nat_mul_sqrt_sq_add_one_ne a ha (2 * k) (2 * k * a + j) h2k hmain

lemma mul_yVal_ne_nat (a : ℕ) (ha : 1 ≤ a) (j m : ℕ) (hm : 1 ≤ m) :
    (j : ℝ) * yVal a ≠ (m : ℝ) := by
  intro heq
  by_cases hj : j = 0
  · subst hj
    simp at heq
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · have hj1 : 1 ≤ j := by omega
    have hmain : (j : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) = ((j * a + 2 * m : ℕ) : ℝ) := by
      unfold yVal xVal rVal at heq
      push_cast at heq ⊢
      linarith
    exact nat_mul_sqrt_sq_add_one_ne a ha j (j * a + 2 * m) hj1 hmain

lemma cSeq_zero (a : ℕ) : cSeq a 0 = 0 := by
  simp [cSeq]

lemma dSeq_zero (a : ℕ) : dSeq a 0 = 0 := by
  simp [dSeq]

lemma cSeq_eq_add_dSeq (a : ℕ) (j : ℕ) : cSeq a j = j * a + dSeq a j := by
  unfold cSeq dSeq
  have hy := yVal_pos a
  have hdiv : (j : ℝ) / xVal a = ((j * a : ℕ) : ℝ) + (j : ℝ) * yVal a := by
    have h1 := inv_xVal a
    have h2 : (j : ℝ) / xVal a = (j : ℝ) * (1 / xVal a) := by ring
    rw [h2, h1]
    push_cast
    ring
  rw [hdiv]
  have hy0 : 0 ≤ (j : ℝ) * yVal a := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  have hfl1 := Nat.floor_le hy0
  have hfl2 := Nat.lt_floor_add_one ((j : ℝ) * yVal a)
  push_cast
  constructor <;> linarith

lemma dSeq_mono (a : ℕ) (j : ℕ) : dSeq a j ≤ dSeq a (j + 1) := by
  unfold dSeq
  apply Nat.floor_mono
  have hy := yVal_pos a
  push_cast
  linarith

lemma dSeq_succ_le (a : ℕ) (ha : 1 ≤ a) (j : ℕ) : dSeq a (j + 1) ≤ dSeq a j + 1 := by
  unfold dSeq
  have hy := yVal_pos a
  have hy1 := yVal_lt_one a ha
  have hy0 : 0 ≤ (j : ℝ) * yVal a := by positivity
  have hlt : ((j + 1 : ℕ) : ℝ) * yVal a < ((Nat.floor ((j : ℝ) * yVal a) + 2 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((j : ℝ) * yVal a)
    push_cast
    linarith
  have hle : Nat.floor (((j + 1 : ℕ) : ℝ) * yVal a) < Nat.floor ((j : ℝ) * yVal a) + 2 :=
    (Nat.floor_lt (by positivity)).mpr hlt
  omega

lemma cSeq_strictMono_step (a : ℕ) (ha : 1 ≤ a) (j : ℕ) : cSeq a j < cSeq a (j + 1) := by
  rw [cSeq_eq_add_dSeq, cSeq_eq_add_dSeq]
  have hd := dSeq_mono a j
  nlinarith

lemma floor_kx_eq_iff (a : ℕ) (ha : 1 ≤ a) {k j : ℕ} (hk : 1 ≤ k) :
    ⌊(k : ℝ) * xVal a⌋ = (j : ℤ) ↔ cSeq a j < k ∧ k ≤ cSeq a (j + 1) := by
  have hx := xVal_pos a
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (j : ℝ) / xVal a ≤ (k : ℝ) := (div_le_iff₀ hx).mpr (by exact_mod_cast h1)
    have h2' : (k : ℝ) < ((j + 1 : ℕ) : ℝ) / xVal a := (lt_div_iff₀ hx).mpr (by push_cast at h2 ⊢; exact h2)
    constructor
    · by_cases hj : j = 0
      · subst hj
        rw [cSeq_zero]
        omega
      · have hj1 : 1 ≤ j := by omega
        have hne : (k : ℝ) * xVal a ≠ (j : ℝ) := mul_xVal_ne_nat a ha k j hj1
        have hlt : (j : ℝ) / xVal a < (k : ℝ) := by
          rcases lt_or_eq_of_le h1' with hlt | heq
          · exact hlt
          · exfalso
            apply hne
            have := (div_eq_iff (ne_of_gt hx)).mp heq
            linarith
        exact (Nat.floor_lt (by positivity)).mpr hlt
    · exact Nat.le_floor (le_of_lt h2')
  · rintro ⟨h1, h2⟩
    have h2' : (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / xVal a :=
      le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity))
    have h2_strict : (k : ℝ) * xVal a < (j : ℝ) + 1 := by
      have hmul : (k : ℝ) * xVal a ≤ ((j + 1 : ℕ) : ℝ) := (le_div_iff₀ hx).mp h2'
      have hne : (k : ℝ) * xVal a ≠ ((j + 1 : ℕ) : ℝ) := mul_xVal_ne_nat a ha k (j + 1) (by omega)
      have hlt := lt_of_le_of_ne hmul hne
      push_cast at hlt
      exact hlt
    have h1' : (j : ℝ) ≤ (k : ℝ) * xVal a := by
      have hlt : (j : ℝ) / xVal a < (k : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((j : ℝ) / xVal a)
        have hkc : (cSeq a j + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        unfold cSeq at hkc
        linarith
      exact le_of_lt ((div_lt_iff₀ hx).mp hlt)
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2_strict⟩

lemma signFloor_on_block (a : ℕ) (ha : 1 ≤ a) (j k : ℕ)
    (hk1 : cSeq a j < k) (hk2 : k ≤ cSeq a (j + 1)) :
    signFloor (xVal a) k = if Even j then 1 else -1 := by
  have hkpos : 1 ≤ k := by omega
  have hfl : ⌊(k : ℝ) * xVal a⌋ = (j : ℤ) :=
    (floor_kx_eq_iff a ha hkpos).mpr ⟨hk1, hk2⟩
  unfold signFloor
  rw [hfl]
  have hev : Even (j : ℤ) ↔ Even j := Int.even_coe_nat j
  by_cases h : Even j
  · rw [if_pos (hev.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]

lemma S_cSeq_step (a : ℕ) (ha : 1 ≤ a) (j : ℕ) :
    S (xVal a) (cSeq a (j + 1)) - S (xVal a) (cSeq a j) =
      (if Even j then (1 : ℤ) else -1) * ((cSeq a (j + 1) : ℤ) - (cSeq a j : ℤ)) := by
  have hle : cSeq a j ≤ cSeq a (j + 1) := le_of_lt (cSeq_strictMono_step a ha j)
  rw [S_sub_eq_sum (xVal a) hle]
  have hcongr : ∑ k ∈ Finset.Icc (cSeq a j + 1) (cSeq a (j + 1)), signFloor (xVal a) k =
      ∑ _k ∈ Finset.Icc (cSeq a j + 1) (cSeq a (j + 1)), (if Even j then (1 : ℤ) else -1) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact signFloor_on_block a ha j k (by omega) hk.2
  rw [hcongr, Finset.sum_const, Nat.card_Icc]
  have hsub : cSeq a (j + 1) + 1 - (cSeq a j + 1) = cSeq a (j + 1) - cSeq a j := by omega
  rw [hsub, nsmul_eq_mul, mul_comm]
  have hcast : ((cSeq a (j + 1) - cSeq a j : ℕ) : ℤ) = (cSeq a (j + 1) : ℤ) - (cSeq a j : ℤ) :=
    Nat.cast_sub hle
  rw [hcast]

lemma S_cSeq_even (a : ℕ) (ha : 1 ≤ a) (r : ℕ) :
    S (xVal a) (cSeq a (2 * r)) =
      ∑ j ∈ Finset.range (2 * r),
        (if Even j then (1 : ℤ) else -1) * ((dSeq a (j + 1) : ℤ) - (dSeq a j : ℤ)) := by
  induction r with
  | zero =>
    simp [cSeq_zero, S_zero]
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [h2]
    have hstep1 := S_cSeq_step a ha (2 * r)
    have hstep2 := S_cSeq_step a ha (2 * r + 1)
    have hev1 : Even (2 * r) := ⟨r, by ring⟩
    have hodd2 : ¬ Even (2 * r + 1) := by
      rintro ⟨k, hk⟩
      omega
    rw [if_pos hev1] at hstep1
    rw [if_neg hodd2] at hstep2
    have hsum_range :
        ∑ j ∈ Finset.range (2 * r + 2),
          (if Even j then (1 : ℤ) else -1) * ((dSeq a (j + 1) : ℤ) - (dSeq a j : ℤ)) =
        (∑ j ∈ Finset.range (2 * r),
          (if Even j then (1 : ℤ) else -1) * ((dSeq a (j + 1) : ℤ) - (dSeq a j : ℤ))) +
          ((dSeq a (2 * r + 1) : ℤ) - (dSeq a (2 * r) : ℤ)) -
          ((dSeq a (2 * r + 2) : ℤ) - (dSeq a (2 * r + 1) : ℤ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, if_pos hev1, if_neg hodd2]
      ring
    rw [hsum_range, ← ih]
    have hc0 := cSeq_eq_add_dSeq a (2 * r)
    have hc1 := cSeq_eq_add_dSeq a (2 * r + 1)
    have hc2 := cSeq_eq_add_dSeq a (2 * r + 2)
    have hc0Z : (cSeq a (2 * r) : ℤ) = (2 * r : ℤ) * a + dSeq a (2 * r) := by exact_mod_cast hc0
    have hc1Z : (cSeq a (2 * r + 1) : ℤ) = (2 * r + 1 : ℤ) * a + dSeq a (2 * r + 1) := by exact_mod_cast hc1
    have hc2Z : (cSeq a (2 * r + 2) : ℤ) = (2 * r + 2 : ℤ) * a + dSeq a (2 * r + 2) := by exact_mod_cast hc2
    linarith

lemma sum_dSeq_eq_S (a : ℕ) (ha : 1 ≤ a) (J : ℕ) :
    ∑ j ∈ Finset.range J,
      (if Even j then (1 : ℤ) else -1) * ((dSeq a (j + 1) : ℤ) - (dSeq a j : ℤ)) =
      S (xVal a) (dSeq a J) := by
  induction J with
  | zero =>
    simp [dSeq_zero, S_zero]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have hle := dSeq_mono a J
    have hle1 := dSeq_succ_le a ha J
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]
      ring
    · have hsucc : dSeq a (J + 1) = dSeq a J + 1 := by omega
      set m : ℕ := dSeq a J + 1
      have hm1 : 1 ≤ m := by omega
      have hdiff : ((dSeq a (J + 1) : ℤ) - (dSeq a J : ℤ)) = 1 := by
        rw [hsucc]
        simp only [m]
        push_cast
        ring
      rw [hdiff, mul_one, hsucc, S_succ]
      -- Show (if Even J then 1 else -1) = signFloor (xVal a) m
      have hy := yVal_pos a
      have hJy_lt_m : (J : ℝ) * yVal a < (m : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((J : ℝ) * yVal a)
        have : (m : ℝ) = (dSeq a J : ℝ) + 1 := by
          simp only [m]
          push_cast
          ring
        rw [this]
        exact hfl
      have hm_le_J1y : (m : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * yVal a := by
        have hfl := Nat.floor_le (show 0 ≤ ((J + 1 : ℕ) : ℝ) * yVal a by positivity)
        have : (m : ℝ) = (dSeq a (J + 1) : ℝ) := by exact_mod_cast hsucc.symm
        rw [this]
        exact hfl
      have hm_lt_J1y : (m : ℝ) < ((J + 1 : ℕ) : ℝ) * yVal a := by
        rcases lt_or_eq_of_le hm_le_J1y with h | h
        · exact h
        · exfalso
          exact mul_yVal_ne_nat a ha (J + 1) m hm1 h.symm
      have hinv := inv_yVal a
      have hJ_lt : (J : ℝ) < (m : ℝ) * (4 * (a : ℝ) + xVal a) := by
        have h1 : (J : ℝ) < (m : ℝ) / yVal a := (lt_div_iff₀ hy).mpr hJy_lt_m
        have h2 : (m : ℝ) / yVal a = (m : ℝ) * (1 / yVal a) := by ring
        rw [h2, hinv] at h1
        exact h1
      have h_lt_J1 : (m : ℝ) * (4 * (a : ℝ) + xVal a) < (J : ℝ) + 1 := by
        have h1 : (m : ℝ) / yVal a < ((J + 1 : ℕ) : ℝ) := (div_lt_iff₀ hy).mpr hm_lt_J1y
        have h2 : (m : ℝ) / yVal a = (m : ℝ) * (1 / yVal a) := by ring
        rw [h2, hinv] at h1
        push_cast at h1
        exact h1
      have hfl_eq : ⌊(m : ℝ) * xVal a⌋ = (J : ℤ) - 4 * (a : ℤ) * (m : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hev_iff : Even ⌊(m : ℝ) * xVal a⌋ ↔ Even J := by
        rw [hfl_eq]
        rw [← Int.even_coe_nat J]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 2 * (a : ℤ) * (m : ℤ), ?_⟩
          linarith
        · rintro ⟨k, hk⟩
          refine ⟨k - 2 * (a : ℤ) * (m : ℤ), ?_⟩
          linarith
      unfold signFloor
      by_cases hJ : Even J
      · rw [if_pos hJ, if_pos (hev_iff.mpr hJ)]
      · rw [if_neg hJ, if_neg (fun h' => hJ (hev_iff.mp h'))]

lemma S_cSeq_even_eq_S_dSeq (a : ℕ) (ha : 1 ≤ a) (r : ℕ) :
    S (xVal a) (cSeq a (2 * r)) = S (xVal a) (dSeq a (2 * r)) := by
  rw [S_cSeq_even a ha r, sum_dSeq_eq_S a ha (2 * r)]

lemma S_nonneg (a : ℕ) (ha : 1 ≤ a) : ∀ n : ℕ, 0 ≤ S (xVal a) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [S_zero]
    · have hn1 : 1 ≤ n := by omega
      have hx0 := xVal_pos a
      have hx1 := xVal_lt_one a ha
      set M : ℕ := Nat.floor ((n : ℝ) * xVal a)
      have hfl_int : ⌊(n : ℝ) * xVal a⌋ = (M : ℤ) := by
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity),
          by exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) * xVal a)⟩
      have hbounds : cSeq a M < n ∧ n ≤ cSeq a (M + 1) :=
        (floor_kx_eq_iff a ha hn1).mp hfl_int
      rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- Even M = r + r: every term in (cSeq a M, n] is +1
        have hM_ev : Even M := ⟨r, hr⟩
        have hdiff := S_sub_eq_sum (xVal a) (le_of_lt hbounds.1)
        have hpos_sum : 0 ≤ ∑ k ∈ Finset.Icc (cSeq a M + 1) n, signFloor (xVal a) k := by
          apply Finset.sum_nonneg
          intro k hk
          simp only [Finset.mem_Icc] at hk
          rw [signFloor_on_block a ha M k (by omega) (le_trans hk.2 hbounds.2), if_pos hM_ev]
          norm_num
        have hih := ih (cSeq a M) hbounds.1
        linarith
      · -- Odd M = 2 * r + 1: every term in (n, cSeq a (2 * (r + 1))] is -1
        have hM_odd : ¬ Even M := by
          rw [hr]
          rintro ⟨k, hk⟩
          omega
        have hM1 : M + 1 = 2 * (r + 1) := by omega
        have hdiff := S_sub_eq_sum (xVal a) hbounds.2
        have hneg_sum : ∑ k ∈ Finset.Icc (n + 1) (cSeq a (M + 1)), signFloor (xVal a) k ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          simp only [Finset.mem_Icc] at hk
          rw [signFloor_on_block a ha M k (by omega) hk.2, if_neg hM_odd]
          norm_num
        have hSn_ge : S (xVal a) (cSeq a (2 * (r + 1))) ≤ S (xVal a) n := by
          rw [← hM1]
          linarith
        rw [S_cSeq_even_eq_S_dSeq a ha (r + 1)] at hSn_ge
        -- Prove dSeq a (2 * (r + 1)) < n
        have hd_lt_n : dSeq a (2 * (r + 1)) < n := by
          have hy0 := yVal_pos a
          have hd_le : (dSeq a (2 * (r + 1)) : ℝ) ≤ ((2 * (r + 1) : ℕ) : ℝ) * yVal a :=
            Nat.floor_le (by positivity)
          have hM_le_nx : (M : ℝ) ≤ (n : ℝ) * xVal a := Nat.floor_le (by positivity)
          have hr1_le : (2 * r + 1 : ℝ) ≤ (n : ℝ) * xVal a := by
            have : (M : ℝ) = (2 * r + 1 : ℝ) := by exact_mod_cast hr
            linarith
          have hlt_R : (dSeq a (2 * (r + 1)) : ℝ) < (n : ℝ) := by
            unfold yVal at hd_le
            push_cast at hd_le
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have hstep : (2 * ((r : ℝ) + 1)) * (xVal a / 4) < (2 * (r : ℝ) + 1) := by
              nlinarith
            have hstep2 : (2 * (r : ℝ) + 1) < (n : ℝ) := by
              have hnx_lt : (n : ℝ) * xVal a < (n : ℝ) := by
                have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
                nlinarith
              linarith
            linarith
          exact_mod_cast hlt_R
        have hih := ih (dSeq a (2 * (r + 1))) hd_lt_n
        linarith

lemma curbedBy_sq_add_one (a : ℕ) (ha : 1 ≤ a) :
    OMA.S_oeis_a194469.CurbedBy (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) (1 / 2) := by
  intro n _hn
  unfold OMA.S_oeis_a194469.s
  have hterm : ∀ k : ℕ,
      Int.fract ((1 : ℝ) / 2 + (k : ℝ) * rVal a) - Int.fract ((k : ℝ) * rVal a) =
        (signFloor (xVal a) k : ℝ) / 2 := by
    intro k
    rw [fract_half_add_sub]
    have h2 : 2 * ((k : ℝ) * rVal a) = (((2 * (k : ℤ) * (a : ℤ)) : ℤ) : ℝ) + (k : ℝ) * xVal a := by
      unfold xVal
      push_cast
      ring
    rw [h2, Int.floor_intCast_add]
    have hev : Even (2 * (k : ℤ) * (a : ℤ) + ⌊(k : ℝ) * xVal a⌋) ↔ Even ⌊(k : ℝ) * xVal a⌋ := by
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t - (k : ℤ) * (a : ℤ), ?_⟩
        linarith
      · rintro ⟨t, ht⟩
        refine ⟨t + (k : ℤ) * (a : ℤ), ?_⟩
        linarith
    unfold signFloor
    by_cases h : Even ⌊(k : ℝ) * xVal a⌋
    · rw [if_pos (hev.mpr h), if_pos h]
      norm_num
    · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]
      norm_num
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
        (Int.fract ((1 : ℝ) / 2 + (k : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) -
          Int.fract ((k : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ))) =
      (S (xVal a) n : ℝ) / 2 := by
    unfold S
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _hk
    exact hterm k
  rw [hsum]
  have hS : (0 : ℝ) ≤ (S (xVal a) n : ℝ) := by exact_mod_cast S_nonneg a ha n
  linarith

end FixedA

lemma not_curbedBy_sq_sub_one (a : ℕ) :
    ¬ OMA.S_oeis_a194469.CurbedBy (Real.sqrt (((a + 2) ^ 2 - 1 : ℕ) : ℝ)) (1 / 2) := by
  intro hcurb
  have h1 := hcurb 1 (le_refl 1)
  unfold OMA.S_oeis_a194469.s at h1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at h1
  rw [fract_half_add_sub] at h1
  set b : ℕ := a + 2
  have hb : 2 ≤ b := by omega
  have hm_cast : (((b ^ 2 - 1 : ℕ) : ℝ)) = (b : ℝ) ^ 2 - 1 := by
    have h1le : 1 ≤ b ^ 2 := by nlinarith
    rw [Nat.cast_sub h1le]
    push_cast
    ring
  have hsqrt_sq : (Real.sqrt (((b ^ 2 - 1 : ℕ) : ℝ))) ^ 2 = (b : ℝ) ^ 2 - 1 := by
    rw [Real.sq_sqrt (by positivity), hm_cast]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (((b ^ 2 - 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlt_b : Real.sqrt (((b ^ 2 - 1 : ℕ) : ℝ)) < (b : ℝ) := by nlinarith
  have hgt_half : (b : ℝ) - 1 / 2 ≤ Real.sqrt (((b ^ 2 - 1 : ℕ) : ℝ)) := by nlinarith
  have hfl : ⌊2 * Real.sqrt (((b ^ 2 - 1 : ℕ) : ℝ))⌋ = 2 * (b : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hodd : ¬ Even (2 * (b : ℤ) - 1) := by
    rintro ⟨k, hk⟩
    omega
  rw [hfl, if_neg hodd] at h1
  linarith

end OMA.P_oeis_a194469

theorem OMA.solution : type_of% @OMA.S_oeis_a194469.main := by
  constructor
  · apply Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (a + 1) ^ 2 + 1)
    · intro x y hxy
      nlinarith
    · intro a
      refine ⟨OMA.P_oeis_a194469.not_isSquare_sq_add_one (a + 1) (by omega), ?_⟩
      exact OMA.P_oeis_a194469.curbedBy_sq_add_one (a + 1) (by omega)
  · apply Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (a + 2) ^ 2 - 1)
    · intro x y hxy
      dsimp only at hxy
      have hx : 1 ≤ (x + 2) ^ 2 := by
        have : (x + 2) ^ 2 = x ^ 2 + 4 * x + 4 := by ring
        omega
      have hy : 1 ≤ (y + 2) ^ 2 := by
        have : (y + 2) ^ 2 = y ^ 2 + 4 * y + 4 := by ring
        omega
      have hsq : (x + 2) ^ 2 = (y + 2) ^ 2 := by omega
      nlinarith
    · intro a
      exact OMA.P_oeis_a194469.not_curbedBy_sq_sub_one a
