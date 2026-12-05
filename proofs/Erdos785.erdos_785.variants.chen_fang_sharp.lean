import FormalConjectures.ErdosProblems.«785»

open Filter Pointwise
open scoped Topology

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.chen_fang_sharp := by
  let sp (n : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) 0 (fun b _ a => 4 * a + b.toNat) n
  have spB (b : Bool) (n : ℕ) : sp (Nat.bit b n) = 4 * sp n + b.toNat := Nat.binaryRec_eq b n (Or.inl rfl)
  have spE (n : ℕ) : sp (2 * n) = 4 * sp n := by simpa [Nat.bit] using spB false n
  have spO (n : ℕ) : sp (2 * n + 1) = 4 * sp n + 1 := by simpa [Nat.bit, Nat.add_comm, Nat.mul_comm] using spB true n
  have spStep (n : ℕ) : sp n = 4 * sp (n / 2) + n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · conv_lhs => rw [show n = 2 * (n / 2) by omega]
      rw [spE, h]; omega
    · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      rw [spO, h]
  have spMono : StrictMono sp := strictMono_nat_of_lt_succ fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
        rw [spE, spO]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
        have := ih j (by omega)
        rw [spO, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, spE]; omega
  have splitD (n : ℕ) : ∃ a b, n = sp a + 2 * sp b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨0, 0, by simp [hn, sp]⟩
      obtain ⟨a, b, hab⟩ := ih (n / 4) (by omega)
      refine ⟨2 * a + n % 2, 2 * b + (n % 4) / 2, ?_⟩
      rw [spStep (2 * a + n % 2), spStep (2 * b + (n % 4) / 2),
        show (2 * a + n % 2) / 2 = a by omega, show (2 * b + (n % 4) / 2) / 2 = b by omega]; omega
  let dig (d : ℕ) : Set ℕ := Set.range fun i => d * sp i + 1
  have dMono {d : ℕ} (hd : 0 < d) : StrictMono fun i => d * sp i + 1 :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (spMono h) hd) 1
  let cnt (d x : ℕ) := Erdos785.counting (dig d) x
  have cntEq {d x r : ℕ} (hd : 0 < d) (hr : ∀ i, i < r ↔ d * sp i < x) : cnt d x = r := by
    have hset : dig d ∩ Set.Icc 1 x = (fun i => d * sp i + 1) '' Set.Iio r := by
      ext a; constructor
      · rintro ⟨⟨i, rfl⟩, _, hi⟩
        dsimp at hi; exact ⟨i, (hr i).mpr (by omega), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have := (hr i).mp hi
        exact ⟨⟨i, rfl⟩, show 1 ≤ d * sp i + 1 by omega, show d * sp i + 1 ≤ x by omega⟩
    rw [show cnt d x = Erdos785.counting (dig d) x from rfl, Erdos785.counting, hset,
      Set.ncard_image_of_injective _ (dMono hd).injective, Set.ncard_Iio_nat]
  have cntSpec {d : ℕ} (hd : 0 < d) (x i : ℕ) : i < cnt d x ↔ d * sp i < x := by
    have hex : ∃ j, x ≤ d * sp j := ⟨x, (spMono.id_le x).trans (Nat.le_mul_of_pos_left _ hd)⟩
    have hr (j : ℕ) : j < Nat.find hex ↔ d * sp j < x := ⟨fun hj => Nat.lt_of_not_ge (Nat.find_min hex hj),
      fun hj => by
        by_contra! hn
        have := (Nat.find_spec hex).trans (Nat.mul_le_mul_left d (spMono.monotone hn))
        omega⟩
    rw [cntEq hd hr]; exact hr i
  have cntBounds {d x r : ℕ} (hd : 0 < d) (hu : x ≤ d * sp r) (hl : ∀ i < r, d * sp i < x) : cnt d x = r :=
    cntEq hd fun i => ⟨hl i, fun hi => by
      by_contra! hn
      exact (hu.trans (Nat.mul_le_mul_left d (spMono.monotone hn))).not_gt hi⟩
  have cntLast {d x r : ℕ} (hd : 0 < d) (hu : x ≤ d * sp r) (hl : d * sp (r - 1) < x) : cnt d x = r :=
    cntBounds hd hu fun i hi => (Nat.mul_le_mul_left d (spMono.monotone (by omega))).trans_lt hl
  have spSq (n : ℕ) : (n + 1) ^ 2 ≤ 3 * sp n + 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, sp]
      have h := ih (n / 2) (by omega)
      rw [spStep]
      rcases Nat.mod_two_eq_zero_or_one n with hh | hh
      · rw [hh]; have he : n = 2 * (n / 2) := by omega
        conv_lhs => rw [he]
        nlinarith
      · rw [hh]; have he : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [he]
        nlinarith
  have cntSq {d : ℕ} (hd : 0 < d) (hd' : d ≤ 2) (x : ℕ) : d * (cnt d x) ^ 2 ≤ 3 * x := by
    by_cases h : cnt d x = 0
    · simp [h]
    have hc := (cntSpec hd x (cnt d x - 1)).mp (by omega)
    have hs := spSq (cnt d x - 1)
    rw [show cnt d x - 1 + 1 = cnt d x by omega] at hs
    have := Nat.mul_le_mul_left d hs
    nlinarith
  have spShift (k : ℕ) : ∀ j < 2 ^ k, sp (2 ^ k + j) = 4 ^ k + sp j := by
    induction k with
    | zero => intro j hj; have : j = 0 := by omega
              subst j; exact spO 0
    | succ k ih =>
      intro j hj
      rw [pow_succ'] at hj; rw [pow_succ', pow_succ']
      rw [spStep (2 * 2 ^ k + j), show (2 * 2 ^ k + j) / 2 = 2 ^ k + j / 2 by omega,
        show (2 * 2 ^ k + j) % 2 = j % 2 by omega, ih (j / 2) (by omega), spStep j]; omega
  have spPow (k : ℕ) : sp (2 ^ k) = 4 ^ k := by simpa [sp] using spShift k 0 (by positivity)
  have spLast (k : ℕ) : 3 * sp (2 ^ k - 1) + 1 = 4 ^ k := by
    induction k with
    | zero => simp [sp]
    | succ k ih =>
      have : 0 < 2 ^ k := by positivity
      rw [pow_succ', pow_succ', show 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 by omega, spO]; omega
  have cntShift {d : ℕ} (hd : 0 < d) (k z : ℕ) (hz : z ≤ d * 4 ^ k) :
      cnt d (d * 4 ^ k + z) = 2 ^ k + cnt d z := by
    have hr : cnt d z ≤ 2 ^ k := by
      by_contra! h
      have hc := (cntSpec hd z (2 ^ k)).mp h
      rw [spPow] at hc; omega
    refine cntBounds hd ?_ fun i hi => ?_
    · by_cases h : cnt d z < 2 ^ k
      · rw [spShift _ _ h, Nat.mul_add]
        gcongr
        exact Nat.le_of_not_gt fun hh => Nat.lt_irrefl _ ((cntSpec hd z _).mpr hh)
      · have he : cnt d z = 2 ^ k := by omega
        rw [he, ← two_mul, ← pow_succ', spPow, pow_succ', Nat.mul_left_comm]; omega
    · by_cases h : i < 2 ^ k
      · have hs := Nat.mul_lt_mul_of_pos_left (spMono h) hd
        rw [spPow] at hs; omega
      · have hj : i - 2 ^ k < cnt d z := by omega
        have hh := (cntSpec hd z _).mp hj
        rw [show i = 2 ^ k + (i - 2 ^ k) by omega, spShift _ _ (hj.trans_le hr), Nat.mul_add]; omega
  have cnt2F (k x : ℕ) (hl : 4 ^ k ≤ x) (hu : x ≤ 2 * 4 ^ k) : cnt 2 x = 2 ^ k :=
    cntLast (by decide) (by simpa [spPow] using hu) (by have := spLast k; omega)
  have cnt1S (k x : ℕ) (hl : 2 * 4 ^ k ≤ x) (hu : x ≤ 4 ^ (k + 1)) : cnt 1 x = 2 * 2 ^ k := by
    rw [← pow_succ']
    refine cntLast (by decide) (by simpa [spPow] using hu) ?_
    have h1 := spLast (k + 1)
    have : 0 < 4 ^ k := by positivity
    rw [show (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k from pow_succ' 4 k] at h1; omega
  have prodB (x : ℕ) (hx : x ≠ 0) : 2 * cnt 1 x * cnt 2 x ≤ 3 * x := by
    let k := Nat.log 4 x
    have hx1 : 4 ^ k ≤ x := Nat.pow_log_le_self _ hx
    have hx2 : x ≤ 4 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) x).le
    have hpow : (2 ^ k : ℕ) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    by_cases h : x ≤ 2 * 4 ^ k
    · have h1 : cnt 1 x = 2 ^ k + cnt 1 (x - 4 ^ k) := by
        simpa only [one_mul, Nat.add_sub_of_le hx1] using cntShift (d := 1) (by decide) k (x - 4 ^ k) (by omega)
      rw [h1, cnt2F k x hx1 h]
      have hs := cntSq (d := 1) (by decide) (by decide) (x - 4 ^ k)
      have he : x - 4 ^ k + 4 ^ k = x := Nat.sub_add_cancel hx1
      zify at hpow hs he ⊢
      nlinarith only [hpow, hs, he, sq_nonneg ((2 : ℤ) ^ k - (cnt 1 (x - 4 ^ k) : ℤ))]
    · have hm : 2 * 4 ^ k ≤ x := by omega
      have h2 : cnt 2 x = 2 ^ k + cnt 2 (x - 2 * 4 ^ k) := by
        simpa only [Nat.add_sub_of_le hm] using cntShift (d := 2) (by decide) k (x - 2 * 4 ^ k) (by rw [pow_succ'] at hx2; omega)
      rw [cnt1S k x hm hx2, h2]
      have hs := cntSq (d := 2) (by decide) (by decide) (x - 2 * 4 ^ k)
      have he : x - 2 * 4 ^ k + 2 * 4 ^ k = x := Nat.sub_add_cancel hm
      zify at hpow hs he ⊢
      nlinarith only [hpow, hs, he, sq_nonneg ((2 : ℤ) ^ k - (cnt 2 (x - 2 * 4 ^ k) : ℤ))]
  let peak (k : ℕ) : ℕ := 4 ^ k + sp (2 ^ k - 1) + 1
  have peakF (k : ℕ) : 3 * peak k = 4 * 4 ^ k + 2 := by have := spLast k; dsimp [peak]; omega
  have peakC (k : ℕ) : cnt 1 (peak k) = 2 * 2 ^ k ∧ cnt 2 (peak k) = 2 ^ k := by
    have h := peakF k; have : 0 < 4 ^ k := by positivity
    refine ⟨?_, cnt2F k _ (by dsimp [peak]; omega) (by omega)⟩
    rw [← pow_succ']
    refine cntLast (by decide) (by rw [one_mul, spPow, pow_succ']; omega) ?_
    have : 0 < 2 ^ k := by positivity
    rw [one_mul, pow_succ', show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega, spShift _ _ (by omega)]
    dsimp [peak]; omega
  have troughC (k : ℕ) (hk : 0 < k) (d : ℕ) (hd : 0 < d) (hd' : d ≤ 2) : cnt d (4 ^ k - 1) = 2 ^ k := by
    refine cntLast hd (by rw [spPow]; exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hd)) ?_
    have := spLast k
    have : 4 ≤ (4 : ℕ) ^ k := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ 4) hk
    have := Nat.mul_le_mul_right (sp (2 ^ k - 1)) hd'; omega
  let rat (x : ℕ) : ℝ := (cnt 1 x : ℝ) * (cnt 2 x : ℝ) / x
  refine ⟨dig 1, dig 2, Set.infinite_range_of_injective (dMono (by decide)).injective,
    Set.infinite_range_of_injective (dMono (by decide)).injective,
    fun ⟨_, h⟩ => by dsimp at h; omega, fun ⟨_, h⟩ => by dsimp at h; omega, ?_, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    obtain ⟨a, b, h⟩ := splitD (n - 2)
    exact Set.mem_add.mpr ⟨1 * sp a + 1, ⟨a, rfl⟩, 2 * sp b + 1, ⟨b, rfl⟩, by omega⟩
  · change limsup (fun x => (rat x : EReal)) atTop = _
    refine le_antisymm (limsup_le_of_le isCobounded_le_of_bot ?_) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
      rw [EReal.coe_le_coe_iff]; dsimp only [rat]
      refine (div_le_iff₀ (by exact_mod_cast (by omega : 0 < x))).mpr ?_
      have h : 2 * (cnt 1 x : ℝ) * (cnt 2 x : ℝ) ≤ 3 * x := by exact_mod_cast prodB x (by omega)
      nlinarith only [h]
    · have hden : Tendsto (fun k : ℕ => (4 : ℝ) / 3 + (2 / 3) * ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 (4 / 3)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))))
      have hlim : Tendsto (fun k => rat (peak k)) atTop (𝓝 (3 / 2 : ℝ)) := by
        have ht : Tendsto (fun k : ℕ => (2 : ℝ) / (4 / 3 + (2 / 3) * ((4 : ℝ) ^ k)⁻¹)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have h0 := (tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num)
          change Tendsto (fun k : ℕ => (2 : ℝ) / (4 / 3 + (2 / 3) * ((4 : ℝ) ^ k)⁻¹)) atTop (𝓝 ((2 : ℝ) / (4 / 3))) at h0
          rwa [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num] at h0
        refine ht.congr fun k => ?_
        have hp : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hpk : (0 : ℝ) < peak k := by exact_mod_cast Nat.zero_lt_succ _
        have hf : 3 * (peak k : ℝ) = 4 * (4 : ℝ) ^ k + 2 := by exact_mod_cast peakF k
        have hpow' : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        dsimp only [rat]; rw [(peakC k).1, (peakC k).2]; push_cast
        rw [show (2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ k = 2 * (4 : ℝ) ^ k by rw [← hpow']; ring]
        refine (div_eq_div_iff (by positivity) hpk.ne').mpr ?_
        calc _ = 2 * ((4 / 3) * (4 : ℝ) ^ k + 2 / 3) := by linarith
          _ = _ := by
            rw [show (2 * (4 : ℝ) ^ k) * (4 / 3 + 2 / 3 * ((4 : ℝ) ^ k)⁻¹) =
              2 * ((4 / 3) * (4 : ℝ) ^ k + 2 / 3 * ((4 : ℝ) ^ k * ((4 : ℝ) ^ k)⁻¹)) by ring,
              mul_inv_cancel₀ hp.ne', mul_one]
      rw [← (EReal.tendsto_coe.mpr hlim).limsup_eq]
      exact (tendsto_atTop_mono (fun k => show (4 : ℕ) ^ k ≤ peak k by dsimp [peak]; omega)
        (tendsto_pow_atTop_atTop_of_one_lt (by decide))).limsup_comp_le_limsup
        (u := fun x => (rat x : EReal)) isCobounded_le_of_bot isBounded_le_of_top
  · refine frequently_atTop.mpr fun a => ?_
    obtain ⟨k, hk, ha⟩ : ∃ k : ℕ, 0 < k ∧ a + 1 ≤ 4 ^ k :=
      ((eventually_ge_atTop (1 : ℕ)).and ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by decide))) (a + 1))).exists
    refine ⟨4 ^ k - 1, by omega, ?_⟩
    change (cnt 1 (4 ^ k - 1) : ℝ) * (cnt 2 (4 ^ k - 1) : ℝ) - ((4 ^ k - 1 : ℕ) : ℝ) = 1
    rw [troughC k hk 1 (by decide) (by decide), troughC k hk 2 (by decide) (by decide)]
    have hp : (((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) = ((4 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num : (2 ^ k : ℕ) * 2 ^ k = 4 ^ k)
    rw [hp, Nat.cast_sub (by omega)]; norm_num
