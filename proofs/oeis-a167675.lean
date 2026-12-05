import OMAStatements.S_oeis_a167675

namespace OMA_a167675

open OMA.S_oeis_a167675

private lemma orderly_iff {m k : ℕ} :
    Orderly m k ↔ m.divisors.card < k ∧ m.divisors.image (· % k) = Finset.Icc 1 m.divisors.card := by
  unfold Orderly
  constructor <;> rintro ⟨hlt, him⟩ <;> refine ⟨hlt, ?_⟩
  · rwa [Finset.image_congr (fun i hi => Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hlt)),
      Finset.image_id'] at him
  · rwa [Finset.image_congr (fun i hi => Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hlt)),
      Finset.image_id']

private lemma mod_injOn_divisors {m k : ℕ} (ho : Orderly m k) :
    Set.InjOn (· % k) m.divisors := by
  have him := (orderly_iff.mp ho).2
  apply Finset.injOn_of_card_image_eq
  rw [him, Nat.card_Icc]
  omega

private noncomputable def divOf (m k x : ℕ) : ℕ :=
  if h : ∃ d ∈ m.divisors, d % k = x then Classical.choose h else 0

private noncomputable def phi (m k x : ℕ) : ℕ :=
  (m / divOf m k x) % k

private lemma divOf_spec {m k x : ℕ} (ho : Orderly m k) (hx : x ∈ Finset.Icc 1 m.divisors.card) :
    divOf m k x ∈ m.divisors ∧ divOf m k x % k = x := by
  have hex : ∃ d ∈ m.divisors, d % k = x := by
    rw [← (orderly_iff.mp ho).2, Finset.mem_image] at hx
    exact hx
  simp only [divOf, dif_pos hex]
  exact Classical.choose_spec hex

private lemma divOf_mod_eq {m k d : ℕ} (ho : Orderly m k) (hd : d ∈ m.divisors) :
    divOf m k (d % k) = d := by
  have hmem : d % k ∈ Finset.Icc 1 m.divisors.card := by
    rw [← (orderly_iff.mp ho).2]
    exact Finset.mem_image_of_mem _ hd
  have hspec := divOf_spec ho hmem
  exact mod_injOn_divisors ho hspec.1 hd hspec.2

private lemma div_mem_divisors {m d : ℕ} (hd : d ∈ m.divisors) : m / d ∈ m.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩

private lemma phi_mem {m k x : ℕ} (ho : Orderly m k) (hx : x ∈ Finset.Icc 1 m.divisors.card) :
    phi m k x ∈ Finset.Icc 1 m.divisors.card := by
  rw [← (orderly_iff.mp ho).2]
  exact Finset.mem_image_of_mem _ (div_mem_divisors (divOf_spec ho hx).1)

private lemma mul_phi_mod {m k x : ℕ} (ho : Orderly m k) (hx : x ∈ Finset.Icc 1 m.divisors.card) :
    (x * phi m k x) % k = m % k := by
  have hspec := divOf_spec ho hx
  have hdvd : divOf m k x ∣ m := (Nat.mem_divisors.mp hspec.1).1
  calc (x * phi m k x) % k
      = (divOf m k x % k * ((m / divOf m k x) % k)) % k := by rw [hspec.2]; rfl
    _ = (divOf m k x * (m / divOf m k x)) % k := (Nat.mul_mod _ _ _).symm
    _ = m % k := by rw [Nat.mul_div_cancel' hdvd]

private lemma phi_phi {m k x : ℕ} (ho : Orderly m k) (hx : x ∈ Finset.Icc 1 m.divisors.card) :
    phi m k (phi m k x) = x := by
  have hspec := divOf_spec ho hx
  have hd_div := div_mem_divisors hspec.1
  have hdivOf : divOf m k (phi m k x) = m / divOf m k x := divOf_mod_eq ho hd_div
  have hdvd : divOf m k x ∣ m := (Nat.mem_divisors.mp hspec.1).1
  have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hspec.1).2
  change (m / divOf m k (phi m k x)) % k = x
  rw [hdivOf, Nat.div_div_self hdvd hm0, hspec.2]

private lemma phi_injOn {m k : ℕ} (ho : Orderly m k) :
    Set.InjOn (phi m k) (Finset.Icc 1 m.divisors.card) := by
  intro x hx y hy hxy
  have h1 := phi_phi ho hx
  have h2 := phi_phi ho hy
  rw [← h1, hxy, h2]

private lemma phi_one {m k : ℕ} (hm : 1 ≤ m) (ho : Orderly m k) :
    phi m k 1 = m % k := by
  have h1mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  have hk : 1 < k := lt_of_le_of_lt (Finset.card_pos.mpr ⟨1, h1mem⟩) ho.1
  have h1 : divOf m k 1 = 1 := by
    have := divOf_mod_eq ho h1mem
    rwa [Nat.mod_eq_of_lt hk] at this
  simp [phi, h1]

private lemma mod_mem_Icc {m k : ℕ} (hm : 1 ≤ m) (ho : Orderly m k) :
    m % k ∈ Finset.Icc 1 m.divisors.card := by
  rw [← (orderly_iff.mp ho).2]
  exact Finset.mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩)

private lemma modEq_cancel_left {k t a b : ℕ} (hcop : Nat.Coprime t k)
    (h : t * a % k = t * b % k) : a % k = b % k := by
  have hk : ∀ x y, x ≤ y → t * x % k = t * y % k → x % k = y % k := by
    intro x y hxy hmod
    have hdvd : k ∣ t * (y - x) := by
      rw [Nat.mul_sub_left_distrib]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left t hxy)).mp hmod
    exact (Nat.modEq_iff_dvd' hxy).mpr (hcop.symm.dvd_of_dvd_mul_left hdvd)
  rcases le_total a b with hab | hba
  · exact hk a b hab h
  · exact (hk b a hba h.symm).symm

private lemma card_filter_dvd_Icc (τ q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 τ).filter (fun y => q ∣ y)).card = τ / q := by
  have hset : (Finset.Icc 1 τ).filter (fun y => q ∣ y) =
      (Finset.Icc 1 (τ / q)).image (fun j => q * j) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hy1, hyτ⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hj
        have : j = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hyτ)
    · rintro ⟨j, ⟨hj1, hjle⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right q j⟩
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · calc q * j ≤ q * (τ / q) := Nat.mul_le_mul_left q hjle
          _ ≤ τ := Nat.mul_div_le τ q
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma card_filter_odd_Icc (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun y => y % 2 = 1)).card = (M + 1) / 2 := by
  have hset : (Finset.Icc 1 M).filter (fun y => y % 2 = 1) =
      (Finset.range ((M + 1) / 2)).image (fun j => 2 * j + 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hy1, hyM⟩, hyo⟩
      exact ⟨y / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private lemma coprime_of_orderly_composite {m k : ℕ} (hm : 1 ≤ m)
    (hτ3 : 3 ≤ m.divisors.card) (ho : Orderly m k) :
    ∀ x ∈ Finset.Icc 1 m.divisors.card, Nat.Coprime x k := by
  set τ := m.divisors.card
  set r := m % k
  have hr_mem : r ∈ Finset.Icc 1 τ := mod_mem_Icc hm ho
  have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
  have hr_lt : r < k := lt_of_le_of_lt (Finset.mem_Icc.mp hr_mem).2 ho.1
  intro x hx
  by_contra hnc
  have hg1 : 1 < Nat.gcd x k := by
    have h0 : Nat.gcd x k ≠ 0 := by
      intro h0
      have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
      have := (Finset.mem_Icc.mp hx).1
      omega
    have h1 : Nat.gcd x k ≠ 1 := hnc
    omega
  obtain ⟨q, hqp, hqg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x k ≠ 1)
  have hqx : q ∣ x := dvd_trans hqg (Nat.gcd_dvd_left x k)
  have hqk : q ∣ k := dvd_trans hqg (Nat.gcd_dvd_right x k)
  have hq_mem : q ∈ Finset.Icc 1 τ := by
    rw [Finset.mem_Icc]
    exact ⟨hqp.one_le, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hx).1 hqx) (Finset.mem_Icc.mp hx).2⟩
  have hqr : q ∣ r := by
    have hmul := mul_phi_mod ho hq_mem
    have hq_mul : q ∣ q * phi m k q := dvd_mul_right q _
    have := Nat.dvd_mod_iff hqk |>.mpr hq_mul
    rwa [hmul] at this
  -- Every non-multiple of q in Icc 1 τ maps via phi into multiples of q
  set S_d := (Finset.Icc 1 τ).filter (fun y => q ∣ y)
  set S_nd := (Finset.Icc 1 τ).filter (fun y => ¬ q ∣ y)
  have hmap : ∀ y ∈ S_nd, phi m k y ∈ S_d := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨phi_mem ho hy.1, ?_⟩
    have hmul := mul_phi_mod ho hy.1
    have hq_prod : q ∣ y * phi m k y := by
      have hq_mod : q ∣ (y * phi m k y) % k := by rw [hmul]; exact hqr
      exact (Nat.dvd_mod_iff hqk).mp hq_mod
    exact (hqp.dvd_mul.mp hq_prod).resolve_left hy.2
  have hcard_le : S_nd.card ≤ S_d.card := by
    calc S_nd.card = (S_nd.image (phi m k)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          exact phi_injOn ho (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
      _ ≤ S_d.card := Finset.card_le_card (by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact hmap y hy)
  have hcard_sum : S_d.card + S_nd.card = τ := by
    have hunion : S_d ∪ S_nd = Finset.Icc 1 τ := by
      ext y; simp only [S_d, S_nd, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S_d S_nd :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    omega
  have hSd_card : S_d.card = τ / q := card_filter_dvd_Icc τ q hqp.one_le
  by_cases hq2 : q = 2
  · subst hq2
    -- 2 ∣ k, 2 ∣ r, 2 ∣ τ, 4 ≤ τ
    have hτ_even : 2 ∣ τ := Nat.dvd_of_mod_eq_zero (by omega)
    have hτ4 : 4 ≤ τ := by omega
    -- phi maps S_nd bijectively onto S_d
    have him_eq : S_nd.image (phi m k) = S_d := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact hmap y hy
      · rw [Finset.card_image_of_injOn]
        · omega
        · intro a ha b hb hab
          exact phi_injOn ho (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    -- Every even y in Icc 1 τ has phi y odd
    have heven_odd : ∀ y ∈ S_d, ¬ (2 ∣ phi m k y) := by
      intro y hy
      rw [← him_eq, Finset.mem_image] at hy
      obtain ⟨u, hu, huy⟩ := hy
      have hu_mem := (Finset.mem_filter.mp hu).1
      rw [← huy, phi_phi ho hu_mem]
      exact (Finset.mem_filter.mp hu).2
    -- Show ¬ 4 ∣ k
    have h4_ndvd : ¬ (4 ∣ k) := by
      intro h4k
      have h4_mem : 4 ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨by omega, hτ4⟩
      have h2_mem : 2 ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h4r : 4 ∣ r := by
        have hmul := mul_phi_mod ho h4_mem
        have := (Nat.dvd_mod_iff h4k).mpr (dvd_mul_right 4 (phi m k 4))
        rwa [hmul] at this
      have h4_2phi : 4 ∣ 2 * phi m k 2 := by
        have hmul := mul_phi_mod ho h2_mem
        have h4_mod : 4 ∣ (2 * phi m k 2) % k := by rw [hmul]; exact h4r
        exact (Nat.dvd_mod_iff h4k).mp h4_mod
      have h2_phi2 : 2 ∣ phi m k 2 := by
        obtain ⟨c, hc⟩ := h4_2phi
        exact ⟨c, by omega⟩
      exact heven_odd 2 (Finset.mem_filter.mpr ⟨h2_mem, dvd_refl 2⟩) h2_phi2
    -- Write k = 2 * k' with k' odd
    obtain ⟨k', hk'⟩ := hqk
    have hk'_odd : ¬ (2 ∣ k') := by
      intro ⟨c, hc⟩
      exact h4_ndvd ⟨c, by omega⟩
    have hk'_gt : τ < k' := by
      by_contra hle
      push Not at hle
      have hk'_pos : 1 ≤ k' := by
        have : τ < k := ho.1
        omega
      have hk'_mem : k' ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨hk'_pos, hle⟩
      have hk'_dvd_k : k' ∣ k := ⟨2, by omega⟩
      have hk'_dvd_r : k' ∣ r := by
        have hmul := mul_phi_mod ho hk'_mem
        have := (Nat.dvd_mod_iff hk'_dvd_k).mpr (dvd_mul_right k' (phi m k k'))
        rwa [hmul] at this
      have hcop2 : Nat.Coprime 2 k' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk'_odd
      have hkr : k ∣ r := by
        rw [hk']
        exact hcop2.mul_dvd_of_dvd_of_dvd hqr hk'_dvd_r
      have := Nat.le_of_dvd (by omega) hkr
      omega
    have hk_ge : 2 * τ + 2 ≤ k := by omega
    -- 2 ∣ m
    have h2m : 2 ∣ m := (Nat.dvd_mod_iff ⟨k', hk'⟩).mp hqr
    -- Pick divisor d₀ with d₀ % k = τ - 1
    have hτ1_mem : τ - 1 ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hd0_spec := divOf_spec ho hτ1_mem
    set d₀ := divOf m k (τ - 1)
    have hd0_odd : ¬ (2 ∣ d₀) := by
      intro h2d0
      have : 2 ∣ d₀ % k := (Nat.dvd_mod_iff ⟨k', hk'⟩).mpr h2d0
      rw [hd0_spec.2] at this
      omega
    have h2d0_dvd : 2 * d₀ ∣ m := by
      have hcop : Nat.Coprime 2 d₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd0_odd
      exact hcop.mul_dvd_of_dvd_of_dvd h2m (Nat.mem_divisors.mp hd0_spec.1).1
    have h2d0_mem : 2 * d₀ ∈ m.divisors := Nat.mem_divisors.mpr ⟨h2d0_dvd, by omega⟩
    have h2d0_mod_mem : (2 * d₀) % k ∈ Finset.Icc 1 τ := by
      rw [← (orderly_iff.mp ho).2]
      exact Finset.mem_image_of_mem _ h2d0_mem
    have h2d0_mod : (2 * d₀) % k = 2 * (τ - 1) := by
      rw [Nat.mul_mod, hd0_spec.2, Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega)]
    rw [h2d0_mod, Finset.mem_Icc] at h2d0_mod_mem
    omega
  · -- q ≥ 3: τ ≤ 2 * (τ / q) is impossible since q ≤ τ
    have hq3 : 3 ≤ q := by
      have := hqp.two_le
      omega
    have hq_le_τ : q ≤ τ := (Finset.mem_Icc.mp hq_mem).2
    have hdiv_pos : 1 ≤ τ / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul_le : q * (τ / q) ≤ τ := Nat.mul_div_le τ q
    have : 3 * (τ / q) ≤ q * (τ / q) := Nat.mul_le_mul_right _ hq3
    omega

private lemma bound_k_of_orderly_composite {m k : ℕ} (hm : 1 ≤ m)
    (hτ3 : 3 ≤ m.divisors.card) (ho : Orderly m k)
    (hcop : ∀ x ∈ Finset.Icc 1 m.divisors.card, Nat.Coprime x k) :
    k ≤ m.divisors.card + 3 ∨ (m.divisors.card = 3 ∧ k = 7) ∨ (m.divisors.card = 5 ∧ k = 11) := by
  set τ := m.divisors.card
  set r := m % k
  by_cases hkle : k ≤ τ + 3
  · exact Or.inl hkle
  right
  have hkge : τ + 4 ≤ k := by omega
  set M := min τ (k - τ - 1)
  have hM3 : 3 ≤ M := le_min hτ3 (by omega)
  have hM_le_τ : M ≤ τ := min_le_left _ _
  have hM_le_sub : M ≤ k - τ - 1 := min_le_right _ _
  have h2M_lt : 2 * M < k := by omega
  set A := Finset.Icc 1 M
  have hA_sub : A ⊆ Finset.Icc 1 τ := Finset.Icc_subset_Icc_right hM_le_τ
  -- Step 3a: phi maps A into A
  have hphi_A : ∀ x ∈ A, phi m k x ∈ A := by
    intro x hx
    have hx_τ : x ∈ Finset.Icc 1 τ := hA_sub hx
    have hpx_τ : phi m k x ∈ Finset.Icc 1 τ := phi_mem ho hx_τ
    rw [Finset.mem_Icc] at hx hpx_τ ⊢
    refine ⟨hpx_τ.1, le_min hpx_τ.2 ?_⟩
    by_contra hgt
    push Not at hgt
    set z := k - phi m k x
    have hz_τ : z ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpz_τ : phi m k z ∈ Finset.Icc 1 τ := phi_mem ho hz_τ
    have hmul_x : (x * phi m k x) % k = r := mul_phi_mod ho hx_τ
    have hmul_z : (z * phi m k z) % k = r := mul_phi_mod ho hz_τ
    have hsum_mod : (phi m k x * (phi m k z + x)) % k = 0 := by
      have h1 : phi m k x * (phi m k z + x) = phi m k x * phi m k z + x * phi m k x := by ring
      rw [h1, Nat.add_mod, hmul_x, ← hmul_z, ← Nat.add_mod]
      have h2 : phi m k x * phi m k z + z * phi m k z = k * phi m k z := by
        have hkz : phi m k x + z = k := by omega
        calc phi m k x * phi m k z + z * phi m k z = (phi m k x + z) * phi m k z := by ring
          _ = k * phi m k z := by rw [hkz]
      rw [h2, Nat.mul_mod_right]
    have hkdvd : k ∣ phi m k x * (phi m k z + x) := Nat.dvd_of_mod_eq_zero hsum_mod
    have hkdvd' : k ∣ phi m k z + x := (hcop (phi m k x) (Finset.mem_Icc.mpr hpx_τ)).symm.dvd_of_dvd_mul_left hkdvd
    have hpos : 0 < phi m k z + x := by have := (Finset.mem_Icc.mp hpz_τ).1; omega
    have hlt : phi m k z + x < k := by have := (Finset.mem_Icc.mp hpz_τ).2; omega
    have := Nat.le_of_dvd hpos hkdvd'
    omega
  -- Step 3b: For x ∈ A with M < 2 * x, phi x is odd
  have hodd_upper : ∀ x ∈ A, M < 2 * x → phi m k x % 2 = 1 := by
    intro x hx h2x
    by_contra hne
    have heven : phi m k x % 2 = 0 := by omega
    set t := phi m k x / 2
    have hpx_eq : phi m k x = 2 * t := by omega
    have hpx_A : phi m k x ∈ A := hphi_A x hx
    have ht_A : t ∈ A := by
      rw [Finset.mem_Icc] at hpx_A ⊢; omega
    have hpt_A : phi m k t ∈ A := hphi_A t ht_A
    have hmod : (t * phi m k t) % k = (t * (2 * x)) % k := by
      rw [mul_phi_mod ho (hA_sub ht_A), ← mul_phi_mod ho (hA_sub hx), hpx_eq]
      congr 1; ring
    have hcancel : phi m k t % k = (2 * x) % k := modEq_cancel_left (hcop t (hA_sub ht_A)) hmod
    have hpt_lt : phi m k t < k := lt_of_le_of_lt (Finset.mem_Icc.mp hpt_A).2 (by omega)
    have h2x_lt : 2 * x < k := by have := (Finset.mem_Icc.mp hx).2; omega
    rw [Nat.mod_eq_of_lt hpt_lt, Nat.mod_eq_of_lt h2x_lt] at hcancel
    have := (Finset.mem_Icc.mp hpt_A).2
    omega
  -- Step 3c: Counting odds forces phi x = 2 * phi (2 * x) for 2 * x ≤ M
  set H := A.filter (fun x => M < 2 * x)
  set O := A.filter (fun x => x % 2 = 1)
  have hH_eq : H = Finset.Icc (M / 2 + 1) M := by
    ext x; simp only [H, A, Finset.mem_filter, Finset.mem_Icc]; omega
  have hH_card : H.card = (M + 1) / 2 := by
    rw [hH_eq, Nat.card_Icc]; omega
  have hO_card : O.card = (M + 1) / 2 := card_filter_odd_Icc M
  have him_H : H.image (phi m k) = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hphi_A x hx.1, hodd_upper x hx.1 hx.2⟩
    · rw [Finset.card_image_of_injOn]
      · omega
      · intro a ha b hb hab
        exact phi_injOn ho (hA_sub (Finset.mem_filter.mp ha).1) (hA_sub (Finset.mem_filter.mp hb).1) hab
  have hphi_double : ∀ x ∈ A, 2 * x ≤ M → phi m k x = 2 * phi m k (2 * x) := by
    intro x hx h2x
    have hpx_A : phi m k x ∈ A := hphi_A x hx
    have hpx_even : phi m k x % 2 = 0 := by
      by_contra hne
      have hpx_O : phi m k x ∈ O := Finset.mem_filter.mpr ⟨hpx_A, by omega⟩
      rw [← him_H, Finset.mem_image] at hpx_O
      obtain ⟨y, hy, hyx⟩ := hpx_O
      have hy_A := (Finset.mem_filter.mp hy).1
      have hxy : y = x := phi_injOn ho (hA_sub hy_A) (hA_sub hx) hyx
      have := (Finset.mem_filter.mp hy).2
      omega
    set t := phi m k x / 2
    have hpx_eq : phi m k x = 2 * t := by omega
    have ht_A : t ∈ A := by
      rw [Finset.mem_Icc] at hpx_A ⊢; omega
    have h2x_A : 2 * x ∈ A := by
      rw [Finset.mem_Icc] at hx ⊢; omega
    have hmod : (2 * x * phi m k (2 * x)) % k = (2 * x * t) % k := by
      rw [mul_phi_mod ho (hA_sub h2x_A), ← mul_phi_mod ho (hA_sub hx), hpx_eq]
      congr 1; ring
    have hcancel : phi m k (2 * x) % k = t % k := modEq_cancel_left (hcop (2 * x) (hA_sub h2x_A)) hmod
    have hp2x_lt : phi m k (2 * x) < k := lt_of_le_of_lt (Finset.mem_Icc.mp (hphi_A _ h2x_A)).2 (by omega)
    have ht_lt : t < k := lt_of_le_of_lt (Finset.mem_Icc.mp ht_A).2 (by omega)
    rw [Nat.mod_eq_of_lt hp2x_lt, Nat.mod_eq_of_lt ht_lt] at hcancel
    omega
  -- Step 3d: r = 2 ^ a where a = Nat.log 2 M
  set a := Nat.log 2 M
  have ha1 : 1 ≤ a := by
    have : 2 ^ 1 ≤ M := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hpow_le : 2 ^ a ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hpow_ind : ∀ j ≤ a, 2 ^ j ∈ A ∧ phi m k 1 = 2 ^ j * phi m k (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    | succ j ih =>
      intro hja
      have ⟨hmem, heq⟩ := ih (by omega)
      have h2le : 2 * 2 ^ j ≤ M := by
        calc 2 * 2 ^ j = 2 ^ (j + 1) := by ring
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hja
          _ ≤ M := hpow_le
      have hpow_eq : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
      have hstep := hphi_double (2 ^ j) hmem h2le
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by omega), hpow_eq ▸ h2le⟩, ?_⟩
      rw [heq, hstep, hpow_eq]
      ring
  have ⟨h2a_A, hphi1_eq⟩ := hpow_ind a le_rfl
  have hr_eq_phi1 : r = phi m k 1 := (phi_one hm ho).symm
  have hphi2a_pos : 1 ≤ phi m k (2 ^ a) := (Finset.mem_Icc.mp (hphi_A _ h2a_A)).1
  have hr_le_M : r ≤ M := (Finset.mem_Icc.mp (hr_eq_phi1 ▸ hphi_A 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).2
  have hphi2a_eq1 : phi m k (2 ^ a) = 1 := by
    have hlt2 : 2 ^ a * phi m k (2 ^ a) < 2 ^ a * 2 := by
      calc 2 ^ a * phi m k (2 ^ a) = r := by rw [hr_eq_phi1, hphi1_eq]
        _ ≤ M := hr_le_M
        _ < 2 ^ (a + 1) := hM_lt
        _ = 2 ^ a * 2 := by ring
    have : phi m k (2 ^ a) < 2 := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hr_pow : r = 2 ^ a := by rw [hr_eq_phi1, hphi1_eq, hphi2a_eq1, mul_one]
  -- Step 3e: Case split on M
  by_cases hM6 : 6 ≤ M
  · exfalso
    have h3_A : 3 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h6_A : 6 ∈ A := Finset.mem_Icc.mpr ⟨by omega, hM6⟩
    have hphi3 : phi m k 3 = 2 * phi m k 6 := hphi_double 3 h3_A (by omega)
    have hphi3_le : phi m k 3 ≤ M := (Finset.mem_Icc.mp (hphi_A 3 h3_A)).2
    have h3p6_lt : 3 * phi m k 6 < k := by omega
    have hpow_lt : 2 ^ (a - 1) < k := by
      have : 2 ^ (a - 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (Nat.sub_le a 1)
      omega
    have hmod : (2 * (3 * phi m k 6)) % k = (2 * 2 ^ (a - 1)) % k := by
      have h1 : 2 * (3 * phi m k 6) = 3 * phi m k 3 := by omega
      have h2 : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha1]
      rw [h1, h2, mul_phi_mod ho (hA_sub h3_A)]
      change r = 2 ^ a % k
      rw [hr_pow, Nat.mod_eq_of_lt (by omega)]
    have h2_mem : 2 ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcancel := modEq_cancel_left (hcop 2 h2_mem) hmod
    rw [Nat.mod_eq_of_lt h3p6_lt, Nat.mod_eq_of_lt hpow_lt] at hcancel
    have h3dvd : 3 ∣ 2 ^ (a - 1) := ⟨phi m k 6, hcancel.symm⟩
    have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3dvd
    omega
  · have hM_cases : M = 3 ∨ M = 4 ∨ M = 5 := by omega
    rcases hM_cases with hM3' | hM4' | hM5'
    · -- M = 3: a = 1, r = 2, phi 1 = 2, phi 2 = 1, phi 3 = 3 ⇒ k ∣ 7 ⇒ k = 7, τ = 3
      left
      have ha_eq : a = 1 := by change Nat.log 2 M = 1; rw [hM3']; decide
      have hr2 : r = 2 := by rw [hr_pow, ha_eq]; norm_num
      have h1_A : 1 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2_A : 2 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3_A : 3 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hphi1 : phi m k 1 = 2 := by rw [← hr_eq_phi1, hr2]
      have hphi2 : phi m k 2 = 1 := by rw [← hphi1, phi_phi ho (hA_sub h1_A)]
      have hphi3_A := Finset.mem_Icc.mp (hphi_A 3 h3_A)
      have hphi3 : phi m k 3 = 3 := by
        have hne1 : phi m k 3 ≠ 1 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h2_A) (h.trans hphi2.symm); omega
        have hne2 : phi m k 3 ≠ 2 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h1_A) (h.trans hphi1.symm); omega
        omega
      have h9mod : 9 % k = 2 := by
        have := (mul_phi_mod ho (hA_sub h3_A)).trans hr2
        rwa [hphi3] at this
      have hk7 : k ∣ 7 := ⟨9 / k, by have := Nat.div_add_mod 9 k; omega⟩
      have hk_le7 : k ≤ 7 := Nat.le_of_dvd (by omega) hk7
      have hk_eq7 : k = 7 := by omega
      have hτ_eq3 : τ = 3 := by omega
      exact ⟨hτ_eq3, hk_eq7⟩
    · -- M = 4: a = 2, r = 4, phi 1 = 4, phi 4 = 1, phi 2 = 2, phi 3 = 3 ⇒ k ∣ 5, contradiction
      exfalso
      have ha_eq : a = 2 := by change Nat.log 2 M = 2; rw [hM4']; decide
      have hr4 : r = 4 := by rw [hr_pow, ha_eq]; norm_num
      have h1_A : 1 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2_A : 2 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3_A : 3 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h4_A : 4 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hphi1 : phi m k 1 = 4 := by rw [← hr_eq_phi1, hr4]
      have hphi4 : phi m k 4 = 1 := by rw [← hphi1, phi_phi ho (hA_sub h1_A)]
      have hphi2 : phi m k 2 = 2 := by
        have := hphi_double 2 h2_A (by omega)
        simpa [hphi4] using this
      have hphi3_A := Finset.mem_Icc.mp (hphi_A 3 h3_A)
      have hphi3 : phi m k 3 = 3 := by
        have hne1 : phi m k 3 ≠ 1 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h4_A) (h.trans hphi4.symm); omega
        have hne2 : phi m k 3 ≠ 2 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h2_A) (h.trans hphi2.symm); omega
        have hne4 : phi m k 3 ≠ 4 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h1_A) (h.trans hphi1.symm); omega
        omega
      have h9mod : 9 % k = 4 := by
        have := (mul_phi_mod ho (hA_sub h3_A)).trans hr4
        rwa [hphi3] at this
      have hk5 : k ∣ 5 := ⟨9 / k, by have := Nat.div_add_mod 9 k; omega⟩
      have hk_le5 : k ≤ 5 := Nat.le_of_dvd (by omega) hk5
      omega
    · -- M = 5: a = 2, r = 4, phi 1 = 4, phi 4 = 1, phi 2 = 2, phi 3 = 5 ⇒ k ∣ 11 ⇒ k = 11, τ = 5
      right
      have ha_eq : a = 2 := by change Nat.log 2 M = 2; rw [hM5']; decide
      have hr4 : r = 4 := by rw [hr_pow, ha_eq]; norm_num
      have h1_A : 1 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2_A : 2 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3_A : 3 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h4_A : 4 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hphi1 : phi m k 1 = 4 := by rw [← hr_eq_phi1, hr4]
      have hphi4 : phi m k 4 = 1 := by rw [← hphi1, phi_phi ho (hA_sub h1_A)]
      have hphi2 : phi m k 2 = 2 := by
        have := hphi_double 2 h2_A (by omega)
        simpa [hphi4] using this
      have hphi3_A := Finset.mem_Icc.mp (hphi_A 3 h3_A)
      have hphi3_cases : phi m k 3 = 3 ∨ phi m k 3 = 5 := by
        have hne1 : phi m k 3 ≠ 1 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h4_A) (h.trans hphi4.symm); omega
        have hne2 : phi m k 3 ≠ 2 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h2_A) (h.trans hphi2.symm); omega
        have hne4 : phi m k 3 ≠ 4 := fun h => by
          have := phi_injOn ho (hA_sub h3_A) (hA_sub h1_A) (h.trans hphi1.symm); omega
        omega
      have hphi3 : phi m k 3 = 5 := by
        rcases hphi3_cases with h3 | h5
        · exfalso
          have h9mod : 9 % k = 4 := by
            have := (mul_phi_mod ho (hA_sub h3_A)).trans hr4
            rwa [h3] at this
          have hk5 : k ∣ 5 := ⟨9 / k, by have := Nat.div_add_mod 9 k; omega⟩
          have := Nat.le_of_dvd (by omega) hk5
          omega
        · exact h5
      have h15mod : 15 % k = 4 := by
        have := (mul_phi_mod ho (hA_sub h3_A)).trans hr4
        rwa [hphi3] at this
      have hk11 : k ∣ 11 := ⟨15 / k, by have := Nat.div_add_mod 15 k; omega⟩
      have hk_le11 : k ≤ 11 := Nat.le_of_dvd (by omega) hk11
      have hk_eq11 : k = 11 := by omega
      have hτ_eq5 : τ = 5 := by omega
      exact ⟨hτ_eq5, hk_eq11⟩

private lemma composite_ncard_le_two {m : ℕ} (hm : 1 ≤ m) (hτ3 : 3 ≤ m.divisors.card) :
    {k : ℕ | Orderly m k}.ncard ≤ 2 := by
  set τ := m.divisors.card
  have hodd : ∀ k, Orderly m k → k % 2 = 1 := by
    intro k ho
    have hcop := coprime_of_orderly_composite hm hτ3 ho 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact Nat.odd_iff.mp (Nat.coprime_two_left.mp hcop)
  have hbd : ∀ k, Orderly m k → k ≤ τ + 3 ∨ (τ = 3 ∧ k = 7) ∨ (τ = 5 ∧ k = 11) := fun k ho =>
    bound_k_of_orderly_composite hm hτ3 ho (coprime_of_orderly_composite hm hτ3 ho)
  have hpair : ∃ a b : ℕ, {k : ℕ | Orderly m k} ⊆ ({a, b} : Set ℕ) := by
    by_cases h3 : τ = 3
    · refine ⟨5, 7, fun k ho => ?_⟩
      have := ho.1; have := hodd k ho; have := hbd k ho
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · by_cases h5 : τ = 5
      · refine ⟨7, 11, fun k ho => ?_⟩
        have := ho.1; have := hodd k ho; have := hbd k ho
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · by_cases he : τ % 2 = 0
        · refine ⟨τ + 1, τ + 3, fun k ho => ?_⟩
          have := ho.1; have := hodd k ho; have := hbd k ho
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
        · refine ⟨τ + 2, τ + 2, fun k ho => ?_⟩
          have := ho.1; have := hodd k ho; have := hbd k ho
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  obtain ⟨a, b, hsub⟩ := hpair
  calc {k : ℕ | Orderly m k}.ncard ≤ ({a, b} : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({b} : Set ℕ).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by rw [Set.ncard_singleton]

private lemma ncard_orderly_one : {k : ℕ | Orderly 1 k}.ncard = 0 := by
  apply Set.Infinite.ncard
  refine (Set.Ici_infinite 2).mono ?_
  intro k hk
  rw [Set.mem_Ici] at hk
  rw [Set.mem_ofPred_eq, orderly_iff]
  have hd : (1 : ℕ).divisors = {1} := by decide
  rw [hd, Finset.card_singleton, Finset.Icc_self, Finset.image_singleton]
  exact ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩

private lemma ncard_orderly_two : {k : ℕ | Orderly 2 k}.ncard = 0 := by
  apply Set.Infinite.ncard
  refine (Set.Ici_infinite 3).mono ?_
  intro k hk
  rw [Set.mem_Ici] at hk
  rw [Set.mem_ofPred_eq, orderly_iff]
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  have hc : ({1, 2} : Finset ℕ).card = 2 := by decide
  rw [hd, hc]
  refine ⟨by omega, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨d, rfl | rfl, rfl⟩ <;> omega
  · intro hx
    have : x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨2, Or.inr rfl, h2⟩

private lemma ncard_orderly_three : {k : ℕ | Orderly 3 k}.ncard = 0 := by
  have hempty : {k : ℕ | Orderly 3 k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ho
    rw [orderly_iff] at ho
    have hd : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hd] at ho
    have hc : ({1, 3} : Finset ℕ).card = 2 := by decide
    rw [hc] at ho
    have h2mem : 2 ∈ Finset.Icc 1 2 := by decide
    rw [← ho.2, Finset.mem_image] at h2mem
    rcases h2mem with ⟨d, hd', hdk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl
    · have : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hk3 : k = 3
      · subst hk3; omega
      · have : 3 % k = 3 := Nat.mod_eq_of_lt (by omega)
        omega
  rw [hempty, Set.ncard_empty]

private lemma ncard_orderly_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    {k : ℕ | Orderly p k}.ncard = (p - 2).divisors.card - 1 := by
  have hset : {k : ℕ | Orderly p k} = ↑((p - 2).divisors.erase 1) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Nat.mem_divisors]
    rw [orderly_iff, hp.divisors]
    have hcard : ({1, p} : Finset ℕ).card = 2 := Finset.card_pair hp.ne_one.symm
    rw [hcard]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    constructor
    · rintro ⟨hk2, him⟩
      have h2mem : 2 ∈ ({1, p} : Finset ℕ).image (· % k) := by
        rw [him]; decide
      rw [Finset.mem_image] at h2mem
      rcases h2mem with ⟨d, hd, hdk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | hd_eq
      · have : 1 % k = 1 := Nat.mod_eq_of_lt (by omega); omega
      · rw [hd_eq] at hdk
        refine ⟨by omega, ?_, by omega⟩
        have hdiv := Nat.div_add_mod p k
        exact ⟨p / k, by omega⟩
    · rintro ⟨hk1, hkdvd, _⟩
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; simp at hkdvd; omega
      have hk_ne2 : k ≠ 2 := by
        intro h2; subst h2
        obtain ⟨c, hc⟩ := hkdvd
        omega
      have hk2 : 2 < k := by omega
      refine ⟨hk2, ?_⟩
      have hpk : p % k = 2 := by
        obtain ⟨c, hc⟩ := hkdvd
        have hp_eq : p = 2 + k * c := by omega
        rw [hp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk2]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      have h1k : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · rintro ⟨d, rfl | rfl, rfl⟩ <;> omega
      · intro hx
        have : x = 1 ∨ x = 2 := by omega
        rcases this with rfl | rfl
        · exact ⟨1, Or.inl rfl, h1k⟩
        · exact ⟨p, Or.inr rfl, hpk⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩)]

private lemma three_le_card_divisors_of_not_prime {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    3 ≤ m.divisors.card := by
  obtain ⟨d, hd, hd1, hdm⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hcard : ({1, d, m} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp; omega
  exact hcard ▸ Finset.card_le_card hsub

private lemma a_three_eq_eleven : a 3 = 11 := by
  unfold a
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, ?_⟩
    decide
  · have hne : ({p : ℕ | p.Prime ∧ (p - 2).divisors.card = 3}).Nonempty :=
      ⟨11, by norm_num, by decide⟩
    apply le_csInf hne
    intro p ⟨hp, hcard⟩
    by_contra hlt
    push Not at hlt
    interval_cases p <;> norm_num at hp <;> revert hcard <;> decide

private lemma small_composite_ncard_ne_two {m : ℕ} (hm : m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 10) :
    {k : ℕ | Orderly m k}.ncard ≠ 2 := by
  have hsub57 : {k : ℕ | Orderly m k} ⊆ ({5, 7} : Set ℕ) := by
    intro k ho
    have hm1 : 1 ≤ m := by omega
    have hτ3 : 3 ≤ m.divisors.card := by
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hτ_le4 : m.divisors.card ≤ 4 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hcop := coprime_of_orderly_composite hm1 hτ3 ho
    have hodd : k % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp (hcop 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    have hbd := bound_k_of_orderly_composite hm1 hτ3 ho hcop
    have hlt := ho.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hle1 : ∃ c : ℕ, {k : ℕ | Orderly m k} ⊆ ({c} : Set ℕ) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · refine ⟨5, fun k hk => ?_⟩
      have h5 : ¬ Orderly 4 5 := by unfold Orderly; decide
      have h7 : ¬ Orderly 4 7 := by unfold Orderly; decide
      rcases hsub57 hk with rfl | rfl <;> contradiction
    · refine ⟨5, fun k hk => ?_⟩
      have h5 : ¬ Orderly 6 5 := by unfold Orderly; decide
      have h7 : ¬ Orderly 6 7 := by unfold Orderly; decide
      rcases hsub57 hk with rfl | rfl <;> contradiction
    · refine ⟨5, fun k hk => ?_⟩
      have h7 : ¬ Orderly 8 7 := by unfold Orderly; decide
      rcases hsub57 hk with rfl | rfl
      · exact Set.mem_singleton 5
      · exact absurd hk h7
    · refine ⟨7, fun k hk => ?_⟩
      have h5 : ¬ Orderly 9 5 := by unfold Orderly; decide
      rcases hsub57 hk with rfl | rfl
      · exact absurd hk h5
      · exact Set.mem_singleton 7
    · refine ⟨5, fun k hk => ?_⟩
      have h5 : ¬ Orderly 10 5 := by unfold Orderly; decide
      have h7 : ¬ Orderly 10 7 := by unfold Orderly; decide
      rcases hsub57 hk with rfl | rfl <;> contradiction
  obtain ⟨c, hc⟩ := hle1
  have hle : {k : ℕ | Orderly m k}.ncard ≤ 1 := by
    calc {k : ℕ | Orderly m k}.ncard ≤ ({c} : Set ℕ).ncard := Set.ncard_le_ncard hc (Set.toFinite _)
      _ = 1 := Set.ncard_singleton c
  omega

end OMA_a167675

open OMA.S_oeis_a167675 OMA_a167675 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167675.main := by
  intro n hn ha0
  set P : Set ℕ := {p : ℕ | p.Prime ∧ (p - 2).divisors.card = n}
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact ha0 (by simp [a, P, h])
  have ha_mem_P : a n ∈ P := Nat.sInf_mem hP_ne
  have ha_prime : (a n).Prime := ha_mem_P.1
  have ha_card : (a n - 2).divisors.card = n := ha_mem_P.2
  have ha_ge5 : 5 ≤ a n := by
    by_contra hlt
    push Not at hlt
    have h2 : a n ≠ 2 := by intro h; rw [h] at ha_card; simp at ha_card; omega
    have h3 : a n ≠ 3 := by intro h; rw [h] at ha_card; simp at ha_card; omega
    have := ha_prime.two_le
    have h4 : a n ≠ 4 := by intro h; rw [h] at ha_prime; norm_num at ha_prime
    omega
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [ncard_orderly_prime_ge_five ha_prime ha_ge5, ha_card]
  · intro m ⟨hm1, hm_card⟩
    by_cases hn4 : 4 ≤ n
    · -- n ≥ 4: m cannot be 1, 2, 3 or composite
      have hm_ne1 : m ≠ 1 := by intro h; subst h; rw [ncard_orderly_one] at hm_card; omega
      have hm_ne2 : m ≠ 2 := by intro h; subst h; rw [ncard_orderly_two] at hm_card; omega
      have hm_ne3 : m ≠ 3 := by intro h; subst h; rw [ncard_orderly_three] at hm_card; omega
      have hm_prime : m.Prime := by
        by_contra hnp
        have hτ3 := three_le_card_divisors_of_not_prime (by omega) hnp
        have hle2 := composite_ncard_le_two hm1 hτ3
        omega
      have hm5 : 5 ≤ m := by
        have hne4 : m ≠ 4 := by intro h; subst h; norm_num at hm_prime
        omega
      rw [ncard_orderly_prime_ge_five hm_prime hm5] at hm_card
      have hm_pos : 1 ≤ (m - 2).divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
      exact Nat.sInf_le ⟨hm_prime, by omega⟩
    · -- n = 3: a 3 = 11, rule out m ∈ [1, 10]
      have hn3 : n = 3 := by omega
      subst hn3
      rw [a_three_eq_eleven]
      by_contra hlt
      push Not at hlt
      have hm_ne1 : m ≠ 1 := by intro h; subst h; rw [ncard_orderly_one] at hm_card; omega
      have hm_ne2 : m ≠ 2 := by intro h; subst h; rw [ncard_orderly_two] at hm_card; omega
      have hm_ne3 : m ≠ 3 := by intro h; subst h; rw [ncard_orderly_three] at hm_card; omega
      have hm_ne5 : m ≠ 5 := by
        intro h; subst h
        rw [ncard_orderly_prime_ge_five (by norm_num) (by omega)] at hm_card
        have : (5 - 2).divisors.card = 2 := by decide
        omega
      have hm_ne7 : m ≠ 7 := by
        intro h; subst h
        rw [ncard_orderly_prime_ge_five (by norm_num) (by omega)] at hm_card
        have : (7 - 2).divisors.card = 2 := by decide
        omega
      exact small_composite_ncard_ne_two (by omega) hm_card
