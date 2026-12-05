import OMAStatements.S_mo_403337
import Mathlib

open Real in
theorem cover403 (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (M k : ℕ) (hk : 1 ≤ k)
    (hkM : (k:ℝ) ≤ (M:ℝ) ^ c) : ∃ n ∈ Finset.Icc 1 M, ⌊(n:ℝ) ^ c⌋₊ = k := by
  have hk0 : (0:ℝ) ≤ k := by positivity
  set t : ℝ := (k:ℝ) ^ (c⁻¹) with ht
  have htc : t ^ c = k := Real.rpow_inv_rpow hk0 hc0.ne'
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have htM : t ≤ M := by
    have h1 := Real.rpow_le_rpow hk0 hkM (inv_nonneg.2 hc0.le)
    rwa [Real.rpow_rpow_inv (by positivity) hc0.ne'] at h1
  refine ⟨⌈t⌉₊, Finset.mem_Icc.2 ⟨Nat.one_le_ceil_iff.2 ht0, Nat.ceil_le.2 htM⟩, ?_⟩
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [← htc]
    exact Real.rpow_le_rpow ht0.le (Nat.le_ceil t) hc0.le
  · have h2 : (⌈t⌉₊:ℝ) ^ c < (t + 1) ^ c :=
      Real.rpow_lt_rpow (by positivity) (Nat.ceil_lt_add_one ht0.le) hc0
    have h3 : (t + 1) ^ c ≤ t ^ c + 1 ^ c := Real.rpow_add_le_add_rpow ht0.le zero_le_one hc0.le hc1
    rw [Real.one_rpow, htc] at h3
    linarith

theorem upper403 (c x : ℝ) (hc0 : 0 < c) (hx : 0 ≤ x) :
    (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ≤ x ^ c + 1 := by
  unfold OMA.S_mo_403337.primeCountFloorPowers
  simp only
  have hsub : ((Finset.Icc 1 ⌊x⌋₊).image (fun n : ℕ => ⌊(n:ℝ) ^ c⌋₊)).filter Nat.Prime ⊆
      Finset.range (⌊x ^ c⌋₊ + 1) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hv
    obtain ⟨⟨n, ⟨_, hn⟩, rfl⟩, _⟩ := hv
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    apply Real.rpow_le_rpow (by positivity) _ hc0.le
    exact le_trans (by exact_mod_cast hn) (Nat.floor_le hx)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 : ((⌊x ^ c⌋₊ : ℕ) : ℝ) ≤ x ^ c := Nat.floor_le (by positivity)
  have h3 : (((((Finset.Icc 1 ⌊x⌋₊).image (fun n : ℕ => ⌊(n:ℝ) ^ c⌋₊)).filter Nat.Prime).card : ℕ) : ℝ)
      ≤ ((⌊x ^ c⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3
  linarith

theorem lower403 (c x : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Nat.primeCounting ⌊((⌊x⌋₊ : ℕ) : ℝ) ^ c⌋₊ ≤ OMA.S_mo_403337.primeCountFloorPowers c x := by
  unfold OMA.S_mo_403337.primeCountFloorPowers
  simp only
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro p hp
  have hp' := Nat.mem_primesLE.1 hp
  rw [Finset.mem_filter]
  refine ⟨?_, hp'.2⟩
  have hle : (p:ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) ^ c := by
    have := (Nat.le_floor_iff (by positivity)).1 hp'.1
    exact this
  obtain ⟨n, hn, hnp⟩ := cover403 c hc0 hc1 ⌊x⌋₊ p hp'.2.one_lt.le hle
  exact Finset.mem_image.2 ⟨n, hn, hnp⟩

theorem cheb403 (n : ℕ) : (n:ℝ) * Real.log 2 - Real.log (n + 1) ≤
    (Nat.primeCounting n : ℝ) * Real.log n :=
  (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)


theorem core403 (A B u L x q c e : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ u + 1) (hu : 1 ≤ u) (hL : 0 < L)
    (hc : 0 < c) (he : 0 < e) (hx : 0 < x) (hBL : q * u / 4 ≤ B * L)
    (hLL : 16 * L ^ 2 * u < c * e * q * x) : A ^ 2 < c * (e * x / L) * B := by
  have hA2 : A ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have hcex : 0 < c * e * x := by positivity
  have key : 4 * u ^ 2 * L * L < c * e * x * (B * L) := by
    have h1 : c * e * x * (q * u / 4) ≤ c * e * x * (B * L) := mul_le_mul_of_nonneg_left hBL hcex.le
    have h2 : 4 * u ^ 2 * L * L < c * e * x * (q * u / 4) := by
      have hu0 : 0 < u := by linarith
      nlinarith [mul_lt_mul_of_pos_left hLL hu0]
    linarith
  have key2 : 4 * u ^ 2 * L < c * e * x * B := by
    have : (4 * u ^ 2 * L) * L < (c * e * x * B) * L := by linarith
    exact lt_of_mul_lt_mul_right this hL.le
  have : c * (e * x / L) * B = (c * e * x * B) / L := by field_simp
  rw [this, lt_div_iff₀ hL]
  nlinarith

theorem logz403 (z : ℕ) (hz : 801 ≤ (z:ℝ)) : (z:ℝ) / 2 ≤ (Nat.primeCounting z : ℝ) * Real.log z := by
  have h1 := cheb403 z
  have h2 : Real.log ((z:ℝ) + 1) ≤ ((z:ℝ) + 1) ^ (1/2 : ℝ) / (1/2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h2
  set s := Real.sqrt ((z:ℝ) + 1) with hs
  have hs2 : s ^ 2 = (z:ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs28 : 28 ≤ s := by nlinarith
  have hl2 := Real.log_two_gt_d9
  nlinarith

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_403337.main := by
  intro c hc0 hc1
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have he1 : 1 < e := by rw [he]; exact Real.one_lt_exp_iff.2 one_pos
  set q : ℝ := 1 / (2 * e) ^ c with hq
  have hq0 : 0 < q := by positivity
  set r : ℝ := (1 - c) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set K : ℝ := c * e * q / 16 with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := min 1 K / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ ^ 2 < K := by
    have a1 : min 1 K ≤ 1 := min_le_left _ _
    have a2 : min 1 K ≤ K := min_le_right _ _
    have a3 : 0 < min 1 K := lt_min one_pos hK0
    rw [hδ]; nlinarith
  have E1 : ∀ᶠ x : ℝ in Filter.atTop, 2 * e ≤ x := Filter.eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in Filter.atTop, 802 ≤ q * x ^ c :=
    ((tendsto_rpow_atTop hc0).const_mul_atTop hq0).eventually_ge_atTop 802
  have E3 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ δ * ‖x ^ r‖ :=
    (isLittleO_log_rpow_atTop hr0).bound hδ0
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (E1.and (E2.and E3))
  refine ⟨max X0 (2 * e), lt_of_lt_of_le (by linarith) (le_max_right _ _), ?_⟩
  intro x hxX
  obtain ⟨hx1, hx2, hx3⟩ := hX0 x (le_trans (le_max_left _ _) hxX)
  have hxpos : 0 < x := by linarith
  have hx1' : 1 < x := by linarith
  set u := x ^ c with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1'.le hc0.le
  have hu0 : 0 < u := by linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos hx1'
  -- L^2 bound
  have hLr : L ≤ δ * x ^ r := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0,
      abs_of_pos (Real.rpow_pos_of_pos hxpos r)] at hx3
    exact hx3
  have hxr2 : (x ^ r) ^ 2 * u = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, hu, ← Real.rpow_add hxpos]
    rw [hr]; push_cast; ring_nf; exact Real.rpow_one x
  have hLL : 16 * L ^ 2 * u < c * e * q * x := by
    have h1 : L ^ 2 ≤ δ ^ 2 * (x ^ r) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hLr 2
    have hxr0 : 0 < (x ^ r) ^ 2 := by positivity
    have h2 : L ^ 2 * u ≤ δ ^ 2 * x := by
      rw [← hxr2]; nlinarith
    have h3 : δ ^ 2 * x < K * x := mul_lt_mul_of_pos_right hδK hxpos
    rw [hK] at h3
    nlinarith
  -- A bound
  have hA := upper403 c x hc0 hxpos.le
  -- B bound
  set M := ⌊x / e⌋₊ with hM
  have hxe : 2 ≤ x / e := by rw [le_div_iff₀ he0]; linarith
  have hM1 : x / (2 * e) ≤ (M : ℝ) := by
    have := Nat.sub_one_lt_floor (x / e)
    have h' : x / (2 * e) = x / e / 2 := by field_simp
    rw [h']; linarith
  have hMle : (M : ℝ) ≤ x := by
    have := Nat.floor_le (show 0 ≤ x / e by positivity)
    have : x / e ≤ x := div_le_self hxpos.le he1.le
    linarith
  set w := (M : ℝ) ^ c with hw
  have hwq : q * u ≤ w := by
    have h1 : (x / (2 * e)) ^ c ≤ w := Real.rpow_le_rpow (by positivity) hM1 hc0.le
    rw [Real.div_rpow hxpos.le (by positivity)] at h1
    rw [hq]
    calc 1 / (2 * e) ^ c * u = u / (2 * e) ^ c := by ring
      _ ≤ w := h1
  have hwu : w ≤ u := Real.rpow_le_rpow (by positivity) hMle hc0.le
  set z := ⌊w⌋₊ with hz
  have hz1 : w - 1 < (z : ℝ) := Nat.sub_one_lt_floor w
  have hzw : (z : ℝ) ≤ w := Nat.floor_le (by positivity)
  have hz801 : 801 ≤ (z : ℝ) := by linarith
  have hcheb := logz403 z hz801
  have hlogz : Real.log z ≤ L := by
    have h1 : Real.log z ≤ Real.log u := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log u = c * L := Real.log_rpow hxpos c
    nlinarith
  have hB := lower403 c (x / e) hc0 hc1.le
  have hB' : (Nat.primeCounting z : ℝ) ≤ (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) := by
    exact_mod_cast hB
  have hpi0 : (0:ℝ) ≤ Nat.primeCounting z := by positivity
  have hBL : q * u / 4 ≤ (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) * L := by
    have h1 : (Nat.primeCounting z : ℝ) * Real.log z ≤ (Nat.primeCounting z : ℝ) * L :=
      mul_le_mul_of_nonneg_left hlogz hpi0
    have h2 : (Nat.primeCounting z : ℝ) * L ≤ (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) * L :=
      mul_le_mul_of_nonneg_right hB' hL0.le
    linarith
  have := core403 _ _ u L x q c e (by positivity) hA hu1 hL0 hc0 he0 hxpos hBL hLL
  simpa [mul_assoc, mul_div_assoc] using this
