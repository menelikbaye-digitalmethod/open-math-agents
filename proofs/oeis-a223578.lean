import OMAStatements.S_oeis_a223578

open Real Set
namespace OMA.S_oeis_a223578

private noncomputable def C (x : ℝ) : ℝ := cot (π / (2 * x))

private lemma C_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt C ((π / 2) / (x * sin (π / (2 * x))) ^ 2) x := by
  have hx0 : 0 < x := by linarith
  have ha : 0 < π / (2 * x) := by positivity
  have hb : π / (2 * x) ≤ π / 4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos] : π / (2 * x) < π)
  have harg := (hasDerivAt_const x π).div ((hasDerivAt_id x).const_mul 2)
    (show 2 * x ≠ 0 by positivity)
  have h := (hasDerivAt_cos _).div (hasDerivAt_sin _) hs.ne'
  have hh := h.comp x harg
  have he := sin_sq_add_cos_sq (π / (2 * x))
  unfold C
  simp only [Real.cot_eq_cos_div_sin]
  refine (show HasDerivAt _ _ x from hh).congr_deriv ?_
  simp only [id_eq, zero_mul, zero_sub]
  rw [show -sin (π / (2 * x)) * sin (π / (2 * x)) -
    cos (π / (2 * x)) * cos (π / (2 * x)) = -1 by linear_combination -he]
  field_simp [hx0.ne', hs.ne']

-- The chord of sine on [0, π / 4] gives the upper bound on the derivative.
private lemma C_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 / π ≤ (π / 2) / (x * sin (π / (2 * x))) ^ 2 ∧
    (π / 2) / (x * sin (π / (2 * x))) ^ 2 ≤ π / 4 := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ 2 / x := by positivity
  have ht' : 2 / x ≤ 1 := (div_le_one hx0).2 hx
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 4 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 (2 / x))
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, sin_pi_div_four] at hc
  have hl : √2 ≤ x * sin (π / (2 * x)) := by
    have h := mul_le_mul_of_nonneg_left hc hx0.le
    rw [show 2 / x * (π / 4) = π / (2 * x) by ring,
      show x * (2 / x * (√2 / 2)) = √2 by field_simp [hx0.ne']] at h
    exact h
  have ha : 0 < π / (2 * x) := by positivity
  have hu : x * sin (π / (2 * x)) ≤ π / 2 := by
    have h := mul_le_mul_of_nonneg_left (sin_lt ha).le hx0.le
    rw [show x * (π / (2 * x)) = π / 2 by field_simp [hx0.ne']] at h
    exact h
  have hs : 0 < x * sin (π / (2 * x)) := (sqrt_pos.2 (by norm_num)).trans_le hl
  have hls := pow_le_pow_left₀ (sqrt_nonneg 2) hl 2
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hls
  have hus := pow_le_pow_left₀ hs.le hu 2
  constructor
  · calc
      2 / π = (π / 2) / (π / 2) ^ 2 := by field_simp [pi_ne_zero]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hus
  · calc
      _ ≤ (π / 2) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hls
      _ = π / 4 := by ring

private lemma C_slope {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    (2 / π) * (b - a) ≤ C b - C a ∧ C b - C a ≤ (π / 4) * (b - a) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope C hab
    (fun x hx => (C_deriv (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (C_deriv (ha.trans hx.1.le)).differentiableAt.differentiableWithinAt)
  have hb := C_bounds (ha.trans hc.1.le)
  rw [← (C_deriv (ha.trans hc.1.le)).deriv, he] at hb
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).mp hb.1, (div_le_iff₀ (sub_pos.mpr hab)).mp hb.2⟩

private noncomputable def g (k : ℕ) : ℤ := ⌈C k⌉

private lemma C_two : C 2 = 1 := by
  norm_num [C, cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four,
    div_self (show √2 / 2 ≠ 0 by positivity)]

private lemma g_one : g 1 = 0 := by
  norm_num [g, C, cot_eq_cos_div_sin]

private lemma g_two : g 2 = 1 := by
  simp [g, C_two]

private lemma slope_lower : (3 : ℝ) / 5 ≤ 2 / π := by
  apply (le_div_iff₀ pi_pos).2
  linarith [pi_lt_d2]

private lemma g_step (k : ℕ) (hk : 1 ≤ k) : g k ≤ g (k + 1) ∧ g (k + 1) ≤ g k + 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · simp [g_one, g_two]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hab : (k : ℝ) < ↑(k + 1 : ℕ) := by push_cast; linarith
  have h := C_slope hk' hab
  push_cast at h
  have he : (k : ℝ) + 1 - k = 1 := by ring
  rw [he, mul_one, mul_one] at h
  unfold g
  push_cast
  refine ⟨Int.ceil_mono (by linarith [h.1, slope_lower]), ?_⟩
  rw [← Int.ceil_add_one]
  exact Int.ceil_mono (by linarith [h.2, pi_lt_four])

private lemma g_double (k : ℕ) (hk : 1 ≤ k) : g k < g (k + 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [g_one]
    exact lt_of_lt_of_le (by simp [g_two]) (g_step 2 (by decide)).1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hab : (k : ℝ) < ↑(k + 2 : ℕ) := by push_cast; linarith
  have h := (C_slope hk' hab).1
  push_cast at h
  have he : (k : ℝ) + 2 - k = 2 := by ring
  rw [he] at h
  unfold g
  rw [Int.lt_ceil]
  push_cast
  linarith [Int.ceil_lt_add_one (C k), slope_lower]

private lemma g_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact ih.trans (g_step b (ha.trans hb)).1

private lemma f_eq (k : ℕ) : f (-(k : ℤ)) = -g k := by
  have h : π / (2 * (↑(-(k : ℤ)) : ℝ)) = -(π / (2 * (k : ℝ))) := by
    push_cast
    rw [mul_neg, div_neg]
  unfold f g C
  rw [h]
  simp [cot_eq_cos_div_sin, div_neg, Int.floor_neg]

private lemma mem578 (k : ℕ) : InA223578 (k + 2) ↔
    g (k + 1) < g (k + 2) ∧ g (k + 2) < g (k + 3) := by
  have h1 : -(↑(k + 2 : ℕ) : ℤ) - 1 = -(↑(k + 3 : ℕ) : ℤ) := by push_cast; ring
  have h2 : -(↑(k + 2 : ℕ) : ℤ) + 1 = -(↑(k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [InA223578, h1, h2, f_eq, f_eq, f_eq]
  simp only [show 2 ≤ k + 2 by omega, true_and, neg_lt_neg_iff]
  exact and_comm


-- A flat step removes both endpoints from the singleton count. The final
-- correction accounts for a flat step with only its first endpoint counted.
open scoped Classical in
private lemma count578 (j : ℕ) :
    (Nat.count InA223578 (j + 2) : ℤ) =
      2 * g (j + 2) - (↑(j + 2 : ℕ) : ℤ) + if g (j + 1) = g (j + 2) then 1 else 0 := by
  classical
  induction j with
  | zero =>
    have h0 : ¬InA223578 0 := fun h => by have := h.1; omega
    have h1 : ¬InA223578 1 := fun h => by have := h.1; omega
    norm_num [Nat.count_succ, h0, h1, g_one, g_two]
  | succ j ih =>
    change (Nat.count InA223578 (j + 2 + 1) : ℤ) = _
    rw [Nat.count_succ, Nat.cast_add, ih, mem578]
    have hp := g_step (j + 1) (by omega)
    have hn := g_step (j + 2) (by omega)
    have hd := g_double (j + 1) (by omega)
    change g (j + 1) < g (j + 3) at hd
    change g (j + 2) ≤ g (j + 3) ∧ g (j + 3) ≤ g (j + 2) + 1 at hn
    simp only [show j + 1 + 1 = j + 2 by omega,
      show j + 1 + 2 = j + 3 by omega] at *
    push_cast
    by_cases h₁ : g (j + 1) = g (j + 2) <;> by_cases h₂ : g (j + 2) = g (j + 3)
    · omega
    · simp [h₁, h₂]
      omega
    · simp [h₂]
      omega
    · have h₃ : g (j + 1) < g (j + 2) ∧ g (j + 2) < g (j + 3) := by omega
      simp [h₁, h₂, h₃]
      omega

private lemma infinite578 : (Set.ofPred InA223578).Infinite := by
  classical
  intro hf
  let m := hf.toFinset.card
  let j := 5 * m + 1
  have hJ : (2 : ℝ) < ↑(j + 2 : ℕ) := by push_cast [j]; linarith [show (0 : ℝ) ≤ m by positivity]
  have hs := (C_slope (a := 2) le_rfl hJ).1
  rw [C_two] at hs
  have hl := mul_le_mul_of_nonneg_right slope_lower (sub_nonneg.mpr hJ.le)
  have hg : C (↑(j + 2 : ℕ)) ≤ (g (j + 2) : ℝ) := Int.le_ceil _
  have hcount := Nat.count_le_card hf (j + 2)
  change Nat.count InA223578 (j + 2) ≤ m at hcount
  have hcast : (Nat.count InA223578 (j + 2) : ℤ) ≤ m := by exact_mod_cast hcount
  rw [count578] at hcast
  have hi : (0 : ℤ) ≤ (if g (j + 1) = g (j + 2) then 1 else 0) := by split <;> decide
  have hz : 2 * g (j + 2) - (↑(j + 2 : ℕ) : ℤ) ≤ m := by omega
  have hr : (2 : ℝ) * (g (j + 2) : ℝ) - (↑(j + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hz
  have hlow := hl.trans hs
  have hj : (↑(j + 2 : ℕ) : ℝ) = 5 * (m : ℝ) + 3 := by push_cast [j]; ring
  linarith only [hlow, hg, hr, hj]

private lemma mem577 (v : ℕ) :
    InA223577 v ↔ 0 < v ∧ ∃! k : ℕ, 1 ≤ k ∧ g k = (v : ℤ) := by
  unfold InA223577
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, ⟨hm, he⟩, hu⟩
    let k := (-m).toNat
    have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hmk : -(k : ℤ) = m := by omega
    refine ⟨k, ⟨by omega, ?_⟩, ?_⟩
    · rw [← hmk, f_eq] at he
      omega
    · rintro l ⟨hl, hv⟩
      have h := hu (-(l : ℤ)) ⟨by omega, by rw [f_eq, hv]⟩
      omega
  · rintro ⟨k, ⟨hk, he⟩, hu⟩
    refine ⟨-(k : ℤ), ⟨by omega, by rw [f_eq, he]⟩, ?_⟩
    rintro m ⟨hm, hv⟩
    let l := (-m).toNat
    have hl : (l : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hml : -(l : ℤ) = m := by omega
    rw [← hml, f_eq] at hv
    have h := hu l ⟨by omega, by omega⟩
    omega

private lemma singleton_iff {k : ℕ} (hk : 2 ≤ k) :
    InA223578 k ↔ ∀ l : ℕ, 1 ≤ l → g l = g k → l = k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [mem578]
  constructor
  · rintro ⟨hp, hn⟩ l hl he
    rcases lt_trichotomy l (j + 2) with h | h | h
    · have := g_mono hl (show l ≤ j + 1 by omega)
      omega
    · exact h
    · have := g_mono (show 1 ≤ j + 3 by omega) (show j + 3 ≤ l by omega)
      omega
  · intro h
    have hp := (g_step (j + 1) (by omega)).1
    have hn : g (j + 2) ≤ g (j + 3) := (g_step (j + 2) (by omega)).1
    exact ⟨lt_of_le_of_ne hp (fun he => by have := h (j + 1) (by omega) he; omega),
      lt_of_le_of_ne hn (fun he => by have := h (j + 3) (by omega) he.symm; omega)⟩

private lemma positive_g {k : ℕ} (hk : 2 ≤ k) : 0 < g k := by
  have h := g_mono (a := 2) (by decide) hk
  rw [g_two] at h
  omega

private noncomputable def values (i : ℕ) : ℕ :=
  (g (Nat.nth InA223578 i)).toNat

private lemma values_cast (i : ℕ) : (values i : ℤ) = g (Nat.nth InA223578 i) :=
  Int.toNat_of_nonneg (positive_g (Nat.nth_mem_of_infinite infinite578 i).1).le

private lemma values_strictMono : StrictMono values := by
  intro a b hab
  have h := (Nat.nth_strictMono infinite578) hab
  have ha := Nat.nth_mem_of_infinite infinite578 a
  have hb := Nat.nth_mem_of_infinite infinite578 b
  have hle := g_mono (show 1 ≤ Nat.nth InA223578 a by have := ha.1; omega) h.le
  have hne : g (Nat.nth InA223578 a) ≠ g (Nat.nth InA223578 b) := by
    intro he
    exact h.ne ((singleton_iff hb.1).1 hb _ (by have := ha.1; omega) he)
  have hlt := lt_of_le_of_ne hle hne
  rw [← values_cast a, ← values_cast b] at hlt
  exact_mod_cast hlt

private lemma values_range : Set.range values = Set.ofPred InA223577 := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    have h := Nat.nth_mem_of_infinite infinite578 i
    refine (mem577 _).2 ⟨?_, ⟨_, ⟨by have := h.1; omega, (values_cast i).symm⟩, ?_⟩⟩
    · have hp := positive_g h.1
      rw [← values_cast i] at hp
      exact_mod_cast hp
    · rintro l ⟨hl, he⟩
      exact (singleton_iff h.1).1 h l hl (he.trans (values_cast i))
  · intro hv
    obtain ⟨hv, k, ⟨hk, he⟩, hu⟩ := (mem577 v).1 hv
    have hk2 : 2 ≤ k := by
      by_contra! hn
      have : k = 1 := by omega
      rw [this, g_one] at he
      omega
    have h := (singleton_iff hk2).2 (fun l hl hl' => hu l ⟨hl, hl'.trans he⟩)
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := InA223578) h
    refine ⟨i, ?_⟩
    have hv' := values_cast i
    rw [hi, he] at hv'
    exact_mod_cast hv'

private lemma values_eq_nth (i : ℕ) : values i = Nat.nth InA223577 i := by
  have hi : (Set.ofPred InA223577).Infinite :=
    values_range ▸ Set.infinite_range_of_injective values_strictMono.injective
  have hvalid (j : ℕ) (hf : (Set.ofPred InA223577).Finite) : j < hf.toFinset.card :=
    (hi hf).elim
  refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn values ?_ ?_
    (values_strictMono.strictMonoOn _) (hvalid i)
  · intro v hv
    obtain ⟨j, hj⟩ := values_range.symm ▸ hv
    exact ⟨j, hvalid j, hj⟩
  · intro j _
    rw [← values_range]
    exact ⟨j, rfl⟩

private lemma result (n : ℕ) (hn : 1 ≤ n) :
    (A223578 n : ℤ) = 2 * (A223577 n : ℤ) - n + 1 := by
  classical
  let i := n - 1
  let k := Nat.nth InA223578 i
  have hk : InA223578 k := Nat.nth_mem_of_infinite infinite578 i
  obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := hk.1; omega⟩
  have hc : Nat.count InA223578 k = i := Nat.count_nth_of_infinite infinite578 i
  have hg := values_cast i
  rw [values_eq_nth] at hg
  change (A223577 n : ℤ) = g k at hg
  have h := count578 j
  have hne := ((mem578 j).1 (hj ▸ hk)).1.ne
  rw [if_neg hne, add_zero, ← hj, hc, ← hg] at h
  change (k : ℤ) = _
  dsimp [i] at h
  omega

end OMA.S_oeis_a223578

theorem OMA.solution : type_of% @OMA.S_oeis_a223578.main :=
  OMA.S_oeis_a223578.result
