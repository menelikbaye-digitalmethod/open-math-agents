import OMAStatements.S_mo_332540
-- Credit: @LordMike. Shortened from the proof by @Solfanbtc.
open Finset Nat Real


open Asymptotics Filter Finset

namespace OMA.S_mo_332540.Disproof

private lemma count_prime_two : count Nat.Prime 2 = 0 := by
  rw [Nat.count_eq_zero ⟨2, prime_two⟩]
  exact (nth_mem_of_infinite infinite_setOfPred_prime 0).two_le

private lemma nth_prime_zero : nth Nat.Prime 0 = 2 := by
  have h := nth_count prime_two
  rwa [count_prime_two] at h

private lemma count_prime_three : count Nat.Prime 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, count_succ, count_prime_two, if_pos prime_two]

private lemma nth_prime_one : nth Nat.Prime 1 = 3 := by
  have h := nth_count prime_three
  rwa [count_prime_three] at h

private lemma prime_gap_ge_two {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (nth Nat.Prime (n + 1) : ℝ) - (nth Nat.Prime n : ℝ) := by
  have hinf := infinite_setOfPred_prime
  have hmono := nth_strictMono hinf
  have ha_prime : Nat.Prime (nth Nat.Prime n) := nth_mem_of_infinite hinf n
  have hb_prime : Nat.Prime (nth Nat.Prime (n + 1)) := nth_mem_of_infinite hinf (n + 1)
  have h2a : 2 < nth Nat.Prime n := by
    simpa [nth_prime_zero] using hmono (pos_of_ne_zero (by omega))
  have hab : nth Nat.Prime n < nth Nat.Prime (n + 1) := hmono (lt_succ_self n)
  have ha_odd : Odd (nth Nat.Prime n) := ha_prime.odd_of_ne_two (by omega)
  have hb_odd : Odd (nth Nat.Prime (n + 1)) := hb_prime.odd_of_ne_two (by omega)
  obtain ⟨ka, hka⟩ := ha_odd
  obtain ⟨kb, hkb⟩ := hb_odd
  have hnat : nth Nat.Prime n + 2 ≤ nth Nat.Prime (n + 1) := by omega
  have hreal : (nth Nat.Prime n : ℝ) + 2 ≤ (nth Nat.Prime (n + 1) : ℝ) := by
    exact_mod_cast hnat
  linarith only [hreal]

private lemma gapCount_zero_eq_one {x : ℝ} (hx : 3 ≤ x) :
    gapCount (· ≤ ·) (1 - 1) x = 1 := by
  classical
  unfold gapCount
  have hset :
      ((range (⌊x⌋₊ + 1)).filter fun n =>
        (nth Nat.Prime (n + 1) : ℝ) ≤ x ∧
          (nth Nat.Prime (n + 1) : ℝ) - (nth Nat.Prime n : ℝ) ≤
            log x ^ ((1 : ℝ) - 1)) = {0} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton, sub_self, rpow_zero]
    constructor
    · rintro ⟨_, _, hgap⟩
      by_contra hn
      have hge := prime_gap_ge_two (one_le_iff_ne_zero.mpr hn)
      linarith only [hgap, hge]
    · rintro rfl
      refine ⟨succ_pos _, ?_, ?_⟩
      · simpa [nth_prime_one] using hx
      · rw [nth_prime_zero, nth_prime_one]
        norm_num
  rw [hset]
  simp

private noncomputable def largeGapSet (x : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊x⌋₊ + 1)).filter fun n =>
    (nth Nat.Prime (n + 1) : ℝ) ≤ x ∧
      (nth Nat.Prime (n + 1) : ℝ) - (nth Nat.Prime n : ℝ) ≥
        log x ^ ((1 : ℝ) + 1)

private lemma gapCount_two_eq_card (x : ℝ) :
    gapCount (· ≥ ·) (1 + 1) x = ((largeGapSet x).card : ℝ) := by
  classical
  unfold gapCount largeGapSet
  congr 2

private lemma rpow_two_eq_sq {a : ℝ} :
    a ^ ((1 : ℝ) + 1) = a ^ (2 : ℕ) := by
  have h11 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [h11, rpow_natCast]

end OMA.S_mo_332540.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332540.main) := by
  classical
  intro hmain
  have h1 := hmain 1 zero_lt_one
  have hev_left : (fun x => OMA.S_mo_332540.gapCount (· ≤ ·) (1 - 1) x) =ᶠ[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact OMA.S_mo_332540.Disproof.gapCount_zero_eq_one hx
  have h1' : (fun x => OMA.S_mo_332540.gapCount (· ≥ ·) (1 + 1) x) ~[atTop]
      (fun _ : ℝ => (1 : ℝ)) :=
    (h1.congr_left hev_left).symm
  have htend : Tendsto (fun x => OMA.S_mo_332540.gapCount (· ≥ ·) (1 + 1) x) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mp h1'
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨X₀, hX₀⟩ := htend (1 / 2) (by norm_num)
  have hcard_one : ∀ x : ℝ, X₀ ≤ x → (OMA.S_mo_332540.Disproof.largeGapSet x).card = 1 := by
    intro x hx
    have hdist := hX₀ x hx
    rw [Real.dist_eq, OMA.S_mo_332540.Disproof.gapCount_two_eq_card] at hdist
    have habs := abs_lt.mp hdist
    set k := (OMA.S_mo_332540.Disproof.largeGapSet x).card
    have hlt2 : (k : ℝ) < (2 : ℕ) := by push_cast; linarith only [habs.2]
    have hgt0 : ((0 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith only [habs.1]
    have hk_lt2 : k < 2 := cast_lt.mp hlt2
    have hk_gt0 : 0 < k := cast_lt.mp hgt0
    omega
  set X : ℝ := max X₀ 3
  have hX_ge_X₀ : X₀ ≤ X := le_max_left _ _
  have hX_ge_3 : 3 ≤ X := le_max_right _ _
  have hX_pos : 0 < X := by linarith only [hX_ge_3]
  have hlogX_pos : 0 < log X := log_pos (by linarith only [hX_ge_3])
  have hcardX : (OMA.S_mo_332540.Disproof.largeGapSet X).card = 1 := hcard_one X hX_ge_X₀
  obtain ⟨n₀, hn₀_eq⟩ := card_eq_one.mp hcardX
  have hn₀_memX : n₀ ∈ OMA.S_mo_332540.Disproof.largeGapSet X := by
    rw [hn₀_eq]
    exact mem_singleton_self n₀
  have hn₀_props := mem_filter.mp hn₀_memX
  have hn₀_rangeX : n₀ < ⌊X⌋₊ + 1 := mem_range.mp hn₀_props.1
  have hn₀_prime_leX : (nth Nat.Prime (n₀ + 1) : ℝ) ≤ X := hn₀_props.2.1
  set g₀ : ℝ := (nth Nat.Prime (n₀ + 1) : ℝ) - (nth Nat.Prime n₀ : ℝ)
  have hg₀_ge : log X ^ ((1 : ℝ) + 1) ≤ g₀ := hn₀_props.2.2
  rw [OMA.S_mo_332540.Disproof.rpow_two_eq_sq] at hg₀_ge
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le (sq_pos_of_pos hlogX_pos) hg₀_ge
  set x₁ : ℝ := exp (sqrt g₀)
  have hlogX_le_sqrt : log X ≤ sqrt g₀ := by
    have hsq := sqrt_le_sqrt hg₀_ge
    rwa [sqrt_sq (le_of_lt hlogX_pos)] at hsq
  have hX_le_x₁ : X ≤ x₁ := by
    calc X = exp (log X) := (exp_log hX_pos).symm
      _ ≤ exp (sqrt g₀) := exp_le_exp.mpr hlogX_le_sqrt
  have hx₁_ge_X₀ : X₀ ≤ x₁ := le_trans hX_ge_X₀ hX_le_x₁
  have hx₁_pos : 0 < x₁ := exp_pos _
  have hlog_x₁ : log x₁ = sqrt g₀ := log_exp _
  have hlog_x₁_pos : 0 < log x₁ := by
    rw [hlog_x₁]
    exact sqrt_pos.mpr hg₀_pos
  have hlog_x₁_rpow : log x₁ ^ ((1 : ℝ) + 1) = g₀ := by
    rw [OMA.S_mo_332540.Disproof.rpow_two_eq_sq, hlog_x₁, sq_sqrt (le_of_lt hg₀_pos)]
  have hn₀_mem_x₁ : n₀ ∈ OMA.S_mo_332540.Disproof.largeGapSet x₁ := by
    unfold OMA.S_mo_332540.Disproof.largeGapSet
    rw [mem_filter, mem_range]
    refine ⟨?_, le_trans hn₀_prime_leX hX_le_x₁, ?_⟩
    · have hfl : ⌊X⌋₊ ≤ ⌊x₁⌋₊ := floor_mono hX_le_x₁
      omega
    · rw [hlog_x₁_rpow]
  have hcard_x₁ : (OMA.S_mo_332540.Disproof.largeGapSet x₁).card = 1 := hcard_one x₁ hx₁_ge_X₀
  have hset_x₁ : OMA.S_mo_332540.Disproof.largeGapSet x₁ = {n₀} := by
    obtain ⟨m, hm⟩ := card_eq_one.mp hcard_x₁
    have hnm : n₀ = m := by
      rw [hm] at hn₀_mem_x₁
      exact mem_singleton.mp hn₀_mem_x₁
    rw [hm, hnm]
  set x₂ : ℝ := (x₁ + ((⌊x₁⌋₊ + 1 : ℕ) : ℝ)) / 2
  have hx₁_lt_ceil : x₁ < ((⌊x₁⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_floor_add_one x₁
  have hx₁_lt_x₂ : x₁ < x₂ := by dsimp only [x₂]; linarith only [hx₁_lt_ceil]
  have hx₂_lt_ceil : x₂ < ((⌊x₁⌋₊ + 1 : ℕ) : ℝ) := by dsimp only [x₂]; linarith only [hx₁_lt_ceil]
  have hx₂_ge_X₀ : X₀ ≤ x₂ := le_trans hx₁_ge_X₀ (le_of_lt hx₁_lt_x₂)
  have hfloor_x₂ : ⌊x₂⌋₊ = ⌊x₁⌋₊ := by
    apply le_antisymm
    · have hlt : ⌊x₂⌋₊ < ⌊x₁⌋₊ + 1 := by
        have hle : (⌊x₂⌋₊ : ℝ) ≤ x₂ := floor_le (le_of_lt (lt_trans hx₁_pos hx₁_lt_x₂))
        have hlt_real : (⌊x₂⌋₊ : ℝ) < ((⌊x₁⌋₊ + 1 : ℕ) : ℝ) := lt_of_le_of_lt hle hx₂_lt_ceil
        exact cast_lt.mp hlt_real
      omega
    · exact floor_mono (le_of_lt hx₁_lt_x₂)
  have hcard_x₂ : (OMA.S_mo_332540.Disproof.largeGapSet x₂).card = 1 := hcard_one x₂ hx₂_ge_X₀
  obtain ⟨n₁, hn₁_eq⟩ := card_eq_one.mp hcard_x₂
  have hn₁_mem_x₂ : n₁ ∈ OMA.S_mo_332540.Disproof.largeGapSet x₂ := by
    rw [hn₁_eq]
    exact mem_singleton_self n₁
  have hn₁_props := mem_filter.mp hn₁_mem_x₂
  have hn₁_range_x₁ : n₁ < ⌊x₁⌋₊ + 1 := by
    have hr := mem_range.mp hn₁_props.1
    rwa [hfloor_x₂] at hr
  have hn₁_prime_le_x₁ : (nth Nat.Prime (n₁ + 1) : ℝ) ≤ x₁ := by
    have hlt_real : (nth Nat.Prime (n₁ + 1) : ℝ) < ((⌊x₁⌋₊ + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt hn₁_props.2.1 hx₂_lt_ceil
    have hlt_nat : nth Nat.Prime (n₁ + 1) < ⌊x₁⌋₊ + 1 := cast_lt.mp hlt_real
    have hle_nat : nth Nat.Prime (n₁ + 1) ≤ ⌊x₁⌋₊ := by omega
    exact le_trans (cast_le.mpr hle_nat) (floor_le (le_of_lt hx₁_pos))
  have hlog_lt : log x₁ < log x₂ :=
    log_lt_log hx₁_pos hx₁_lt_x₂
  have hrpow_lt : log x₁ ^ ((1 : ℝ) + 1) < log x₂ ^ ((1 : ℝ) + 1) := by
    rw [OMA.S_mo_332540.Disproof.rpow_two_eq_sq, OMA.S_mo_332540.Disproof.rpow_two_eq_sq]
    exact sq_lt_sq' (by linarith only [hlog_x₁_pos, hlog_lt]) hlog_lt
  have hn₁_gap_gt : log x₁ ^ ((1 : ℝ) + 1) <
      (nth Nat.Prime (n₁ + 1) : ℝ) - (nth Nat.Prime n₁ : ℝ) :=
    lt_of_lt_of_le hrpow_lt hn₁_props.2.2
  have hn₁_mem_x₁ : n₁ ∈ OMA.S_mo_332540.Disproof.largeGapSet x₁ := by
    unfold OMA.S_mo_332540.Disproof.largeGapSet
    rw [mem_filter, mem_range]
    exact ⟨hn₁_range_x₁, hn₁_prime_le_x₁, le_of_lt hn₁_gap_gt⟩
  rw [hset_x₁, mem_singleton] at hn₁_mem_x₁
  subst hn₁_mem_x₁
  rw [hlog_x₁_rpow] at hn₁_gap_gt
  exact lt_irrefl g₀ hn₁_gap_gt
