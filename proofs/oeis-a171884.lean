import OMAStatements.S_oeis_a171884

namespace OMA.S_oeis_a171884

private theorem pow_pos_nat (k : ℕ) : 0 < (3 : ℕ) ^ k := by positivity

private theorem a_one : a 1 = 0 := by decide

private theorem a_two : a 2 = 1 := by decide

private theorem a_three : a 3 = 3 := by decide

private theorem log_block {k n : ℕ} (hl : 2 * 3 ^ k < n) (hu : n ≤ 6 * 3 ^ k) :
    Nat.log 3 ((n - 1) / 2) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

private theorem a_low {k r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 2 * 3 ^ k) :
    a (2 * 3 ^ k + 2 * r - 1) = 5 * 3 ^ k - 1 - r := by
  have ht := pow_pos_nat k
  unfold a
  rw [if_neg (by omega), log_block (k := k) (by omega) (by omega)]
  dsimp only
  have hj : (2 * 3 ^ k + 2 * r - 1 - 2 * 3 ^ k) = 2 * r - 1 := by omega
  rw [hj, if_pos (by omega), show (2 * r - 1 + 1) / 2 = r by omega]

private theorem a_high {k r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 2 * 3 ^ k) :
    a (2 * 3 ^ k + 2 * r) = 7 * 3 ^ k - 2 + r := by
  have ht := pow_pos_nat k
  unfold a
  rw [if_neg (by omega), log_block (k := k) (by omega) (by omega)]
  dsimp only
  have hj : (2 * 3 ^ k + 2 * r - 2 * 3 ^ k) = 2 * r := by omega
  rw [hj, if_neg (by omega), show (2 * r) / 2 = r by omega]

private theorem index_cases (n : ℕ) (hn : 3 ≤ n) :
    ∃ k r : ℕ, 1 ≤ r ∧ r ≤ 2 * 3 ^ k ∧
      (n = 2 * 3 ^ k + 2 * r - 1 ∨ n = 2 * 3 ^ k + 2 * r) := by
  let q := (n - 1) / 2
  let k := Nat.log 3 q
  have hq : q ≠ 0 := by dsimp [q]; omega
  have hlo : 3 ^ k ≤ q := Nat.pow_log_le_self 3 hq
  have hhi : q < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) q
  rw [pow_succ] at hhi
  have hqdef : q = (n - 1) / 2 := rfl
  refine ⟨k, (n - 2 * 3 ^ k + 1) / 2, ?_, ?_, ?_⟩ <;> omega

private theorem a_at_boundary (k : ℕ) : a (2 * 3 ^ k) = 3 * 3 ^ k - 2 := by
  cases k with
  | zero => exact a_two
  | succ k =>
    rw [pow_succ]
    have h := a_high (k := k) (r := 2 * 3 ^ k) (by have := pow_pos_nat k; omega) le_rfl
    rw [show 2 * (3 ^ k * 3) = 2 * 3 ^ k + 2 * (2 * 3 ^ k) by omega, h]
    omega

private theorem bound (n : ℕ) (hn : 1 ≤ n) : 2 * a n ≤ 7 * n := by
  by_cases h : 3 ≤ n
  · obtain ⟨k, r, hr, hu, hl | hh⟩ := index_cases n h
    · rw [hl, a_low hr hu]
      omega
    · rw [hh, a_high hr hu]
      omega
  · interval_cases n <;> decide

private theorem block_data {n : ℕ} (hn : 3 ≤ n) :
    ∃ k r : ℕ, 1 ≤ r ∧ r ≤ 2 * 3 ^ k ∧
      ((n = 2 * 3 ^ k + 2 * r - 1 ∧ a n = 5 * 3 ^ k - 1 - r) ∨
       (n = 2 * 3 ^ k + 2 * r ∧ a n = 7 * 3 ^ k - 2 + r)) := by
  obtain ⟨k, r, hr, hu, hl | hh⟩ := index_cases n hn
  · exact ⟨k, r, hr, hu, Or.inl ⟨hl, hl ▸ a_low hr hu⟩⟩
  · exact ⟨k, r, hr, hu, Or.inr ⟨hh, hh ▸ a_high hr hu⟩⟩

private theorem separated_blocks {k l : ℕ} (h : k < l) :
    9 * 3 ^ k ≤ 3 * 3 ^ l := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show k + 1 ≤ l by omega)
  rw [pow_succ] at hp
  omega

private theorem value_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ a n := by
  obtain ⟨k, r, hr, hu, ⟨_, hv⟩ | ⟨_, hv⟩⟩ := block_data hn
  all_goals have := pow_pos_nat k; omega

private theorem a_injOn : Set.InjOn a (Set.Ici 1) := by
  intro m hm n hn heq
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  by_cases hm' : m ≤ 2
  · have ha : a m = m - 1 := if_pos hm'
    by_cases hn' : n ≤ 2
    · have hb : a n = n - 1 := if_pos hn'
      omega
    · have hb := value_ge_two (n := n) (by omega)
      omega
  by_cases hn' : n ≤ 2
  · have ha := value_ge_two (n := m) (by omega)
    have hb : a n = n - 1 := if_pos hn'
    omega
  obtain ⟨k, r, hr, hru, ⟨hmk, hvm⟩ | ⟨hmk, hvm⟩⟩ := block_data (n := m) (by omega)
  all_goals
    obtain ⟨l, s, hs, hsu, ⟨hnl, hvn⟩ | ⟨hnl, hvn⟩⟩ := block_data (n := n) (by omega)
    all_goals
      have hpk := pow_pos_nat k
      have hpl := pow_pos_nat l
      rcases lt_trichotomy k l with hkl | rfl | hlk
      · have := separated_blocks hkl
        omega
      · omega
      · have := separated_blocks hlk
        omega

private theorem value_before {n k : ℕ} (hn : n ≤ 2 * 3 ^ k) : a n ≤ 3 * 3 ^ k - 2 := by
  have hk := pow_pos_nat k
  by_cases hn' : n ≤ 2
  · have ha : a n = n - 1 := if_pos hn'
    omega
  obtain ⟨l, r, hr, hru, ⟨hnl, hv⟩ | ⟨hnl, hv⟩⟩ := block_data (n := n) (by omega)
  all_goals
    have hl := pow_pos_nat l
    have hlt : l < k := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hle
      omega
    have := separated_blocks hlt
    omega

private theorem value_after {n k : ℕ} (hn : 2 * 3 ^ k < n) : 3 * 3 ^ k - 1 ≤ a n := by
  have hk := pow_pos_nat k
  obtain ⟨l, r, hr, hru, ⟨hnl, hv⟩ | ⟨hnl, hv⟩⟩ := block_data (n := n) (by omega)
  all_goals
    have hl := pow_pos_nat l
    have hle : k ≤ l := by
      by_contra! hlt
      have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show l + 1 ≤ k by omega)
      rw [pow_succ] at hp
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hle
    omega

private theorem next_low {k r : ℕ} (hr : 1 ≤ r) (hu : r < 2 * 3 ^ k) :
    a (2 * 3 ^ k + 2 * r + 1) = 5 * 3 ^ k - 1 - (r + 1) := by
  rw [show 2 * 3 ^ k + 2 * r + 1 = 2 * 3 ^ k + 2 * (r + 1) - 1 by omega,
    a_low (by omega) (by omega)]

private theorem first_low_next_block (k : ℕ) :
    a (6 * 3 ^ k + 1) = 15 * 3 ^ k - 2 := by
  have ht := pow_pos_nat k
  rw [show 6 * 3 ^ k + 1 = 2 * 3 ^ (k + 1) + 2 * 1 - 1 by rw [pow_succ]; omega,
    a_low (by decide : 1 ≤ (1 : ℕ)) (by rw [pow_succ]; omega), pow_succ]
  omega

private theorem a_step {n : ℕ} (hn : 1 ≤ n) : Nat.dist (a (n + 1)) (a n) = n := by
  by_cases h : 3 ≤ n
  · obtain ⟨k, r, hr, hu, ⟨he, hv⟩ | ⟨he, hv⟩⟩ := block_data h
    · have ht := pow_pos_nat k
      have hsu : a (n + 1) = 7 * 3 ^ k - 2 + r := by
        rw [show n + 1 = 2 * 3 ^ k + 2 * r by omega, a_high hr hu]
      unfold Nat.dist
      omega
    · have ht := pow_pos_nat k
      by_cases hh : r < 2 * 3 ^ k
      · have hsu : a (n + 1) = 5 * 3 ^ k - 1 - (r + 1) := by rw [he, next_low hr hh]
        unfold Nat.dist
        omega
      · have hsu : a (n + 1) = 15 * 3 ^ k - 2 := by
          rw [show n + 1 = 6 * 3 ^ k + 1 by omega, first_low_next_block]
        unfold Nat.dist
        omega
  · interval_cases n <;> decide

private theorem cannot_repeat {b : ℕ → ℕ} (hb : Set.InjOn b (Set.Ici 1)) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (heq : b i = b j) : False :=
  (Nat.ne_of_lt hij) (hb hi (show 1 ≤ j by omega) heq)

/-- A downward deviation from a low term either hits an earlier value or leaves
no possible next step. -/
private theorem low_cannot_descend {b : ℕ → ℕ} (hinj : Set.InjOn b (Set.Ici 1))
    (hstep : ∀ i : ℕ, 1 ≤ i → Nat.dist (b (i + 1)) (b i) = i)
    {n k r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 2 * 3 ^ k)
    (hn : n = 2 * 3 ^ k + 2 * r - 1)
    (hprefix : ∀ i : ℕ, 1 ≤ i → i ≤ n → a i = b i)
    (hdown : b (n + 1) + n = b n) : False := by
  have ht := pow_pos_nat k
  have hv : b n = 5 * 3 ^ k - 1 - r := by
    rw [← hprefix n (by omega) le_rfl, hn, a_low hr hu]
  cases k with
  | zero =>
    norm_num at hu hn hv
    have hb1 : b 1 = 0 := (hprefix 1 le_rfl (by omega)).symm.trans a_one
    exact cannot_repeat hinj (i := 1) (j := n + 1) le_rfl (by omega) (by omega)
  | succ k =>
    have hp := pow_pos_nat k
    rw [pow_succ] at hu hn hv
    by_cases h : r = 1 ∨ n + 1 ≤ b (n + 1)
    · -- The deviation is in the preceding block's high interval.
      let s := b (n + 1) - (7 * 3 ^ k - 2)
      have hs : 1 ≤ s := by
        dsimp [s]
        rcases h with h | h <;> omega
      have hsu : s ≤ 2 * 3 ^ k := by dsimp [s]; omega
      have he : b (2 * 3 ^ k + 2 * s) = b (n + 1) := by
        rw [← hprefix _ (by omega) (by omega), a_high hs hsu]
        dsimp [s]
        omega
      exact cannot_repeat hinj (by omega) (by omega) he
    · -- The next move must go up and would repeat the preceding low term.
      push Not at h
      have hnext := hstep (n + 1) (by omega)
      unfold Nat.dist at hnext
      have hvprev := a_low (k := k + 1) (r := r - 1)
        (by omega) (by rw [pow_succ]; omega)
      rw [pow_succ] at hvprev
      have he : b (2 * (3 ^ k * 3) + 2 * (r - 1) - 1) = b (n + 1 + 1) := by
        rw [← hprefix _ (by omega) (by omega), hvprev]
        omega
      exact cannot_repeat hinj (by omega) (by omega) he

private theorem lex_step {b : ℕ → ℕ} (hinj : Set.InjOn b (Set.Ici 1))
    (hstep : ∀ i : ℕ, 1 ≤ i → Nat.dist (b (i + 1)) (b i) = i)
    {n : ℕ} (hn : 1 ≤ n) (hprefix : ∀ i : ℕ, 1 ≤ i → i ≤ n → a i = b i) :
    a (n + 1) ≤ b (n + 1) := by
  have hb := hstep n hn
  unfold Nat.dist at hb
  have he := hprefix n hn le_rfl
  by_cases h : 3 ≤ n
  · obtain ⟨k, r, hr, hu, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩ := block_data h
    · have hp := pow_pos_nat k
      have ha : a (n + 1) = 7 * 3 ^ k - 2 + r := by
        rw [show n + 1 = 2 * 3 ^ k + 2 * r by omega, a_high hr hu]
      rw [ha]
      by_contra! hlt
      exact low_cannot_descend hinj hstep hr hu hi hprefix (by omega)
    · have hp := pow_pos_nat k
      by_cases hmore : r < 2 * 3 ^ k
      · have ha : a (n + 1) = 5 * 3 ^ k - 1 - (r + 1) := by
          rw [hi, next_low hr hmore]
        rw [ha]
        omega
      · have hs : n + 1 = 6 * 3 ^ k + 1 := by omega
        have ha : a (n + 1) = 15 * 3 ^ k - 2 := hs ▸ first_low_next_block k
        rw [ha]
        by_contra! hlt
        have hprev := hprefix (2 * 3 ^ k) (by omega) (by omega)
        rw [a_at_boundary] at hprev
        have hre : b (2 * 3 ^ k) = b (n + 1) := by omega
        exact cannot_repeat hinj (by omega) (by omega) hre
  · interval_cases n
    · have h1 : b 1 = 0 := he.symm.trans a_one
      change b 2 - b 1 + (b 1 - b 2) = 1 at hb
      change a 2 ≤ b 2
      rw [a_two]
      omega
    · have h2 : b 2 = 1 := he.symm.trans a_two
      change b 3 - b 2 + (b 2 - b 3) = 2 at hb
      change a 3 ≤ b 3
      rw [a_three]
      omega

/-- Song's explicit formula meets the title's injectivity, step, and minimality conditions. -/
private theorem a_matches_title :
    Set.InjOn a (Set.Ici 1) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.dist (a (n + 1)) (a n) = n) ∧
    ∀ b : ℕ → ℕ, Set.InjOn b (Set.Ici 1) →
      (∀ n : ℕ, 1 ≤ n → Nat.dist (b (n + 1)) (b n) = n) →
      ∀ n : ℕ, 1 ≤ n → (∀ i : ℕ, 1 ≤ i → i < n → a i = b i) → a n ≤ b n := by
  refine ⟨a_injOn, fun _ hn => a_step hn, ?_⟩
  intro b hinj hstep n hn hprefix
  by_cases h : n = 1
  · rw [h, a_one]
    exact Nat.zero_le _
  · have he : n - 1 + 1 = n := by omega
    rw [← he]
    exact lex_step hinj hstep (by omega) (fun i hi hil => hprefix i hi (by omega))

/-- The index of the r-th low term in block k. -/
private def lowIndex (k : ℕ) : ℕ ↪ ℕ where
  toFun r := 2 * 3 ^ k + 2 * r - 1
  inj' := by
    intro r s h
    change 2 * 3 ^ k + 2 * r - 1 = 2 * 3 ^ k + 2 * s - 1 at h
    have hp := pow_pos_nat k
    omega

private def cutoffIndices (k : ℕ) : Finset ℕ :=
  Finset.Icc 2 (2 * 3 ^ k) ∪ (Finset.Icc 1 (2 * 3 ^ k)).map (lowIndex k)

private theorem cutoff_indices_spec {k N n : ℕ}
    (hlo : 5 * 3 ^ k - 2 ≤ N) (hhi : N ≤ 7 * 3 ^ k - 2) (hn : 1 ≤ n) :
    n ∈ cutoffIndices k ↔ 1 ≤ a n ∧ a n ≤ N := by
  have ht := pow_pos_nat k
  simp only [cutoffIndices, Finset.mem_union, Finset.mem_Icc, Finset.mem_map]
  constructor
  · rintro (⟨h2, hbefore⟩ | ⟨r, ⟨hr, hu⟩, rfl⟩)
    · have hval := value_before hbefore
      refine ⟨?_, by omega⟩
      by_cases h : n = 2
      · simp [h, a_two]
      · have := value_ge_two (n := n) (by omega)
        omega
    · change 1 ≤ a (2 * 3 ^ k + 2 * r - 1) ∧ a (2 * 3 ^ k + 2 * r - 1) ≤ N
      rw [a_low hr hu]
      omega
  · rintro ⟨hp, hval⟩
    by_cases hbefore : n ≤ 2 * 3 ^ k
    · left
      refine ⟨?_, hbefore⟩
      by_contra! h2
      have h : n = 1 := by omega
      rw [h, a_one] at hp
      omega
    · right
      have hcurrent : n ≤ 6 * 3 ^ k := by
        by_contra! hlate
        have hafter := value_after (n := n) (k := k + 1) (by rw [pow_succ]; omega)
        rw [pow_succ] at hafter
        omega
      have hlog := log_block (k := k) (by omega : 2 * 3 ^ k < n) hcurrent
      obtain ⟨l, r, hr, hu, ⟨he, hv⟩ | ⟨he, hv⟩⟩ := block_data (n := n) (by omega)
      all_goals
        have hl := pow_pos_nat l
        have hlog' := log_block (k := l) (by omega : 2 * 3 ^ l < n) (by omega)
        have heq : l = k := hlog'.symm.trans hlog
        rw [heq] at hu he hv
      · exact ⟨r, ⟨hr, hu⟩, he.symm⟩
      · omega

private theorem card_cutoff_indices (k : ℕ) :
    (cutoffIndices k).card = 4 * 3 ^ k - 1 := by
  have ht := pow_pos_nat k
  have hd : Disjoint (Finset.Icc 2 (2 * 3 ^ k))
      ((Finset.Icc 1 (2 * 3 ^ k)).map (lowIndex k)) := by
    rw [Finset.disjoint_left]
    intro n hn hm
    rw [Finset.mem_Icc] at hn
    obtain ⟨r, hr, he⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_Icc] at hr
    change 2 * 3 ^ k + 2 * r - 1 = n at he
    omega
  rw [cutoffIndices, Finset.card_union_of_disjoint hd, Finset.card_map,
    Nat.card_Icc, Nat.card_Icc]
  omega

private theorem cutoff_index_pos {k n : ℕ} (hn : n ∈ cutoffIndices k) : 1 ≤ n := by
  simp only [cutoffIndices, Finset.mem_union, Finset.mem_Icc, Finset.mem_map] at hn
  rcases hn with h | ⟨r, hr, rfl⟩
  · omega
  · change 1 ≤ 2 * 3 ^ k + 2 * r - 1
    have := pow_pos_nat k
    omega

private theorem coverage_at_cutoff {k N : ℕ}
    (hlo : 5 * 3 ^ k - 2 ≤ N) (hhi : N ≤ 7 * 3 ^ k - 2) :
    coverage N = ((4 * 3 ^ k - 1 : ℕ) : ℝ) / (N : ℝ) := by
  classical
  unfold coverage
  have he : (Finset.Icc 1 N).filter (· ∈ values) = (cutoffIndices k).image a := by
    apply Finset.ext
    intro m
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    change ((1 ≤ m ∧ m ≤ N) ∧ (∃ n : ℕ, 1 ≤ n ∧ a n = m)) ↔
      ∃ n ∈ cutoffIndices k, a n = m
    constructor
    · rintro ⟨⟨hm, hu⟩, ⟨n, hn, rfl⟩⟩
      exact ⟨n, (cutoff_indices_spec hlo hhi hn).2 ⟨hm, hu⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      have hpos := cutoff_index_pos hn
      exact ⟨(cutoff_indices_spec hlo hhi hpos).1 hn, ⟨n, hpos, rfl⟩⟩
  have hinj : Set.InjOn a (cutoffIndices k) :=
    a_matches_title.1.mono (fun _ hn => cutoff_index_pos hn)
  rw [he, Finset.card_image_of_injOn hinj, card_cutoff_indices]

open Filter in
private theorem cutoff_tendsto {c : ℕ} (hc : c = 5 ∨ c = 7) :
    Tendsto (fun k : ℕ => coverage (c * 3 ^ k - 2)) atTop (nhds (4 / (c : ℝ))) := by
  have hc0 : (c : ℝ) ≠ 0 := by
    have : c ≠ 0 := by omega
    exact_mod_cast this
  have hinv : Tendsto (fun k : ℕ => ((3 : ℝ) ^ k)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  have hnum : Tendsto (fun k : ℕ => 4 - ((3 : ℝ) ^ k)⁻¹) atTop (nhds 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub hinv
  have hden : Tendsto (fun k : ℕ => (c : ℝ) - 2 * ((3 : ℝ) ^ k)⁻¹)
      atTop (nhds (c : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (c : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
  refine (hnum.div hden hc0).congr fun k => ?_
  change (4 - ((3 : ℝ) ^ k)⁻¹) / ((c : ℝ) - 2 * ((3 : ℝ) ^ k)⁻¹) =
    coverage (c * 3 ^ k - 2)
  have ht := pow_pos_nat k
  have hlo : 5 * 3 ^ k - 2 ≤ c * 3 ^ k - 2 := by rcases hc with rfl | rfl <;> omega
  have hhi : c * 3 ^ k - 2 ≤ 7 * 3 ^ k - 2 := by rcases hc with rfl | rfl <;> omega
  have htwo : 2 ≤ c * 3 ^ k := by rcases hc with rfl | rfl <;> omega
  rw [coverage_at_cutoff hlo hhi, Nat.cast_sub (by omega : 1 ≤ 4 * 3 ^ k), Nat.cast_sub htwo]
  push_cast
  have hp : (3 : ℝ) ^ k ≠ 0 := by positivity
  have hcut : (c : ℝ) * 3 ^ k - 2 ≠ 0 := by
    have hn : c * 3 ^ k - 2 ≠ 0 := by rcases hc with rfl | rfl <;> omega
    have hcast : ((c * 3 ^ k - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    simpa only [Nat.cast_sub htwo, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  field_simp [hp, hcut]

open Filter in
private theorem cutoff_cofinal {c : ℕ} (hc : c = 5 ∨ c = 7) :
    Tendsto (fun k : ℕ => c * 3 ^ k - 2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 3)
  filter_upwards [tendsto_atTop.1 hpow (n + 2)] with k hk
  rcases hc with rfl | rfl <;> omega

open Filter in
private theorem no_natural_density (d : ℝ) : ¬ Tendsto coverage atTop (nhds d) := by
  intro h
  have cl : (5 : ℕ) = 5 ∨ (5 : ℕ) = 7 := Or.inl rfl
  have cu : (7 : ℕ) = 5 ∨ (7 : ℕ) = 7 := Or.inr rfl
  have hl := tendsto_nhds_unique (h.comp (cutoff_cofinal cl)) (cutoff_tendsto cl)
  have hu := tendsto_nhds_unique (h.comp (cutoff_cofinal cu)) (cutoff_tendsto cu)
  have he := hl.symm.trans hu
  norm_num at he

end OMA.S_oeis_a171884

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a171884.main) := by
  intro h
  exact OMA.S_oeis_a171884.no_natural_density (2 / 3) h.2
