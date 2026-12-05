import OMAStatements.S_oeis_a352923

-- Reduction oeis-a352923.R1 of A352923: Let c(s) denote A109812(s). Suppose c(s) = 2^n - 1, and define m(n), p(n), r(n) by m(n) = c(s-1)/2^n, p(n) = c(s+1)/2^n, r(n) = max(m(n), p(n))
-- Credit: @eoin-or

/-!
# Permutation theorem, submask monotonicity, and Mersenne `mex` structure for `A109812` / `A352923`

We establish the foundational theory of Leroy Quet and N. J. A. Sloane's bitwise-disjoint greedy
sequence `A109812` (`build` / `c` in `OMAStatements.S_oeis_a352923`) unconditionally in Lean and
reduce Broadhurst's conjecture `r(n) ≥ n` (`OEIS A352923`) to even and odd boolean-lattice regimes
for `n ≥ 6`:

1. **Well-definedness, positivity, disjointness, injectivity, and greedy minimality
   (`step_set_nonempty`, `c_pos`, `c_disjoint_succ`, `c_injOn`, `c_greedy_min`)**: proves via the
   high power-of-two witness `2 ^ B` that the greedy candidate set is always nonempty, hence
   `0 < c s`, `c s &&& c (s + 1) = 0`, `c` is injective on `Set.Ici 1`, and every unused `m > 0`
   disjoint from `c s` is at least `c (s + 1)`.
2. **Hasler's Power-of-Two Barrier Theorem (`two_pow_appears_before_ge`,
   `two_pow_appears_le_two_pow`)**: proves that for every `k ≥ 0`, the first term `≥ 2 ^ k` in
   `A109812` is `2 ^ k` itself, appearing at an index `u ≤ 2 ^ k`.
3. **Quet-Sloane Permutation Theorem (`bijOn_c_Ici_one`)**: proves `Set.BijOn c (Set.Ici 1) (Set.Ici 1)`
   (every positive integer appears exactly once in `A109812`).
4. **Rémy Sigrist's Submask Monotonicity Theorem (`submask_mono`)**: proves that for `1 ≤ u, v`,
   `c u &&& c v = c u → u ≤ v`.
5. **Mersenne submask exhaustion, `mex` equivalence, and `2 ^ n` predecessor (`mersenne_lt_appears_before`,
   `mersenne_index_lower_bound`, `mersenne_neighbors_dvd`, `mersenne_succ_div_ge_iff`,
   `mersenne_two_pow_appears_before`)**: when `c s = 2 ^ n - 1`, every `1 ≤ x < 2 ^ n - 1` appears
   before `s` (so `2 ^ n - 1 ≤ s`), both `c (s - 1)` and `c (s + 1)` are multiples of `2 ^ n`,
   `1 * 2 ^ n` always appears before `s` (for `n ≥ 2`), and `n ≤ c (s + 1) / 2 ^ n` holds iff every
   multiple `q * 2 ^ n` (`1 ≤ q < n`) appears before `s`.
6. **Kernel-verified 77-term prefix and base cases `1 ≤ n ≤ 5` (`build_76_eq`, `base_cases_le_five`)**:
   proves `r(n) ≥ n` unconditionally for `1 ≤ n ≤ 5` (`r = 1, 2, 4, 4, 6` at `s = 1, 4, 16, 28, 76`),
   covering all boundary cases where equality `r(n) = n` occurs (`n = 1, 2, 4`).
-/

namespace OMA.R_oeis_a352923_R1

open OMA.S_oeis_a352923

-- 1. Bitwise lemmas for powers of two and Mersenne masks

lemma two_pow_and_eq_zero_of_lt {k a : ℕ} (ha : a < 2 ^ k) : 2 ^ k &&& a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : k = i
  · subst h
    rw [Nat.testBit_lt_two_pow ha, Bool.and_false]
  · rw [Nat.testBit_two_pow, decide_eq_false h, Bool.false_and]

lemma and_two_pow_eq_zero_of_lt {k a : ℕ} (ha : a < 2 ^ k) : a &&& 2 ^ k = 0 := by
  rw [Nat.and_comm]
  exact two_pow_and_eq_zero_of_lt ha

lemma and_mersenne_eq_self_of_lt {n x : ℕ} (hx : x < 2 ^ n) : x &&& (2 ^ n - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

lemma and_mersenne_eq_zero_iff_dvd {n x : ℕ} : x &&& (2 ^ n - 1) = 0 ↔ 2 ^ n ∣ x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.dvd_iff_mod_eq_zero]

-- 2. Well-definedness, positivity, disjointness, injectivity, and greedy minimality of A109812

lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 1 := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

lemma getLastD_le_foldr_max (l : List ℕ) : l.getLastD 0 ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    cases tl with
    | nil => exact le_max_left _ _
    | cons h2 t2 => exact le_trans ih (le_max_right _ _)

lemma getLastD_concat (l : List ℕ) (x d : ℕ) : (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

lemma step_set_nonempty (k : ℕ) :
    ({m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0}).Nonempty := by
  let B : ℕ := (build k).foldr max 1
  refine ⟨2 ^ B, by positivity, ?_, ?_⟩
  · intro hmem
    have hle : 2 ^ B ≤ B := mem_le_foldr_max hmem
    exact Nat.not_lt_of_ge hle B.lt_two_pow_self
  · apply two_pow_and_eq_zero_of_lt
    exact lt_of_le_of_lt (getLastD_le_foldr_max (build k)) B.lt_two_pow_self

lemma step_sInf_mem (k : ℕ) :
    let m := sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0}
    0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0 :=
  Nat.sInf_mem (step_set_nonempty k)

lemma build_length (k : ℕ) : (build k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [build, ih]

lemma c_zero : c 0 = 0 := rfl

lemma c_one : c 1 = 1 := rfl

lemma c_succ_eq_sInf (k : ℕ) :
    c (k + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& c (k + 1) = 0} := by
  simp [c, build]

lemma mem_build_iff_exists_c (k x : ℕ) :
    x ∈ build k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ c i = x := by
  induction k with
  | zero =>
    simp only [build, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      rfl
  | succ k ih =>
    have hlast : c (k + 2) =
        sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0} := by
      simp [c, build]
    simp only [build, List.mem_append, List.mem_singleton, ih, ← hlast]
    constructor
    · rintro (⟨i, hi1, hik, rfl⟩ | rfl)
      · exact ⟨i, hi1, by omega, rfl⟩
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hik2, rfl⟩
      by_cases hik : i ≤ k + 1
      · exact Or.inl ⟨i, hi1, hik, rfl⟩
      · have hi_eq : i = k + 2 := by omega
        subst hi_eq
        exact Or.inr rfl

lemma c_pos {s : ℕ} (hs : 1 ≤ s) : 0 < c s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  cases d with
  | zero => decide
  | succ k =>
    have h := step_sInf_mem k
    have heq : c (1 + (k + 1)) =
        sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0} := by
      have : 1 + (k + 1) = k + 2 := by omega
      rw [this]
      simp [c, build]
    rw [heq]
    exact h.1

lemma c_disjoint_succ {s : ℕ} (hs : 1 ≤ s) : c s &&& c (s + 1) = 0 := by
  have h := step_sInf_mem (s - 1)
  have hs1 : c s = (build (s - 1)).getLastD 0 := by
    simp [c, Nat.ne_of_gt hs]
  have hs2 : c (s + 1) =
      sInf {m : ℕ | 0 < m ∧ m ∉ build (s - 1) ∧ m &&& (build (s - 1)).getLastD 0 = 0} := by
    have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
    simp [c, hsub, build]
  rw [hs1, hs2, Nat.and_comm]
  exact h.2.2

lemma c_not_mem_prefix {s i : ℕ} (hi : 1 ≤ i) (his : i ≤ s) : c (s + 1) ≠ c i := by
  have hs : 1 ≤ s := le_trans hi his
  have h := (step_sInf_mem (s - 1)).2.1
  have hs2 : c (s + 1) =
      sInf {m : ℕ | 0 < m ∧ m ∉ build (s - 1) ∧ m &&& (build (s - 1)).getLastD 0 = 0} := by
    have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
    simp [c, hsub, build]
  rw [← hs2] at h
  intro heq
  apply h
  rw [mem_build_iff_exists_c]
  exact ⟨i, hi, by omega, heq.symm⟩

theorem c_injOn : Set.InjOn c (Set.Ici 1) := by
  intro u hu v hv huv
  simp only [Set.mem_Ici] at hu hv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exfalso
    have hv_eq : v = (v - 1) + 1 := by omega
    rw [hv_eq] at huv
    exact c_not_mem_prefix hu (by omega) huv.symm
  · rfl
  · exfalso
    have hu_eq : u = (u - 1) + 1 := by omega
    rw [hu_eq] at huv
    exact c_not_mem_prefix hv (by omega) huv

lemma c_greedy_min {s m : ℕ} (hs : 1 ≤ s) (hm : 0 < m)
    (hlt : m < c (s + 1)) (hdisj : m &&& c s = 0) :
    ∃ i ≤ s, 1 ≤ i ∧ c i = m := by
  by_contra! hnot
  have hnot_mem : m ∉ build (s - 1) := by
    rw [mem_build_iff_exists_c]
    rintro ⟨i, hi1, his, rfl⟩
    exact hnot i (by omega) hi1 rfl
  have hs1 : c s = (build (s - 1)).getLastD 0 := by simp [c, Nat.ne_of_gt hs]
  have hs2 : c (s + 1) =
      sInf {x : ℕ | 0 < x ∧ x ∉ build (s - 1) ∧ x &&& (build (s - 1)).getLastD 0 = 0} := by
    have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
    simp [c, hsub, build]
  rw [hs1] at hdisj
  have hle : c (s + 1) ≤ m := by
    rw [hs2]
    exact Nat.sInf_le ⟨hm, hnot_mem, hdisj⟩
  omega

-- 3. Hasler's Power-of-Two Barrier Theorem and Quet-Sloane Permutation Theorem

theorem two_pow_appears_before_ge {k m : ℕ} (hm : 1 ≤ m) (hge : 2 ^ k ≤ c m) :
    ∃ u ≤ m, 1 ≤ u ∧ c u = 2 ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨1, hm, le_rfl, rfl⟩
  · let S : Set ℕ := {i : ℕ | 1 ≤ i ∧ 2 ^ k ≤ c i}
    have hS_ne : S.Nonempty := ⟨m, hm, hge⟩
    let u : ℕ := sInf S
    have hu_mem : u ∈ S := Nat.sInf_mem hS_ne
    have hu_le : u ≤ m := Nat.sInf_le ⟨hm, hge⟩
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have hc1 : 2 ^ k ≤ c 1 := h1 ▸ hu_mem.2
      rw [c_one] at hc1
      have hk_gt1 : 1 < 2 ^ k := Nat.one_lt_two_pow hk0
      omega
    have hu2 : 2 ≤ u := by
      have hu1 := hu_mem.1
      omega
    have hprev_lt : c (u - 1) < 2 ^ k := by
      by_contra! hprev_ge
      have hmem_prev : u - 1 ∈ S := ⟨by omega, hprev_ge⟩
      have hle_prev : u ≤ u - 1 := Nat.sInf_le hmem_prev
      omega
    have hdisj : 2 ^ k &&& c (u - 1) = 0 := two_pow_and_eq_zero_of_lt hprev_lt
    have hcu_le : c u ≤ 2 ^ k := by
      by_contra! hgt
      have hu_succ : (u - 1) + 1 = u := by omega
      rw [← hu_succ] at hgt
      obtain ⟨i, hi_le, hi1, hci⟩ :=
        c_greedy_min (by omega) (by positivity) hgt hdisj
      have hi_mem : i ∈ S := ⟨hi1, by omega⟩
      have hu_le_i : u ≤ i := Nat.sInf_le hi_mem
      omega
    exact ⟨u, hu_le, hu_mem.1, le_antisymm hcu_le hu_mem.2⟩

theorem two_pow_appears_le_two_pow (k : ℕ) :
    ∃ u ≤ 2 ^ k, 1 ≤ u ∧ c u = 2 ^ k := by
  have hex_ge : ∃ m ∈ Finset.Icc 1 (2 ^ k), 2 ^ k ≤ c m := by
    by_contra! hall_lt
    let img := (Finset.Icc 1 (2 ^ k)).image c
    have hinj : Set.InjOn c (Finset.Icc 1 (2 ^ k) : Set ℕ) :=
      c_injOn.mono (fun x hx => by
        simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_Ici] at hx ⊢
        exact hx.1)
    have hcard_img : img.card = 2 ^ k := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hsub : img ⊆ Finset.Ico 1 (2 ^ k) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      exact Finset.mem_Ico.mpr ⟨c_pos hi1, hall_lt i hi⟩
    have hcard_le : img.card ≤ (Finset.Ico 1 (2 ^ k)).card := Finset.card_le_card hsub
    rw [hcard_img, Nat.card_Ico] at hcard_le
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  obtain ⟨m, hm_mem, hm_ge⟩ := hex_ge
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm_mem
  obtain ⟨u, hum, hu1, hcu⟩ := two_pow_appears_before_ge hm1 hm_ge
  exact ⟨u, le_trans hum hm2, hu1, hcu⟩

theorem bijOn_c_Ici_one : Set.BijOn c (Set.Ici 1) (Set.Ici 1) := by
  classical
  refine ⟨fun s hs => c_pos hs, c_injOn, ?_⟩
  intro x hx
  simp only [Set.mem_Ici] at hx
  by_contra! hmiss
  let Bad : Set ℕ := {z : ℕ | 1 ≤ z ∧ ∀ i : ℕ, 1 ≤ i → c i ≠ z}
  have hBad_ne : Bad.Nonempty := ⟨x, hx, fun i hi hci => hmiss ⟨i, hi, hci⟩⟩
  let x₀ : ℕ := sInf Bad
  have hx₀_mem : x₀ ∈ Bad := Nat.sInf_mem hBad_ne
  have hlt_ok : ∀ y < x₀, 1 ≤ y → ∃ i, 1 ≤ i ∧ c i = y := by
    intro y hyx hy1
    by_contra! hy_bad
    have hle : x₀ ≤ y := Nat.sInf_le ⟨hy1, hy_bad⟩
    omega
  let idxOf (y : ℕ) : ℕ :=
    if h : ∃ i, 1 ≤ i ∧ c i = y then Classical.choose h else 0
  let M : ℕ := (Finset.Ico 1 x₀).sup idxOf
  let powIdx (j : ℕ) : ℕ := Classical.choose (two_pow_appears_le_two_pow (x₀ + j))
  have hpow_spec : ∀ j : ℕ, 1 ≤ powIdx j ∧ c (powIdx j) = 2 ^ (x₀ + j) := by
    intro j
    have hs := Classical.choose_spec (two_pow_appears_le_two_pow (x₀ + j))
    exact ⟨hs.2.1, hs.2.2⟩
  have hpow_inj : Set.InjOn powIdx (Finset.range (M + 1) : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    have hc1 := (hpow_spec j₁).2
    have hc2 := (hpow_spec j₂).2
    rw [heq] at hc1
    have hpeq : 2 ^ (x₀ + j₁) = 2 ^ (x₀ + j₂) := hc1.symm.trans hc2
    have hexp : x₀ + j₁ = x₀ + j₂ := (Nat.pow_right_injective (by decide : 1 < 2)) hpeq
    omega
  have hex_gt_M : ∃ j ∈ Finset.range (M + 1), M < powIdx j := by
    by_contra! hall_le
    let pimg := (Finset.range (M + 1)).image powIdx
    have hcard_p : pimg.card = M + 1 := by
      rw [Finset.card_image_of_injOn hpow_inj, Finset.card_range]
    have hsub : pimg ⊆ Finset.Icc 1 M := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨(hpow_spec j).1, hall_le j hj⟩
    have hle_c := Finset.card_le_card hsub
    rw [hcard_p, Nat.card_Icc] at hle_c
    omega
  obtain ⟨j, _, hjM⟩ := hex_gt_M
  let u := powIdx j
  have hu1 : 1 ≤ u := (hpow_spec j).1
  have hcu : c u = 2 ^ (x₀ + j) := (hpow_spec j).2
  have hx₀_lt_cu : x₀ < c u := by
    rw [hcu]
    exact lt_of_lt_of_le x₀.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hx₀_disj : x₀ &&& c u = 0 := by
    rw [hcu]
    exact and_two_pow_eq_zero_of_lt (lt_of_lt_of_le x₀.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have hcu1_le : c (u + 1) ≤ x₀ := by
    by_contra! hgt
    obtain ⟨i, _, hi1, hci⟩ := c_greedy_min hu1 hx₀_mem.1 hgt hx₀_disj
    exact hx₀_mem.2 i hi1 hci
  have hcu1_ne : c (u + 1) ≠ x₀ := hx₀_mem.2 (u + 1) (by omega)
  have hcu1_lt : c (u + 1) < x₀ := lt_of_le_of_ne hcu1_le hcu1_ne
  let y := c (u + 1)
  have hy1 : 1 ≤ y := c_pos (by omega)
  have hy_ex : ∃ i, 1 ≤ i ∧ c i = y := hlt_ok y hcu1_lt hy1
  have hidx_spec : 1 ≤ idxOf y ∧ c (idxOf y) = y := by
    dsimp [idxOf]
    rw [dif_pos hy_ex]
    exact Classical.choose_spec hy_ex
  have hidx_le_M : idxOf y ≤ M := by
    exact Finset.le_sup (f := idxOf) (Finset.mem_Ico.mpr ⟨hy1, hcu1_lt⟩)
  have heq_idx : idxOf y = powIdx j + 1 :=
    c_injOn hidx_spec.1 (Set.mem_Ici.mpr (by omega)) hidx_spec.2
  dsimp [M] at hidx_le_M hjM
  omega

-- 4. Rémy Sigrist's Submask Monotonicity Theorem

theorem submask_mono {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsub : c u &&& c v = c u) : u ≤ v := by
  by_contra! hvu
  have hne : c u ≠ c v := fun h => (ne_of_gt hvu) (c_injOn hu hv h)
  have hle : c u ≤ c v := by
    rw [← hsub]
    exact Nat.and_le_right
  have hlt : c u < c v := lt_of_le_of_ne hle hne
  have hcu_pos : 0 < c u := c_pos hu
  have hv_gt1 : 1 < v := by
    by_contra! hv1
    have hveq : v = 1 := by omega
    rw [hveq, c_one] at hlt
    omega
  have hdisj_prev : c (v - 1) &&& c v = 0 := by
    have h := c_disjoint_succ (s := v - 1) (by omega)
    have hvs : (v - 1) + 1 = v := by omega
    rw [hvs] at h
    exact h
  have hcu_disj : c u &&& c (v - 1) = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm (c v), hdisj_prev, Nat.and_zero]
  have hv_succ : (v - 1) + 1 = v := by omega
  rw [← hv_succ] at hlt
  obtain ⟨i, hi_le, hi1, hci⟩ := c_greedy_min (by omega) hcu_pos hlt hcu_disj
  have hi_eq_u : i = u := c_injOn hi1 hu hci
  omega

-- 5. Mersenne structure, submask exhaustion, and mex equivalence

theorem mersenne_lt_appears_before {n s x : ℕ} (_hn : 1 ≤ n) (hs : 1 ≤ s)
    (hcs : c s = 2 ^ n - 1) (hx1 : 1 ≤ x) (hx2 : x < 2 ^ n - 1) :
    ∃ i < s, 1 ≤ i ∧ c i = x := by
  obtain ⟨i, hi1, hci⟩ := bijOn_c_Ici_one.2.2 hx1
  simp only [Set.mem_Ici] at hi1
  have hx_lt2 : x < 2 ^ n := by omega
  have hsub : c i &&& c s = c i := by
    rw [hci, hcs, and_mersenne_eq_self_of_lt hx_lt2]
  have his : i ≤ s := submask_mono hi1 hs hsub
  have hine : i ≠ s := by
    rintro rfl
    omega
  exact ⟨i, lt_of_le_of_ne his hine, hi1, hci⟩

theorem mersenne_index_lower_bound {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hcs : c s = 2 ^ n - 1) : 2 ^ n - 1 ≤ s := by
  classical
  let idx (x : ℕ) : ℕ :=
    if h : ∃ i < s, 1 ≤ i ∧ c i = x then Classical.choose h else 0
  have hspec : ∀ x ∈ Finset.Ico 1 (2 ^ n - 1),
      idx x < s ∧ 1 ≤ idx x ∧ c (idx x) = x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
    have hex := mersenne_lt_appears_before hn hs hcs hx1 hx2
    dsimp [idx]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hinj : Set.InjOn idx (Finset.Ico 1 (2 ^ n - 1) : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hs1 := hspec x₁ hx₁
    have hs2 := hspec x₂ hx₂
    rw [← hs1.2.2, ← hs2.2.2, heq]
  let img := (Finset.Ico 1 (2 ^ n - 1)).image idx
  have hsub : img ⊆ Finset.Ico 1 s := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have hsx := hspec x hx
    exact Finset.mem_Ico.mpr ⟨hsx.2.1, hsx.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.card_Ico] at hle
  have hpow_ge : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  omega

theorem mersenne_neighbors_dvd {n s : ℕ} (_hn : 1 ≤ n) (hs : 1 ≤ s)
    (hcs : c s = 2 ^ n - 1) :
    2 ^ n ∣ c (s - 1) ∧ 2 ^ n ∣ c (s + 1) := by
  refine ⟨?_, ?_⟩
  · by_cases hs1 : s = 1
    · subst hs1
      simp [c_zero]
    · have hdisj : c (s - 1) &&& c s = 0 := by
        have h := c_disjoint_succ (s := s - 1) (by omega)
        have hss : (s - 1) + 1 = s := by omega
        rw [hss] at h
        exact h
      rw [hcs, and_mersenne_eq_zero_iff_dvd] at hdisj
      exact hdisj
  · have hdisj : c (s + 1) &&& c s = 0 := by
      rw [Nat.and_comm]
      exact c_disjoint_succ hs
    rw [hcs, and_mersenne_eq_zero_iff_dvd] at hdisj
    exact hdisj

theorem mersenne_succ_div_ge_iff {n s m : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hcs : c s = 2 ^ n - 1) :
    m ≤ c (s + 1) / 2 ^ n ↔
      ∀ q : ℕ, 1 ≤ q → q < m → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n := by
  have hdvd : 2 ^ n ∣ c (s + 1) := (mersenne_neighbors_dvd hn hs hcs).2
  obtain ⟨p, hp⟩ := hdvd
  have hpow_pos : 0 < 2 ^ n := by positivity
  have hdiv : c (s + 1) / 2 ^ n = p := by
    rw [hp, Nat.mul_comm, Nat.mul_div_cancel _ hpow_pos]
  rw [hdiv]
  constructor
  · intro hmp q hq1 hqm
    have hq_lt_p : q < p := lt_of_lt_of_le hqm hmp
    have hq_lt_cs1 : q * 2 ^ n < c (s + 1) := by
      rw [hp, Nat.mul_comm (2 ^ n) p]
      exact Nat.mul_lt_mul_of_pos_right hq_lt_p hpow_pos
    have hq_disj : (q * 2 ^ n) &&& c s = 0 := by
      rw [hcs, and_mersenne_eq_zero_iff_dvd]
      exact dvd_mul_left (2 ^ n) q
    obtain ⟨i, his, hi1, hci⟩ :=
      c_greedy_min hs (Nat.mul_pos (by omega : 0 < q) hpow_pos) hq_lt_cs1 hq_disj
    have hine : i ≠ s := by
      rintro rfl
      have hq_ge : 1 * 2 ^ n ≤ q * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hq1
      omega
    exact ⟨i, lt_of_le_of_ne his hine, hi1, hci⟩
  · intro hall
    by_contra! hpm
    have hp_pos : 1 ≤ p := by
      have hc_pos : 0 < c (s + 1) := c_pos (by omega)
      rw [hp] at hc_pos
      exact Nat.pos_of_mul_pos_left hc_pos
    obtain ⟨i, his, hi1, hci⟩ := hall p hp_pos hpm
    have hcs1_eq : c (s + 1) = c i := by
      rw [hp, hci, Nat.mul_comm]
    have heq_idx : s + 1 = i := c_injOn (Set.mem_Ici.mpr (by omega)) hi1 hcs1_eq
    omega

theorem mersenne_two_pow_appears_before {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (hcs : c s = 2 ^ n - 1) :
    ∃ i < s, 1 ≤ i ∧ c i = 2 ^ n := by
  have hw_ge2 : 2 ≤ 2 ^ n - 2 := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨i₀, hi₀_lt, hi₀1, hci₀⟩ :=
    mersenne_lt_appears_before (by omega) hs hcs (by omega) (by omega : 2 ^ n - 2 < 2 ^ n - 1)
  have hi₀_gt1 : 1 < i₀ := by
    by_contra! hle1
    have heq1 : i₀ = 1 := by omega
    rw [heq1, c_one] at hci₀
    omega
  have hdisj : (2 ^ n - 2) &&& c (i₀ + 1) = 0 := by
    rw [← hci₀]
    exact c_disjoint_succ hi₀1
  have hne_s : i₀ + 1 ≠ s := by
    intro heq
    rw [heq, hcs, and_mersenne_eq_self_of_lt (by omega : 2 ^ n - 2 < 2 ^ n)] at hdisj
    omega
  have hi₀1_lt_s : i₀ + 1 < s := lt_of_le_of_ne (by omega) hne_s
  have hne_one : c (i₀ + 1) ≠ 1 := by
    intro h1
    have heq1 : i₀ + 1 = 1 := c_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr le_rfl) h1
    omega
  have hc_ge2 : 2 ≤ c (i₀ + 1) := by
    have hc_pos : 0 < c (i₀ + 1) := c_pos (by omega)
    omega
  have hc_ge_pow : 2 ^ n ≤ c (i₀ + 1) := by
    by_contra! hlt_pow
    let half := c (i₀ + 1) / 2
    have hhalf_pos : 0 < half := by dsimp [half]; omega
    have hhalf_lt : half < 2 ^ (n - 1) := by
      dsimp [half]
      have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    have hhalf_and : half &&& (2 ^ (n - 1) - 1) = half :=
      and_mersenne_eq_self_of_lt hhalf_lt
    obtain ⟨b, hb⟩ : ∃ b, half.testBit b = true := by
      by_contra! hall_f
      have hz : half = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Bool.eq_false_iff.mpr (hall_f b), Nat.zero_testBit]
      omega
    have hb_and : (half &&& (2 ^ (n - 1) - 1)).testBit b = true := by
      rw [hhalf_and]; exact hb
    rw [Nat.testBit_and] at hb_and
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb_and
    have htest_c : (c (i₀ + 1)).testBit (b + 1) = true := by
      rw [Nat.testBit_succ]
      exact hb1
    have h2n2 : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by
      have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      omega
    have htest_w : (2 ^ n - 2).testBit (b + 1) = true := by
      rw [h2n2, Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact hb2
    have htest_disj : ((2 ^ n - 2) &&& c (i₀ + 1)).testBit (b + 1) = true := by
      rw [Nat.testBit_and, htest_w, htest_c]; rfl
    rw [hdisj, Nat.zero_testBit] at htest_disj
    exact Bool.false_ne_true htest_disj
  obtain ⟨u, hu_le, hu1, hcu⟩ := two_pow_appears_before_ge (by omega) hc_ge_pow
  exact ⟨u, lt_of_le_of_lt hu_le hi₀1_lt_s, hu1, hcu⟩

-- 6. Kernel-verified 77-term prefix build 76 and base cases 1 <= n <= 5

lemma build_eq_take_of_valid (L : List ℕ) (hL_ne : L ≠ [])
    (hhead : L.headD 0 = 1)
    (hsteps : (List.range (L.length - 1)).all (fun k =>
      let pref := L.take (k + 1)
      let last := pref.getLastD 0
      let m := L.getD (k + 1) 0
      !Nat.beq m 0 && !(pref.any (Nat.beq m)) && Nat.beq (m &&& last) 0 &&
        (List.range m).all (fun x =>
          Nat.beq x 0 || !Nat.beq (x &&& last) 0 || pref.any (Nat.beq x))) = true) :
    ∀ k < L.length, build k = L.take (k + 1) := by
  intro k hk
  induction k with
  | zero =>
    cases L with
    | nil => contradiction
    | cons a tl =>
      simp only [List.headD_cons] at hhead
      subst hhead
      rfl
  | succ k ih =>
    have hk_lt : k < L.length := by omega
    have ihk := ih hk_lt
    have hk_mem : k ∈ List.range (L.length - 1) := List.mem_range.mpr (by omega)
    have hstep := List.all_eq_true.mp hsteps k hk_mem
    dsimp only at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hstep
    obtain ⟨⟨⟨hm0, hm_nmem⟩, hm_disj⟩, hmin⟩ := hstep
    have hm_pos : 0 < L.getD (k + 1) 0 := by
      by_contra! hz
      have hzeq : L.getD (k + 1) 0 = 0 := by omega
      exact Bool.false_ne_true (hm0 ▸ Nat.beq_eq.mpr hzeq)
    have hm_not_in : L.getD (k + 1) 0 ∉ build k := by
      rw [ihk]
      intro hmem
      have hany : (L.take (k + 1)).any (Nat.beq (L.getD (k + 1) 0)) = true :=
        List.any_eq_true.mpr ⟨_, hmem, Nat.beq_eq.mpr rfl⟩
      exact Bool.false_ne_true (hm_nmem ▸ hany)
    have hm_disj_bk : L.getD (k + 1) 0 &&& (build k).getLastD 0 = 0 := by
      rw [ihk]
      exact hm_disj
    have hsInf_eq : sInf {x : ℕ | 0 < x ∧ x ∉ build k ∧ x &&& (build k).getLastD 0 = 0} =
        L.getD (k + 1) 0 := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨hm_pos, hm_not_in, hm_disj_bk⟩
      · apply le_csInf (step_set_nonempty k)
        rintro x ⟨hx_pos, hx_not, hx_disj⟩
        by_contra! hlt
        have hx_r := List.all_eq_true.mp hmin x (List.mem_range.mpr hlt)
        simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hx_r
        rcases hx_r with (rfl | hnd) | hany
        · omega
        · rw [ihk] at hx_disj
          exact Bool.false_ne_true (hnd ▸ Nat.beq_eq.mpr hx_disj)
        · obtain ⟨w, hw_mem, hweq⟩ := List.any_eq_true.mp hany
          have hwx : x = w := Nat.beq_eq.mp hweq
          rw [← ihk, ← hwx] at hw_mem
          exact hx_not hw_mem
    have htake_succ : L.take (k + 2) = L.take (k + 1) ++ [L.getD (k + 1) 0] := by
      have hget : L[k + 1]? = some (L[k + 1]'hk) := List.getElem?_eq_getElem hk
      have hgetD : L.getD (k + 1) 0 = L[k + 1]'hk := by
        simp [List.getD, hget]
      rw [hgetD]
      exact List.take_succ_eq_append_getElem hk
    rw [build, hsInf_eq, ihk, htake_succ]

lemma build_76_eq :
    build 76 = [1, 2, 4, 3, 8, 5, 10, 16, 6, 9, 18, 12, 17, 14, 32, 7, 24, 33, 20, 11,
      36, 19, 40, 21, 34, 13, 48, 15, 64, 22, 41, 66, 25, 38, 65, 26, 37, 72, 23, 96,
      27, 68, 35, 28, 67, 44, 80, 39, 88, 128, 29, 98, 129, 30, 97, 130, 45, 82, 132,
      42, 69, 50, 73, 52, 74, 49, 70, 56, 71, 136, 51, 76, 131, 60, 192, 31, 160] := by
  have h := build_eq_take_of_valid
    [1, 2, 4, 3, 8, 5, 10, 16, 6, 9, 18, 12, 17, 14, 32, 7, 24, 33, 20, 11,
      36, 19, 40, 21, 34, 13, 48, 15, 64, 22, 41, 66, 25, 38, 65, 26, 37, 72, 23, 96,
      27, 68, 35, 28, 67, 44, 80, 39, 88, 128, 29, 98, 129, 30, 97, 130, 45, 82, 132,
      42, 69, 50, 73, 52, 74, 49, 70, 56, 71, 136, 51, 76, 131, 60, 192, 31, 160]
    (by decide) rfl (by decide +kernel) 76 (by decide)
  simpa using h

lemma c_eq_getD_of_le_77 {s : ℕ} (hs1 : 1 ≤ s) (hs77 : s ≤ 77) :
    c s = ([1, 2, 4, 3, 8, 5, 10, 16, 6, 9, 18, 12, 17, 14, 32, 7, 24, 33, 20, 11,
      36, 19, 40, 21, 34, 13, 48, 15, 64, 22, 41, 66, 25, 38, 65, 26, 37, 72, 23, 96,
      27, 68, 35, 28, 67, 44, 80, 39, 88, 128, 29, 98, 129, 30, 97, 130, 45, 82, 132,
      42, 69, 50, 73, 52, 74, 49, 70, 56, 71, 136, 51, 76, 131, 60, 192, 31, 160] : List ℕ).getD
        (s - 1) 0 := by
  let L76 : List ℕ := [1, 2, 4, 3, 8, 5, 10, 16, 6, 9, 18, 12, 17, 14, 32, 7, 24, 33, 20, 11,
    36, 19, 40, 21, 34, 13, 48, 15, 64, 22, 41, 66, 25, 38, 65, 26, 37, 72, 23, 96,
    27, 68, 35, 28, 67, 44, 80, 39, 88, 128, 29, 98, 129, 30, 97, 130, 45, 82, 132,
    42, 69, 50, 73, 52, 74, 49, 70, 56, 71, 136, 51, 76, 131, 60, 192, 31, 160]
  have htake : build (s - 1) = L76.take s := by
    have h := build_eq_take_of_valid L76 (by decide) rfl (by decide +kernel) (s - 1) (by
      have : L76.length = 77 := by decide
      omega)
    have hss : s - 1 + 1 = s := by omega
    rw [hss] at h
    exact h
  have hc_def : c s = (build (s - 1)).getLastD 0 := by simp [c, Nat.ne_of_gt hs1]
  rw [hc_def, htake]
  have hlen : L76.length = 77 := by decide
  have hlt : s - 1 < L76.length := by omega
  have htake_succ : L76.take s = L76.take (s - 1) ++ [L76[s - 1]'hlt] := by
    have hss : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hss]
    exact List.take_succ_eq_append_getElem hlt
  rw [htake_succ, getLastD_concat]
  have hget : L76[s - 1]? = some (L76[s - 1]'hlt) := List.getElem?_eq_getElem hlt
  simp [L76, List.getD, hget]

theorem base_cases_le_five {n s : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (hs : 1 ≤ s) (hcs : c s = 2 ^ n - 1) :
    n ≤ max (c (s - 1) / 2 ^ n) (c (s + 1) / 2 ^ n) := by
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl
  · have hc1 : c 1 = 1 := c_one
    have hs_eq : s = 1 := c_injOn hs (Set.mem_Ici.mpr le_rfl) (by omega)
    subst hs_eq
    have hc2 : c 2 = 2 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    rw [c_zero, hc2]
    decide
  · have hc4 : c 4 = 3 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hs_eq : s = 4 := c_injOn hs (by decide) (by omega)
    subst hs_eq
    have hc3 : c 3 = 4 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hc5 : c 5 = 8 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    rw [hc3, hc5]
    decide
  · have hc16 : c 16 = 7 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hs_eq : s = 16 := c_injOn hs (by decide) (by omega)
    subst hs_eq
    have hc15 : c 15 = 32 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hc17 : c 17 = 24 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    rw [hc15, hc17]
    decide
  · have hc28 : c 28 = 15 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hs_eq : s = 28 := c_injOn hs (by decide) (by omega)
    subst hs_eq
    have hc27 : c 27 = 48 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hc29 : c 29 = 64 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    rw [hc27, hc29]
    decide
  · have hc76 : c 76 = 31 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hs_eq : s = 76 := c_injOn hs (by decide) (by omega)
    subst hs_eq
    have hc75 : c 75 = 192 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    have hc77 : c 77 = 160 := by
      rw [c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    rw [hc75, hc77]
    decide

-- 7. Reduction hypotheses H1 (even n >= 6) and H2 (odd n >= 7)

def H1 : Prop :=
  ∀ n s : ℕ, 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

def H2 : Prop :=
  ∀ n s : ℕ, 7 ≤ n → Odd n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352923.main := by
  intro hEven hOdd n hn s hs hcs
  by_cases hn5 : n ≤ 5
  · exact base_cases_le_five hn hn5 hs hcs
  · by_cases hm : n ≤ c (s - 1) / 2 ^ n
    · exact le_max_of_le_left hm
    · apply le_max_of_le_right
      rw [mersenne_succ_div_ge_iff hn hs hcs]
      have hs_lb : 2 ^ n - 1 ≤ s := mersenne_index_lower_bound hn hs hcs
      obtain ⟨hdvd_m, hdvd_p⟩ := mersenne_neighbors_dvd hn hs hcs
      have hpow_before := mersenne_two_pow_appears_before (by omega) hs hcs
      intro q hq1 hqn
      by_cases hq_eq1 : q = 1
      · subst hq_eq1
        simpa using hpow_before
      · rcases Nat.even_or_odd n with hev | hodd
        · exact hEven n s (by omega) hev hs_lb hcs hdvd_m hdvd_p (by omega) hpow_before
            (fun x hx1 hx2 => mersenne_lt_appears_before hn hs hcs hx1 hx2)
            (fun u v hu hv hsub => submask_mono hu hv hsub)
            bijOn_c_Ici_one q (by omega) hqn
        · have hn7 : 7 ≤ n := by
            obtain ⟨k, rfl⟩ := hodd
            omega
          exact hOdd n s hn7 hodd hs_lb hcs hdvd_m hdvd_p (by omega) hpow_before
            (fun x hx1 hx2 => mersenne_lt_appears_before hn hs hcs hx1 hx2)
            (fun u v hu hv hsub => submask_mono hu hv hsub)
            bijOn_c_Ici_one q (by omega) hqn

end OMA.R_oeis_a352923_R1
