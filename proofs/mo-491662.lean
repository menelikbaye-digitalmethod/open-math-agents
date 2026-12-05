import OMAStatements.S_mo_491662

namespace OMA_mo_491662

open Set Filter
open scoped Topology BigOperators

private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private lemma natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

private lemma natDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist; omega

private lemma natDist_zero_left (a : ℕ) : natDist 0 a = a := by
  unfold natDist; omega

-- ============================================================================
-- Section 1: Strip geometry and piecewise-linear interpolation
-- ============================================================================

private def strip (m : ℕ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) ((m : ℝ) + 1) ×ˢ Icc (0 : ℝ) 1

private def block (i : ℕ) : Set (ℝ × ℝ) :=
  Icc (i : ℝ) ((i : ℝ) + 1) ×ˢ Icc (0 : ℝ) 1

private lemma isCompact_strip (m : ℕ) : IsCompact (strip m) :=
  isCompact_Icc.prod isCompact_Icc

private def clamp01 (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_of_le_zero {r : ℝ} (hr : r ≤ 0) : clamp01 r = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left hr]

private lemma clamp01_of_one_le {r : ℝ} (hr : 1 ≤ r) : clamp01 r = 1 := by
  unfold clamp01
  rw [min_eq_left hr, max_eq_right (by norm_num)]

private lemma clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

private lemma clamp01_nonneg (r : ℝ) : 0 ≤ clamp01 r := le_max_left _ _
private lemma clamp01_le_one (r : ℝ) : clamp01 r ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private noncomputable def pwLin {k : ℕ} (t : Fin (k + 1) → ℝ) (u : ℝ) : ℝ :=
  t ⟨0, Nat.succ_pos k⟩ +
    ∑ j : Fin k, (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) *
      clamp01 (u - ((j.val : ℝ) + 1 / 2))

private lemma continuous_pwLin {k : ℕ} (t : Fin (k + 1) → ℝ) : Continuous (pwLin t) := by
  unfold pwLin
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_clamp01.comp (continuous_id.sub continuous_const))

private lemma telescope_fin {k : ℕ} (t : Fin (k + 1) → ℝ) (r : ℕ) (hr : r ≤ k) :
    t ⟨0, Nat.succ_pos k⟩ +
      ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < r),
        (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) =
      t ⟨r, by omega⟩ := by
  induction r with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < 0) = ∅ := by
      ext j; simp
    rw [hempty, Finset.sum_empty, add_zero]
  | succ r ih =>
    have hsplit :
        (Finset.univ : Finset (Fin k)).filter (fun j => j.val < r + 1) =
        insert ⟨r, by omega⟩ ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < r)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨r, by omega⟩ : Fin k) ∉
        (Finset.univ : Finset (Fin k)).filter (fun j => j.val < r) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    have hih := ih (by omega)
    linarith

private lemma pwLin_eq_segment {k : ℕ} (t : Fin (k + 1) → ℝ) (u : ℝ) :
    (u ≤ 1 / 2 → pwLin t u = t ⟨0, Nat.succ_pos k⟩) ∧
    ((k : ℝ) + 1 / 2 ≤ u → pwLin t u = t ⟨k, Nat.lt_succ_self k⟩) ∧
    (∀ (r : ℕ) (hr : r < k), (r : ℝ) + 1 / 2 ≤ u → u ≤ (r : ℝ) + 3 / 2 →
      let θ := u - ((r : ℝ) + 1 / 2)
      pwLin t u = (1 - θ) * t ⟨r, by omega⟩ + θ * t ⟨r + 1, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    unfold pwLin
    have hzero : ∀ j : Fin k, (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) *
        clamp01 (u - ((j.val : ℝ) + 1 / 2)) = 0 := by
      intro j
      have hle : u - ((j.val : ℝ) + 1 / 2) ≤ 0 := by
        have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      rw [clamp01_of_le_zero hle, mul_zero]
    simp_rw [hzero]
    simp
  · intro hu
    unfold pwLin
    have hone : ∀ j : Fin k, clamp01 (u - ((j.val : ℝ) + 1 / 2)) = 1 := by
      intro j
      have hge : 1 ≤ u - ((j.val : ℝ) + 1 / 2) := by
        have hj : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
        linarith
      exact clamp01_of_one_le hge
    simp_rw [hone, mul_one]
    have hfilt : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < k) = Finset.univ := by
      ext j; simp
    simpa [hfilt] using telescope_fin t k le_rfl
  · intro r hr hlo hhi
    dsimp only
    unfold pwLin
    let rFin : Fin k := ⟨r, hr⟩
    have hterm : ∀ j : Fin k,
        (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) *
          clamp01 (u - ((j.val : ℝ) + 1 / 2)) =
        (if j.val < r then (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩) else 0) +
        (if j = rFin then (t ⟨r + 1, by omega⟩ - t ⟨r, by omega⟩) * (u - ((r : ℝ) + 1 / 2)) else 0) := by
      intro j
      by_cases hlt : j.val < r
      · have hne : j ≠ rFin := fun h => by
          have : j.val = r := congrArg Fin.val h
          omega
        have h1 : 1 ≤ u - ((j.val : ℝ) + 1 / 2) := by
          have : (j.val : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
          linarith
        rw [clamp01_of_one_le h1, mul_one, if_pos hlt, if_neg hne, add_zero]
      · by_cases heq : j = rFin
        · subst heq
          rw [if_neg hlt, if_pos rfl, zero_add]
          rw [clamp01_of_mem (by linarith) (by linarith)]
        · have hgt : r + 1 ≤ j.val := by
            have : j.val ≠ r := fun h => heq (Fin.ext h)
            omega
          have h0 : u - ((j.val : ℝ) + 1 / 2) ≤ 0 := by
            have : (r : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
            linarith
          rw [clamp01_of_le_zero h0, mul_zero, if_neg hlt, if_neg heq, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ rFin,
      if_pos (Finset.mem_univ _), ← Finset.sum_filter]
    have htel := telescope_fin t r (Nat.le_of_lt hr)
    linarith

private lemma pwLin_bounds {k : ℕ} {t : Fin (k + 1) → ℝ} {a b : ℝ}
    (ht : ∀ j, a ≤ t j ∧ t j ≤ b) (u : ℝ) : a ≤ pwLin t u ∧ pwLin t u ≤ b := by
  have hseg := pwLin_eq_segment t u
  by_cases h0 : u ≤ 1 / 2
  · rw [hseg.1 h0]; exact ht _
  · by_cases hk : (k : ℝ) + 1 / 2 ≤ u
    · rw [hseg.2.1 hk]; exact ht _
    · push Not at h0 hk
      let r : ℕ := ⌊u - 1 / 2⌋₊
      have hr0 : 0 ≤ u - 1 / 2 := by linarith
      have hr_lt : r < k := (Nat.floor_lt hr0).mpr (by linarith)
      have hlo : (r : ℝ) + 1 / 2 ≤ u := by linarith [Nat.floor_le hr0]
      have hhi : u ≤ (r : ℝ) + 3 / 2 := by linarith [Nat.lt_floor_add_one (u - 1 / 2)]
      rw [hseg.2.2 r hr_lt hlo hhi]
      have hθ0 : 0 ≤ u - ((r : ℝ) + 1 / 2) := by linarith
      have hθ1 : u - ((r : ℝ) + 1 / 2) ≤ 1 := by linarith
      have hr1 := ht ⟨r, by omega⟩
      have hr2 := ht ⟨r + 1, by omega⟩
      constructor <;> nlinarith

private lemma pwLin_dist_le {k : ℕ} {t : Fin (k + 1) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ (r : ℕ) (hr : r + 1 < k + 1), |t ⟨r + 1, hr⟩ - t ⟨r, by omega⟩| ≤ δ)
    (j : Fin (k + 1)) (u : ℝ) :
    (|u - ((j.val : ℝ) + 1 / 2)| ≤ 1 / 2 → |pwLin t u - t j| ≤ δ) ∧
    (|u - ((j.val : ℝ) + 1 / 2)| ≤ 3 / 2 → |pwLin t u - t j| ≤ 2 * δ) := by
  have hjump : ∀ (a b : Fin (k + 1)), |t a - t b| ≤ (natDist a.val b.val : ℝ) * δ := by
    have hle : ∀ (a b : ℕ) (hb : b < k + 1) (hab : a ≤ b),
        |t ⟨b, hb⟩ - t ⟨a, by omega⟩| ≤ ((b - a : ℕ) : ℝ) * δ := by
      intro a b hb hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp
      | succ b ih =>
        by_cases hEq : a = b + 1
        · subst hEq; simp
        · have hab' : a ≤ b := by omega
          have h1 := ih (by omega) hab'
          have h2 := hstep b hb
          have htri := abs_add_le (t ⟨b + 1, hb⟩ - t ⟨b, by omega⟩) (t ⟨b, by omega⟩ - t ⟨a, by omega⟩)
          have hsub : t ⟨b + 1, hb⟩ - t ⟨a, by omega⟩ =
              (t ⟨b + 1, hb⟩ - t ⟨b, by omega⟩) + (t ⟨b, by omega⟩ - t ⟨a, by omega⟩) := by ring
          rw [hsub]
          have hcast : (((b + 1 - a : ℕ) : ℝ)) = ((b - a : ℕ) : ℝ) + 1 := by
            have : b + 1 - a = (b - a) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hcast]
          linarith
    intro a b
    rcases le_total a.val b.val with hab | hba
    · rw [abs_sub_comm, natDist_eq_sub_of_le hab]
      exact hle a.val b.val b.isLt hab
    · rw [natDist_comm, natDist_eq_sub_of_le hba]
      exact hle b.val a.val a.isLt hba
  have hgeneral : ∀ (M : ℕ), |u - ((j.val : ℝ) + 1 / 2)| ≤ (M : ℝ) + 1 / 2 →
      |pwLin t u - t j| ≤ ((M + 1 : ℕ) : ℝ) * δ := by
    intro M hM
    have hseg := pwLin_eq_segment t u
    have hM' := abs_le.mp hM
    by_cases h0 : u ≤ 1 / 2
    · rw [hseg.1 h0]
      have hdist : natDist 0 j.val ≤ M + 1 := by
        rw [natDist_zero_left]
        have : (j.val : ℝ) ≤ (M : ℝ) + 1 := by linarith
        exact_mod_cast this
      exact le_trans (hjump ⟨0, Nat.succ_pos k⟩ j)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist) hδ)
    · by_cases hk : (k : ℝ) + 1 / 2 ≤ u
      · rw [hseg.2.1 hk]
        have hdist : natDist k j.val ≤ M + 1 := by
          rw [natDist_comm, natDist_eq_sub_of_le (Nat.le_of_lt_succ j.isLt)]
          have : (k : ℝ) - (j.val : ℝ) ≤ (M : ℝ) + 1 := by linarith
          have hcast : ((k - j.val : ℕ) : ℝ) = (k : ℝ) - (j.val : ℝ) :=
            Nat.cast_sub (Nat.le_of_lt_succ j.isLt)
          rw [← hcast] at this
          exact_mod_cast this
        exact le_trans (hjump ⟨k, Nat.lt_succ_self k⟩ j)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist) hδ)
      · push Not at h0 hk
        let r : ℕ := ⌊u - 1 / 2⌋₊
        have hr0 : 0 ≤ u - 1 / 2 := by linarith
        have hr_lt : r < k := (Nat.floor_lt hr0).mpr (by linarith)
        have hlo : (r : ℝ) + 1 / 2 ≤ u := by linarith [Nat.floor_le hr0]
        have hhi : u ≤ (r : ℝ) + 3 / 2 := by linarith [Nat.lt_floor_add_one (u - 1 / 2)]
        rw [hseg.2.2 r hr_lt hlo hhi]
        set θ := u - ((r : ℝ) + 1 / 2) with hθ_def
        have hθ0 : 0 ≤ θ := by linarith [hθ_def]
        have hθ1 : θ ≤ 1 := by linarith [hθ_def]
        have hr_dist : natDist r j.val ≤ M + 1 := by
          have h1 : (r : ℝ) - (j.val : ℝ) ≤ (M : ℝ) + 1 / 2 := by linarith
          have h2 : (j.val : ℝ) - (r : ℝ) ≤ (M : ℝ) + 3 / 2 := by linarith
          have h1n : r ≤ j.val + M := by
            have : (r : ℝ) < (j.val + M + 1 : ℕ) := by push_cast; linarith
            have : r < j.val + M + 1 := by exact_mod_cast this
            omega
          have h2n : j.val ≤ r + M + 1 := by
            have : (j.val : ℝ) < (r + M + 2 : ℕ) := by push_cast; linarith
            have : j.val < r + M + 2 := by exact_mod_cast this
            omega
          unfold natDist; omega
        have hr1_dist : natDist (r + 1) j.val ≤ M + 1 := by
          have h1 : ((r + 1 : ℕ) : ℝ) - (j.val : ℝ) ≤ (M : ℝ) + 3 / 2 := by push_cast; linarith
          have h2 : (j.val : ℝ) - ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by push_cast; linarith
          have h1n : r + 1 ≤ j.val + M + 1 := by
            have : ((r + 1 : ℕ) : ℝ) < (j.val + M + 2 : ℕ) := by push_cast; linarith
            have : r + 1 < j.val + M + 2 := by exact_mod_cast this
            omega
          have h2n : j.val ≤ r + 1 + M := by
            have : (j.val : ℝ) < (r + 1 + M + 1 : ℕ) := by push_cast; linarith
            have : j.val < r + 1 + M + 1 := by exact_mod_cast this
            omega
          unfold natDist; omega
        have hta : |t ⟨r, by omega⟩ - t j| ≤ ((M + 1 : ℕ) : ℝ) * δ :=
          le_trans (hjump ⟨r, by omega⟩ j) (mul_le_mul_of_nonneg_right (by exact_mod_cast hr_dist) hδ)
        have htb : |t ⟨r + 1, by omega⟩ - t j| ≤ ((M + 1 : ℕ) : ℝ) * δ :=
          le_trans (hjump ⟨r + 1, by omega⟩ j) (mul_le_mul_of_nonneg_right (by exact_mod_cast hr1_dist) hδ)
        have hdiff : (1 - θ) * t ⟨r, by omega⟩ + θ * t ⟨r + 1, by omega⟩ - t j =
            (1 - θ) * (t ⟨r, by omega⟩ - t j) + θ * (t ⟨r + 1, by omega⟩ - t j) := by ring
        rw [hdiff]
        calc |(1 - θ) * (t ⟨r, by omega⟩ - t j) + θ * (t ⟨r + 1, by omega⟩ - t j)|
            ≤ |(1 - θ) * (t ⟨r, by omega⟩ - t j)| + |θ * (t ⟨r + 1, by omega⟩ - t j)| := abs_add_le _ _
          _ = (1 - θ) * |t ⟨r, by omega⟩ - t j| + θ * |t ⟨r + 1, by omega⟩ - t j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * (((M + 1 : ℕ) : ℝ) * δ) + θ * (((M + 1 : ℕ) : ℝ) * δ) := by
              nlinarith
          _ = ((M + 1 : ℕ) : ℝ) * δ := by ring
  exact ⟨fun h => by simpa using hgeneral 0 (by simpa using h),
         fun h => by simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hgeneral 1 (by norm_num; exact h)⟩

-- ============================================================================
-- Section 2: Clopen chain covers and chain splitting in compacta of arcs
-- ============================================================================

private structure RawChain (X : Type) [TopologicalSpace X] where
  W : Set X
  hW : IsClopen W
  m : ℕ
  U : Fin (m + 1) → Set X
  hopen : ∀ i, IsOpen (U i)
  hsub : ∀ i, U i ⊆ W
  hcover : W ⊆ ⋃ i, U i
  hdisj : ∀ i j : Fin (m + 1), 1 < natDist i.val j.val → Disjoint (U i) (U j)

private structure SplitChain (X : Type) [TopologicalSpace X] extends RawChain X where
  hW_ne : W.Nonempty
  hU_ne : ∀ i, (U i).Nonempty
  hadj : ∀ (i : ℕ) (hi : i + 1 < m + 1), (U ⟨i, by omega⟩ ∩ U ⟨i + 1, hi⟩).Nonempty

private lemma split_raw_chain {X : Type} (ε : ℝ) [MetricSpace X]
    (C : RawChain X) (hdiam : ∀ i, ∀ x ∈ C.U i, ∀ y ∈ C.U i, dist x y < ε) :
    ∃ L : List (SplitChain X),
      (⋃ S ∈ L, S.W) = C.W ∧
      L.Pairwise (fun S T => Disjoint S.W T.W) ∧
      ∀ S ∈ L, ∀ i, ∀ x ∈ S.U i, ∀ y ∈ S.U i, dist x y < ε := by
  classical
  -- Strong induction on C.m
  suffices ∀ (N : ℕ) (C : RawChain X), C.m ≤ N →
      (∀ i, ∀ x ∈ C.U i, ∀ y ∈ C.U i, dist x y < ε) →
      ∃ L : List (SplitChain X),
        (⋃ S ∈ L, S.W) = C.W ∧
        L.Pairwise (fun S T => Disjoint S.W T.W) ∧
        ∀ S ∈ L, ∀ i, ∀ x ∈ S.U i, ∀ y ∈ S.U i, dist x y < ε from
    this C.m C le_rfl hdiam
  intro N
  induction N with
  | zero =>
    intro C hm hdiam
    have hm0 : C.m = 0 := Nat.eq_zero_of_le_zero hm
    by_cases hne : C.W.Nonempty
    · have hU0 : (C.U ⟨0, Nat.succ_pos _⟩).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨i, hi⟩ := mem_iUnion.mp (C.hcover hx)
        have hi0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
        exact ⟨x, hi0 ▸ hi⟩
      refine ⟨[⟨C, hne, fun i => by
        have hi0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
        exact hi0 ▸ hU0, fun i hi => by omega⟩], ?_, by simp, ?_⟩
      · simp
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact hdiam
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨[], by simp [hne], by simp, by simp⟩
  | succ N ih =>
    intro C hm hdiam
    by_cases hWne : C.W.Nonempty
    · by_cases hsplit : ∃ (r : ℕ) (hr : r + 1 < C.m + 1),
          (C.U ⟨r, by omega⟩ ∩ C.U ⟨r + 1, hr⟩) = ∅
      · obtain ⟨r, hr, hempty⟩ := hsplit
        -- Split at index r: left indices 0..r (length r+1), right indices r+1..C.m (length C.m-r)
        let WL : Set X := ⋃ j : Fin (r + 1), C.U ⟨j.val, by omega⟩
        let WR : Set X := ⋃ j : Fin (C.m - r), C.U ⟨r + 1 + j.val, by omega⟩
        have hWL_open : IsOpen WL := isOpen_iUnion fun j => C.hopen _
        have hWR_open : IsOpen WR := isOpen_iUnion fun j => C.hopen _
        have hLR_disj : Disjoint WL WR := by
          rw [Set.disjoint_left]
          intro x hxL hxR
          rcases mem_iUnion.mp hxL with ⟨j1, hj1⟩
          rcases mem_iUnion.mp hxR with ⟨j2, hj2⟩
          by_cases hcase : j1.val = r ∧ j2.val = 0
          · rcases hcase with ⟨h1, h2⟩
            have hx1 : x ∈ C.U ⟨r, by omega⟩ := by convert hj1 using 2; exact Fin.ext h1.symm
            have hx2 : x ∈ C.U ⟨r + 1, hr⟩ := by convert hj2 using 2; exact Fin.ext (by dsimp; omega)
            have : x ∈ (∅ : Set X) := hempty ▸ ⟨hx1, hx2⟩
            exact this
          · have hdist : 1 < natDist j1.val (r + 1 + j2.val) := by
              unfold natDist; omega
            exact Set.disjoint_left.mp (C.hdisj ⟨j1.val, by omega⟩ ⟨r + 1 + j2.val, by omega⟩ hdist) hj1 hj2
        have hLR_union : WL ∪ WR = C.W := by
          ext x
          constructor
          · rintro (hxL | hxR)
            · rcases mem_iUnion.mp hxL with ⟨j, hj⟩; exact C.hsub _ hj
            · rcases mem_iUnion.mp hxR with ⟨j, hj⟩; exact C.hsub _ hj
          · intro hx
            rcases mem_iUnion.mp (C.hcover hx) with ⟨i, hi⟩
            by_cases hir : i.val ≤ r
            · exact Or.inl (mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hi⟩)
            · exact Or.inr (mem_iUnion.mpr ⟨⟨i.val - (r + 1), by omega⟩, by
                convert hi using 2; exact Fin.ext (by dsimp; omega)⟩)
        have hWL_clopen : IsClopen WL := by
          refine ⟨?_, hWL_open⟩
          have heq : WL = C.W \ WR := by
            ext x
            constructor
            · intro hx; exact ⟨hLR_union ▸ Or.inl hx, Set.disjoint_left.mp hLR_disj hx⟩
            · rintro ⟨hxW, hxNR⟩
              rcases (hLR_union ▸ hxW) with hxL | hxR
              · exact hxL
              · exact (hxNR hxR).elim
          rw [heq]
          exact C.hW.isClosed.sdiff hWR_open
        have hWR_clopen : IsClopen WR := by
          refine ⟨?_, hWR_open⟩
          have heq : WR = C.W \ WL := by
            ext x
            constructor
            · intro hx; exact ⟨hLR_union ▸ Or.inr hx, Set.disjoint_right.mp hLR_disj hx⟩
            · rintro ⟨hxW, hxNL⟩
              rcases (hLR_union ▸ hxW) with hxL | hxR
              · exact (hxNL hxL).elim
              · exact hxR
          rw [heq]
          exact C.hW.isClosed.sdiff hWL_open
        let CL : RawChain X := {
          W := WL, hW := hWL_clopen, m := r,
          U := fun j => C.U ⟨j.val, by omega⟩,
          hopen := fun j => C.hopen _,
          hsub := fun j => subset_iUnion (fun j : Fin (r + 1) => C.U ⟨j.val, by omega⟩) j,
          hcover := subset_rfl,
          hdisj := fun j1 j2 hd => C.hdisj ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hd }
        let CR : RawChain X := {
          W := WR, hW := hWR_clopen, m := C.m - r - 1,
          U := fun j => C.U ⟨r + 1 + j.val, by omega⟩,
          hopen := fun j => C.hopen _,
          hsub := fun j => subset_iUnion_of_subset ⟨j.val, by omega⟩ (by
            intro x hx; convert hx using 2),
          hcover := by
            intro x hx
            rcases mem_iUnion.mp hx with ⟨j, hj⟩
            exact mem_iUnion.mpr ⟨⟨j.val, by omega⟩, hj⟩,
          hdisj := fun j1 j2 hd => C.hdisj ⟨r + 1 + j1.val, by omega⟩ ⟨r + 1 + j2.val, by omega⟩ (by
            unfold natDist at hd ⊢; dsimp only; omega) }
        obtain ⟨LL, hLL_cov, hLL_disj, hLL_diam⟩ := ih CL (by dsimp [CL]; omega) (fun j => hdiam _)
        obtain ⟨LR, hLR_cov, hLR_disj', hLR_diam⟩ := ih CR (by dsimp [CR]; omega) (fun j => hdiam _)
        refine ⟨LL ++ LR, ?_, ?_, ?_⟩
        · have : (⋃ S ∈ LL ++ LR, S.W) = (⋃ S ∈ LL, S.W) ∪ (⋃ S ∈ LR, S.W) := by
            ext x; simp [or_and_right, exists_or]
          rw [this, hLL_cov, hLR_cov, hLR_union]
        · rw [List.pairwise_append]
          refine ⟨hLL_disj, hLR_disj', fun S hS T hT => ?_⟩
          have hSW : S.W ⊆ WL := by
            change S.W ⊆ CL.W; rw [← hLL_cov]; intro x hx; exact mem_iUnion₂.mpr ⟨S, hS, hx⟩
          have hTW : T.W ⊆ WR := by
            change T.W ⊆ CR.W; rw [← hLR_cov]; intro x hx; exact mem_iUnion₂.mpr ⟨T, hT, hx⟩
          exact hLR_disj.mono hSW hTW
        · intro S hS
          rcases List.mem_append.mp hS with hS | hS
          · exact hLL_diam S hS
          · exact hLR_diam S hS
      · push Not at hsplit
        have hadj : ∀ (i : ℕ) (hi : i + 1 < C.m + 1), (C.U ⟨i, by omega⟩ ∩ C.U ⟨i + 1, hi⟩).Nonempty :=
          hsplit
        have hU_ne : ∀ i : Fin (C.m + 1), (C.U i).Nonempty := by
          intro i
          by_cases hm0 : C.m = 0
          · obtain ⟨x, hx⟩ := hWne
            obtain ⟨j, hj⟩ := mem_iUnion.mp (C.hcover hx)
            have hij : j = i := Fin.ext (by omega)
            exact ⟨x, hij ▸ hj⟩
          · by_cases hi : i.val + 1 < C.m + 1
            · obtain ⟨x, hx, _⟩ := hadj i.val hi
              exact ⟨x, hx⟩
            · have hi' : i.val - 1 + 1 < C.m + 1 := by omega
              obtain ⟨x, _, hx⟩ := hadj (i.val - 1) hi'
              exact ⟨x, by convert hx using 2; exact Fin.ext (by dsimp; omega)⟩
        exact ⟨[⟨C, hWne, hU_ne, hadj⟩], by simp, by simp, fun S hS => by
          simp only [List.mem_singleton] at hS; subst hS; exact hdiam⟩
    · rw [not_nonempty_iff_eq_empty] at hWne
      exact ⟨[], by simp [hWne], by simp, by simp⟩

-- Step 1: Every compactum of arcs admits a finite clopen-chain cover of mesh < ε
private lemma exists_clopen_chain_cover {X : Type} [MetricSpace X] [CompactSpace X]
    (harcs : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (RawChain X),
      (⋃ C ∈ L, C.W) = Set.univ ∧
      L.Pairwise (fun C D => Disjoint C.W D.W) ∧
      ∀ C ∈ L, ∀ i, ∀ x ∈ C.U i, ∀ y ∈ C.U i, dist x y < ε := by
  classical
  -- Step 1a: For each x : X, cover connectedComponent x by a clopen W_x and a chain of mesh < ε
  have hlocal : ∀ x : X, ∃ C : RawChain X, x ∈ C.W ∧
      ∀ i, ∀ a ∈ C.U i, ∀ b ∈ C.U i, dist a b < ε := by
    intro x
    obtain ⟨h⟩ := harcs x
    let g : Icc (0 : ℝ) 1 → X := fun t => (h.symm t : X)
    have hg_cont : Continuous g := continuous_subtype_val.comp h.symm.continuous
    have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
    rw [Metric.uniformContinuous_iff] at hg_uc
    obtain ⟨η, hη_pos, hη⟩ := hg_uc (ε / 3) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep_lt : (1 : ℝ) / ((m : ℝ) + 1) < η := by
      rw [div_lt_iff₀ hm1]
      have := (div_lt_iff₀ hη_pos).mp hm
      linarith
    let Ii : Fin (m + 1) → Set (Icc (0 : ℝ) 1) := fun i =>
      {t : Icc (0 : ℝ) 1 | (i.val : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ ((i.val : ℝ) + 1) / ((m : ℝ) + 1)}
    let K : Fin (m + 1) → Set X := fun i => g '' Ii i
    have hK_cpt : ∀ i, IsCompact (K i) := by
      intro i
      refine (IsClosed.isCompact ?_).image hg_cont
      exact (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hK_diam : ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, dist a b < ε / 3 := by
      rintro i _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
      apply hη
      change |(t1 : ℝ) - (t2 : ℝ)| < η
      rw [abs_lt]
      have hdiv : ((i.val : ℝ) + 1) / ((m : ℝ) + 1) - (i.val : ℝ) / ((m : ℝ) + 1) =
          1 / ((m : ℝ) + 1) := by ring
      constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
    have hK_disj : ∀ i j : Fin (m + 1), 1 < natDist i.val j.val → Disjoint (K i) (K j) := by
      intro i j hd
      rw [Set.disjoint_left]
      rintro _ ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
      have ht12 : t1 = t2 := h.symm.injective (Subtype.ext heq.symm)
      subst ht12
      have hne : i.val + 1 < j.val ∨ j.val + 1 < i.val := by unfold natDist at hd; omega
      rcases hne with hlt | hlt
      · have hcast : ((i.val : ℝ) + 1) < (j.val : ℝ) := by exact_mod_cast hlt
        have hdiv : ((i.val : ℝ) + 1) / ((m : ℝ) + 1) < (j.val : ℝ) / ((m : ℝ) + 1) :=
          div_lt_div_of_pos_right hcast hm1
        linarith [ht1.2, ht2.1]
      · have hcast : ((j.val : ℝ) + 1) < (i.val : ℝ) := by exact_mod_cast hlt
        have hdiv : ((j.val : ℝ) + 1) / ((m : ℝ) + 1) < (i.val : ℝ) / ((m : ℝ) + 1) :=
          div_lt_div_of_pos_right hcast hm1
        linarith [ht2.2, ht1.1]
    -- Find δ ∈ (0, ε/3) separating non-adjacent K i, K j
    have hsep_pair : ∀ p : Fin (m + 1) × Fin (m + 1),
        ∃ δ > 0, 1 < natDist p.1.val p.2.val →
          ∀ a ∈ K p.1, ∀ b ∈ K p.2, 2 * δ ≤ dist a b := by
      intro ⟨i, j⟩
      by_cases hd : 1 < natDist i.val j.val
      · by_cases hne : (K i ×ˢ K j).Nonempty
        · have hcont_d : ContinuousOn (fun q : X × X => dist q.1 q.2) (K i ×ˢ K j) :=
            continuous_dist.continuousOn
          obtain ⟨⟨a0, b0⟩, ⟨ha0, hb0⟩, hmin⟩ :=
            ((hK_cpt i).prod (hK_cpt j)).exists_isMinOn hne hcont_d
          have hpos : 0 < dist a0 b0 := dist_pos.mpr fun hab =>
            Set.disjoint_left.mp (hK_disj i j hd) ha0 (hab ▸ hb0)
          refine ⟨dist a0 b0 / 2, half_pos hpos, fun _ a ha b hb => ?_⟩
          have hle : dist a0 b0 ≤ dist a b := hmin (show (a, b) ∈ K i ×ˢ K j from ⟨ha, hb⟩)
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨1, one_pos, fun _ a ha b hb => ?_⟩
          have : (a, b) ∈ (∅ : Set (X × X)) := hne ▸ ⟨ha, hb⟩
          exact this.elim
      · exact ⟨1, one_pos, fun h => (hd h).elim⟩
    choose δp hδp_pos hδp_sep using hsep_pair
    let δ : ℝ := min (ε / 3) (Finset.univ.inf' Finset.univ_nonempty δp)
    have hδ_pos : 0 < δ := by
      refine lt_min (by positivity) ?_
      rw [Finset.lt_inf'_iff]
      exact fun p _ => hδp_pos p
    have hδ_le_eps : δ ≤ ε / 3 := min_le_left _ _
    have hδ_sep : ∀ i j : Fin (m + 1), 1 < natDist i.val j.val →
        ∀ a ∈ K i, ∀ b ∈ K j, 2 * δ ≤ dist a b := by
      intro i j hd a ha b hb
      have h1 : δ ≤ δp (i, j) := le_trans (min_le_right _ _) (Finset.inf'_le δp (Finset.mem_univ _))
      linarith [hδp_sep (i, j) hd a ha b hb]
    let V : Fin (m + 1) → Set X := fun i => ⋃ a ∈ K i, Metric.ball a δ
    have hV_open : ∀ i, IsOpen (V i) := fun i => isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hV_diam : ∀ i, ∀ a ∈ V i, ∀ b ∈ V i, dist a b < ε := by
      intro i a ha b hb
      rcases mem_iUnion₂.mp ha with ⟨a0, ha0, hda⟩
      rcases mem_iUnion₂.mp hb with ⟨b0, hb0, hdb⟩
      rw [Metric.mem_ball] at hda hdb
      have h1 := dist_triangle a a0 b
      have h2 := dist_triangle a0 b0 b
      have h3 := hK_diam i a0 ha0 b0 hb0
      rw [dist_comm b b0] at hdb
      linarith
    have hV_disj : ∀ i j : Fin (m + 1), 1 < natDist i.val j.val → Disjoint (V i) (V j) := by
      intro i j hd
      rw [Set.disjoint_left]
      intro z hzi hzj
      rcases mem_iUnion₂.mp hzi with ⟨a, ha, hza⟩
      rcases mem_iUnion₂.mp hzj with ⟨b, hb, hzb⟩
      rw [Metric.mem_ball] at hza hzb
      have hab := hδ_sep i j hd a ha b hb
      have htri := dist_triangle a z b
      rw [dist_comm a z] at htri
      linarith
    have hC_sub_V : connectedComponent x ⊆ ⋃ i, V i := by
      intro y hy
      let t : Icc (0 : ℝ) 1 := h ⟨y, hy⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      let idx : ℕ := min m ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊
      have hidx_lt : idx < m + 1 := Nat.lt_succ_of_le (min_le_left _ _)
      have ht_mem : t ∈ Ii ⟨idx, hidx_lt⟩ := by
        dsimp only [Ii]
        by_cases hlt : ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊ < m
        · have hidx_eq : idx = ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊ := min_eq_right (Nat.le_of_lt hlt)
          rw [hidx_eq]
          have hfl1 := Nat.floor_le (mul_nonneg ht0 hm1.le)
          have hfl2 := Nat.lt_floor_add_one ((t : ℝ) * ((m : ℝ) + 1))
          exact ⟨(div_le_iff₀ hm1).mpr hfl1, (le_div_iff₀ hm1).mpr hfl2.le⟩
        · have hidx_eq : idx = m := min_eq_left (Nat.le_of_not_lt hlt)
          rw [hidx_eq]
          have hge : (m : ℝ) ≤ (t : ℝ) * ((m : ℝ) + 1) := by
            have hm_le : m ≤ ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊ := Nat.le_of_not_lt hlt
            exact le_trans (by exact_mod_cast hm_le) (Nat.floor_le (mul_nonneg ht0 hm1.le))
          exact ⟨(div_le_iff₀ hm1).mpr hge, by rw [div_self hm1.ne']; exact ht1⟩
      have hy_K : y ∈ K ⟨idx, hidx_lt⟩ := ⟨t, ht_mem, by simp [g, t]⟩
      exact mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, mem_iUnion₂.mpr ⟨y, hy_K, Metric.mem_ball_self hδ_pos⟩⟩
    -- Use connectedComponent_eq_iInter_isClopen + compactness to find clopen W ∋ x with W ⊆ ⋃ V_i
    let O : Set X := ⋃ i, V i
    have hO_open : IsOpen O := isOpen_iUnion hV_open
    have hinter_empty : (⋂ s : {s : Set X // IsClopen s ∧ x ∈ s}, ((s : Set X) ∩ Oᶜ)) = ∅ := by
      have : Nonempty {s : Set X // IsClopen s ∧ x ∈ s} := ⟨⟨Set.univ, isClopen_univ, Set.mem_univ x⟩⟩
      rw [← Set.iInter_inter, ← connectedComponent_eq_iInter_isClopen x]
      exact Set.sdiff_eq_empty.mpr hC_sub_V
    have hfin_empty := IsCompact.elim_finite_subfamily_closed (isCompact_univ : IsCompact (Set.univ : Set X))
      (fun s : {s : Set X // IsClopen s ∧ x ∈ s} => (s : Set X) ∩ Oᶜ)
      (fun s => s.2.1.isClosed.inter hO_open.isClosed_compl)
      (by rw [Set.univ_inter]; exact hinter_empty)
    obtain ⟨F, hF⟩ := hfin_empty
    let W : Set X := ⋂ s ∈ F, (s : Set X)
    have hW_clopen : IsClopen W := by
      refine ⟨isClosed_biInter fun s _ => s.2.1.isClosed, isOpen_biInter_finset fun s _ => s.2.1.isOpen⟩
    have hxW : x ∈ W := mem_iInter₂.mpr fun s _ => s.2.2
    have hW_sub_O : W ⊆ O := by
      intro y hy
      by_contra hyO
      have hy_int : y ∈ Set.univ ∩ ⋂ s ∈ F, ((s : Set X) ∩ Oᶜ) :=
        ⟨Set.mem_univ y, mem_iInter₂.mpr fun s hs => ⟨mem_iInter₂.mp hy s hs, hyO⟩⟩
      rw [hF] at hy_int
      exact hy_int
    refine ⟨{
      W := W, hW := hW_clopen, m := m,
      U := fun i => W ∩ V i,
      hopen := fun i => hW_clopen.isOpen.inter (hV_open i),
      hsub := fun i => Set.inter_subset_left,
      hcover := fun y hy => by
        rcases mem_iUnion.mp (hW_sub_O hy) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hy, hi⟩,
      hdisj := fun i j hd => (hV_disj i j hd).mono Set.inter_subset_right Set.inter_subset_right },
      hxW, fun i a ha b hb => hV_diam i a ha.2 b hb.2⟩
  choose Cx hxW hCdiam using hlocal
  -- Finite subcover of compact X by { (Cx x).W }
  obtain ⟨F, hF⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun x => (Cx x).W) (fun x => (Cx x).hW.isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  -- Disjointify the finite list F.toList by list induction
  have hdisj_list : ∀ (xs : List X),
      ∃ L : List (RawChain X),
        (⋃ C ∈ L, C.W) = (⋃ x ∈ xs, (Cx x).W) ∧
        L.Pairwise (fun C D => Disjoint C.W D.W) ∧
        ∀ C ∈ L, ∀ i, ∀ a ∈ C.U i, ∀ b ∈ C.U i, dist a b < ε := by
    intro xs
    induction xs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons x xs ih =>
      obtain ⟨L, hLcov, hLdisj, hLdiam⟩ := ih
      let covered : Set X := ⋃ C ∈ L, C.W
      have hcov_clopen : IsClopen covered := by
        have hfin_clopen : ∀ (M : List (RawChain X)), IsClopen (⋃ C ∈ M, C.W) := by
          intro M
          induction M with
          | nil => simpa using isClopen_empty
          | cons D Ms ihM =>
            have heq : (⋃ C ∈ D :: Ms, C.W) = D.W ∪ ⋃ C ∈ Ms, C.W := by
              ext y; simp
            rw [heq]
            exact D.hW.union ihM
        exact hfin_clopen L
      let W' : Set X := (Cx x).W \ covered
      have hW'_clopen : IsClopen W' := (Cx x).hW.diff hcov_clopen
      let C' : RawChain X := {
        W := W',
        hW := hW'_clopen,
        m := (Cx x).m,
        U := fun i => W' ∩ (Cx x).U i,
        hopen := fun i => hW'_clopen.isOpen.inter ((Cx x).hopen i),
        hsub := fun i => Set.inter_subset_left,
        hcover := fun y hy => by
          rcases mem_iUnion.mp ((Cx x).hcover hy.1) with ⟨i, hi⟩
          exact mem_iUnion.mpr ⟨i, hy, hi⟩,
        hdisj := fun i j hd => ((Cx x).hdisj i j hd).mono Set.inter_subset_right Set.inter_subset_right }
      refine ⟨C' :: L, ?_, ?_, ?_⟩
      · have h1 : (⋃ C ∈ C' :: L, C.W) = W' ∪ covered := by
          ext y; simp [C', covered]
        have h2 : (⋃ y ∈ x :: xs, (Cx y).W) = (Cx x).W ∪ ⋃ y ∈ xs, (Cx y).W := by
          ext y; simp
        rw [h1, h2, ← hLcov]
        ext y; simp only [W', Set.mem_union, Set.mem_sdiff]; tauto
      · rw [List.pairwise_cons]
        refine ⟨fun D hD => ?_, hLdisj⟩
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact hy1.2 (mem_iUnion₂.mpr ⟨D, hD, hy2⟩)
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hCL
        · intro i a ha b hb; exact hCdiam x i a ha.2 b hb.2
        · exact hLdiam C hCL
  obtain ⟨L, hLcov, hLdisj, hLdiam⟩ := hdisj_list F.toList
  refine ⟨L, ?_, hLdisj, hLdiam⟩
  ext y
  constructor
  · intro _; exact Set.mem_univ y
  · intro _
    have hy : y ∈ ⋃ x ∈ F, (Cx x).W := hF (Set.mem_univ y)
    rw [hLcov]
    rcases mem_iUnion₂.mp hy with ⟨x, hxF, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, Finset.mem_toList.mpr hxF, hyx⟩

-- Restrict a full cover of X to a clopen piece W and split into nonempty adjacent-overlapping chains
private lemma exists_split_cover_on {X : Type} [MetricSpace X] [CompactSpace X]
    (harcs : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1))
    {W : Set X} (hW : IsClopen W) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (SplitChain X),
      (⋃ S ∈ L, S.W) = W ∧
      L.Pairwise (fun S T => Disjoint S.W T.W) ∧
      ∀ S ∈ L, ∀ i, ∀ a ∈ S.U i, ∀ b ∈ S.U i, dist a b < ε := by
  obtain ⟨L0, hcov0, hdisj0, hdiam0⟩ := exists_clopen_chain_cover harcs hε
  -- Intersect each C ∈ L0 with W and split via split_raw_chain
  have hrec : ∀ (M : List (RawChain X)),
      M.Pairwise (fun C D => Disjoint C.W D.W) →
      (∀ C ∈ M, ∀ i, ∀ a ∈ C.U i, ∀ b ∈ C.U i, dist a b < ε) →
      ∃ L : List (SplitChain X),
        (⋃ S ∈ L, S.W) = W ∩ (⋃ C ∈ M, C.W) ∧
        L.Pairwise (fun S T => Disjoint S.W T.W) ∧
        ∀ S ∈ L, ∀ i, ∀ a ∈ S.U i, ∀ b ∈ S.U i, dist a b < ε := by
    intro M
    induction M with
    | nil =>
      intro _ _; exact ⟨[], by simp, by simp, by simp⟩
    | cons C Ms ih =>
      intro hMdisj hMdiam
      rw [List.pairwise_cons] at hMdisj
      obtain ⟨Lrest, hRcov, hRdisj, hRdiam⟩ := ih hMdisj.2 (fun D hD => hMdiam D (List.mem_cons_of_mem C hD))
      let CW : RawChain X := {
        W := W ∩ C.W,
        hW := hW.inter C.hW,
        m := C.m,
        U := fun i => W ∩ C.U i,
        hopen := fun i => hW.isOpen.inter (C.hopen i),
        hsub := fun i => Set.inter_subset_inter_right W (C.hsub i),
        hcover := fun y ⟨hyW, hyC⟩ => by
          rcases mem_iUnion.mp (C.hcover hyC) with ⟨i, hi⟩
          exact mem_iUnion.mpr ⟨i, hyW, hi⟩,
        hdisj := fun i j hd => (C.hdisj i j hd).mono Set.inter_subset_right Set.inter_subset_right }
      obtain ⟨LC, hCcov, hCdisj, hCdiam⟩ := split_raw_chain ε CW
        (fun i a ha b hb => hMdiam C (List.mem_cons_self ..) i a ha.2 b hb.2)
      refine ⟨LC ++ Lrest, ?_, ?_, ?_⟩
      · have h1 : (⋃ S ∈ LC ++ Lrest, S.W) = (⋃ S ∈ LC, S.W) ∪ (⋃ S ∈ Lrest, S.W) := by
          ext y; simp [or_and_right, exists_or]
        have h2 : (⋃ D ∈ C :: Ms, D.W) = C.W ∪ ⋃ D ∈ Ms, D.W := by
          ext y; simp
        rw [h1, hCcov, hRcov, h2, Set.inter_union_distrib_left]
      · rw [List.pairwise_append]
        refine ⟨hCdisj, hRdisj, fun S hS T hT => ?_⟩
        have hSW : S.W ⊆ C.W := by
          have : S.W ⊆ CW.W := by rw [← hCcov]; intro z hz; exact mem_iUnion₂.mpr ⟨S, hS, hz⟩
          exact this.trans Set.inter_subset_right
        have hTW : T.W ⊆ ⋃ D ∈ Ms, D.W := by
          have : T.W ⊆ W ∩ ⋃ D ∈ Ms, D.W := by rw [← hRcov]; intro z hz; exact mem_iUnion₂.mpr ⟨T, hT, hz⟩
          exact this.trans Set.inter_subset_right
        rw [Set.disjoint_left]
        intro y hyS hyT
        rcases mem_iUnion₂.mp (hTW hyT) with ⟨D, hD, hyD⟩
        exact Set.disjoint_left.mp (hMdisj.1 D hD) (hSW hyS) hyD
      · intro S hS
        rcases List.mem_append.mp hS with hS | hS
        · exact hCdiam S hS
        · exact hRdiam S hS
  obtain ⟨L, hcov, hdisj, hdiam⟩ := hrec L0 hdisj0 hdiam0
  rw [hcov0, Set.inter_univ] at hcov
  exact ⟨L, hcov, hdisj, hdiam⟩

-- ============================================================================
-- Section 3: Chain coordinate g_P, Stage structure, and Step n -> n + 1
-- ============================================================================

private noncomputable def linkWeight {X : Type} [MetricSpace X] (U : Set X) (x : X) : ℝ :=
  if Uᶜ = ∅ then 1 else Metric.infDist x Uᶜ

private lemma continuous_linkWeight {X : Type} [MetricSpace X] (U : Set X) :
    Continuous (linkWeight U) := by
  unfold linkWeight
  by_cases h : Uᶜ = ∅
  · simp [h, continuous_const]
  · simp [h, Metric.continuous_infDist_pt]

private lemma linkWeight_nonneg {X : Type} [MetricSpace X] (U : Set X) (x : X) :
    0 ≤ linkWeight U x := by
  unfold linkWeight
  split_ifs
  · norm_num
  · exact Metric.infDist_nonneg

private lemma linkWeight_pos_iff {X : Type} [MetricSpace X] {U : Set X} (hU : IsOpen U) (x : X) :
    0 < linkWeight U x ↔ x ∈ U := by
  unfold linkWeight
  split_ifs with h
  · have hUuniv : U = Set.univ := Set.compl_empty_iff.mp h
    simp [hUuniv]
  · have hne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr h
    rw [← hU.isClosed_compl.notMem_iff_infDist_pos hne]
    simp

private noncomputable def chainCoord {X : Type} [MetricSpace X] (S : SplitChain X) (x : X) : ℝ :=
  (∑ i : Fin (S.m + 1), ((i.val : ℝ) + 1 / 2) * linkWeight (S.U i) x) /
    (∑ i : Fin (S.m + 1), linkWeight (S.U i) x)

private lemma chainCoord_den_pos {X : Type} [MetricSpace X] (S : SplitChain X)
    {x : X} (hx : x ∈ S.W) :
    0 < ∑ i : Fin (S.m + 1), linkWeight (S.U i) x := by
  rcases mem_iUnion.mp (S.hcover hx) with ⟨i0, hi0⟩
  have hpos : 0 < linkWeight (S.U i0) x := (linkWeight_pos_iff (S.hopen i0) x).mpr hi0
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i => linkWeight (S.U i) x)
    (fun i _ => linkWeight_nonneg _ x) (Finset.mem_univ i0))

private lemma continuousOn_chainCoord {X : Type} [MetricSpace X] (S : SplitChain X) :
    ContinuousOn (chainCoord S) S.W := by
  unfold chainCoord
  refine ContinuousOn.div ?_ ?_ (fun x hx => (chainCoord_den_pos S hx).ne')
  · exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_linkWeight (S.U i))).continuousOn
  · exact (continuous_finsetSum _ fun i _ => continuous_linkWeight (S.U i)).continuousOn

private lemma chainCoord_bounds {X : Type} [MetricSpace X] (S : SplitChain X)
    {x : X} (hx : x ∈ S.W) :
    1 / 2 ≤ chainCoord S x ∧ chainCoord S x ≤ (S.m : ℝ) + 1 / 2 := by
  have hden := chainCoord_den_pos S hx
  unfold chainCoord
  constructor
  · rw [le_div_iff₀ hden, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (1 / 2 : ℝ) ≤ (i.val : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
    exact mul_le_mul_of_nonneg_right hi (linkWeight_nonneg _ x)
  · rw [div_le_iff₀ hden, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (i.val : ℝ) + 1 / 2 ≤ (S.m : ℝ) + 1 / 2 := by
      have : (i.val : ℝ) ≤ (S.m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      linarith
    exact mul_le_mul_of_nonneg_right hi (linkWeight_nonneg _ x)

private lemma chainCoord_dist_link {X : Type} [MetricSpace X] (S : SplitChain X)
    {x : X} {i : Fin (S.m + 1)} (hxi : x ∈ S.U i) :
    |chainCoord S x - ((i.val : ℝ) + 1 / 2)| ≤ 1 := by
  have hxW : x ∈ S.W := S.hsub i hxi
  have hden := chainCoord_den_pos S hxW
  set D := ∑ j : Fin (S.m + 1), linkWeight (S.U j) x
  have hdiff : chainCoord S x - ((i.val : ℝ) + 1 / 2) =
      (∑ j : Fin (S.m + 1), (((j.val : ℝ) + 1 / 2) - ((i.val : ℝ) + 1 / 2)) * linkWeight (S.U j) x) / D := by
    unfold chainCoord
    have hmul : ((i.val : ℝ) + 1 / 2) = (((i.val : ℝ) + 1 / 2) * D) / D := by
      rw [mul_div_cancel_right₀ _ hden.ne']
    conv_lhs => rw [hmul]
    rw [← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff, abs_div, abs_of_pos hden, div_le_one hden]
  calc |∑ j : Fin (S.m + 1), (((j.val : ℝ) + 1 / 2) - ((i.val : ℝ) + 1 / 2)) * linkWeight (S.U j) x|
      ≤ ∑ j : Fin (S.m + 1), |(((j.val : ℝ) + 1 / 2) - ((i.val : ℝ) + 1 / 2)) * linkWeight (S.U j) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (S.m + 1), linkWeight (S.U j) x := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hxj : x ∈ S.U j
        · have hnd : natDist i.val j.val ≤ 1 := by
            by_contra hgt
            push Not at hgt
            exact Set.disjoint_left.mp (S.hdisj i j hgt) hxi hxj
          have habs : |((j.val : ℝ) + 1 / 2) - ((i.val : ℝ) + 1 / 2)| ≤ 1 := by
            have h1 : (j.val : ℝ) - (i.val : ℝ) ≤ 1 := by
              have : j.val ≤ i.val + 1 := by unfold natDist at hnd; omega
              have : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast this
              linarith
            have h2 : (i.val : ℝ) - (j.val : ℝ) ≤ 1 := by
              have : i.val ≤ j.val + 1 := by unfold natDist at hnd; omega
              have : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast this
              linarith
            rw [abs_le]; constructor <;> linarith
          rw [abs_mul, abs_of_nonneg (linkWeight_nonneg _ x)]
          exact le_trans (mul_le_mul_of_nonneg_right habs (linkWeight_nonneg _ x)) (by linarith)
        · have hw0 : linkWeight (S.U j) x = 0 := by
            have hnn := linkWeight_nonneg (S.U j) x
            have hnp : ¬ (0 < linkWeight (S.U j) x) := mt (linkWeight_pos_iff (S.hopen j) x).mp hxj
            linarith
          simp [hw0]

private structure PlacedPiece (X : Type) (n : ℕ) [MetricSpace X] where
  chain : SplitChain X
  hdiam : ∀ i, ∀ a ∈ chain.U i, ∀ b ∈ chain.U i, dist a b < (1 / 2 : ℝ) ^ n
  Φ : ℝ × ℝ → ℝ × ℝ
  hΦ_cont : ContinuousOn Φ (strip chain.m)
  hΦ_inj : Set.InjOn Φ (strip chain.m)
  hΦ_diam : ∀ i : Fin (chain.m + 1), ∀ p ∈ block i.val, ∀ q ∈ block i.val,
    dist (Φ p) (Φ q) ≤ (1 / 2 : ℝ) ^ n

private noncomputable def boxAt {X : Type} {n : ℕ} [MetricSpace X]
    (P : PlacedPiece X n) (x : X) : Set (ℝ × ℝ) :=
  P.Φ '' (Icc (chainCoord P.chain x - 1 / 2) (chainCoord P.chain x + 1 / 2) ×ˢ Icc (0 : ℝ) 1)

private lemma boxAt_sub_im {X : Type} {n : ℕ} [MetricSpace X]
    (P : PlacedPiece X n) {x : X} (hx : x ∈ P.chain.W) :
    boxAt P x ⊆ P.Φ '' strip P.chain.m := by
  have hb := chainCoord_bounds P.chain hx
  refine Set.image_mono (Set.prod_mono (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) subset_rfl)

private lemma boxAt_diam {X : Type} {n : ℕ} [MetricSpace X]
    (P : PlacedPiece X n) {x : X} (hx : x ∈ P.chain.W)
    {p q : ℝ × ℝ} (hp : p ∈ boxAt P x) (hq : q ∈ boxAt P x) :
    dist p q ≤ 2 * (1 / 2 : ℝ) ^ n := by
  rcases hp with ⟨p0, ⟨hp0x, hp0y⟩, rfl⟩
  rcases hq with ⟨q0, ⟨hq0x, hq0y⟩, rfl⟩
  have hb := chainCoord_bounds P.chain hx
  set a := chainCoord P.chain x - 1 / 2 with ha_def
  have ha0 : 0 ≤ a := by linarith [hb.1, ha_def]
  have ham : a ≤ (P.chain.m : ℝ) := by linarith [hb.2, ha_def]
  have hp0x' : p0.1 ∈ Icc a (a + 1) := ⟨hp0x.1, by linarith [hp0x.2, ha_def]⟩
  have hq0x' : q0.1 ∈ Icc a (a + 1) := ⟨hq0x.1, by linarith [hq0x.2, ha_def]⟩
  by_cases htop : a = (P.chain.m : ℝ)
  · have hp_blk : p0 ∈ block P.chain.m := ⟨⟨by linarith [hp0x'.1], by linarith [hp0x'.2]⟩, hp0y⟩
    have hq_blk : q0 ∈ block P.chain.m := ⟨⟨by linarith [hq0x'.1], by linarith [hq0x'.2]⟩, hq0y⟩
    have h1 := P.hΦ_diam ⟨P.chain.m, Nat.lt_succ_self _⟩ p0 hp_blk q0 hq_blk
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  · have ha_lt : a < (P.chain.m : ℝ) := lt_of_le_of_ne ham htop
    let k : ℕ := ⌊a⌋₊
    have hk_lt : k < P.chain.m := (Nat.floor_lt ha0).mpr ha_lt
    have hk_le : (k : ℝ) ≤ a := Nat.floor_le ha0
    have ha_lt_k1 : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
    let mid : ℝ × ℝ := ((k : ℝ) + 1, 0)
    have hmid1 : mid ∈ block k := ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    have hmid2 : mid ∈ block (k + 1) := ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨le_rfl, by norm_num⟩⟩
    have hpt : ∀ r : ℝ × ℝ, r.1 ∈ Icc a (a + 1) → r.2 ∈ Icc (0 : ℝ) 1 →
        dist (P.Φ r) (P.Φ mid) ≤ (1 / 2 : ℝ) ^ n := by
      intro r hr1 hr2
      by_cases hle : r.1 ≤ (k : ℝ) + 1
      · exact P.hΦ_diam ⟨k, by omega⟩ r ⟨⟨by linarith [hr1.1], hle⟩, hr2⟩ mid hmid1
      · exact P.hΦ_diam ⟨k + 1, by omega⟩ r ⟨⟨by push_cast; linarith, by push_cast; linarith [hr1.2]⟩, hr2⟩ mid hmid2
    calc dist (P.Φ p0) (P.Φ q0)
        ≤ dist (P.Φ p0) (P.Φ mid) + dist (P.Φ mid) (P.Φ q0) := dist_triangle _ _ _
      _ = dist (P.Φ p0) (P.Φ mid) + dist (P.Φ q0) (P.Φ mid) := by rw [dist_comm (P.Φ mid)]
      _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n :=
          add_le_add (hpt p0 hp0x' hp0y) (hpt q0 hq0x' hq0y)
      _ = 2 * (1 / 2 : ℝ) ^ n := by ring

private lemma refine_piece {X : Type} [MetricSpace X] [CompactSpace X]
    (harcs : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1))
    {n : ℕ} (P : PlacedPiece X n) :
    ∃ Qs : List (PlacedPiece X (n + 1)),
      (⋃ Q ∈ Qs, Q.chain.W) = P.chain.W ∧
      Qs.Pairwise (fun Q R => Disjoint Q.chain.W R.chain.W) ∧
      Qs.Pairwise (fun Q R => Disjoint (Q.Φ '' strip Q.chain.m) (R.Φ '' strip R.chain.m)) ∧
      (∀ Q ∈ Qs, Q.Φ '' strip Q.chain.m ⊆ P.Φ '' strip P.chain.m) ∧
      (∀ Q ∈ Qs, ∀ x ∈ Q.chain.W, boxAt Q x ⊆ boxAt P x) := by
  classical
  -- Step 1: uniform continuity of P.Φ on compact strip P.chain.m
  have hΦ_uc := (isCompact_strip P.chain.m).uniformContinuousOn_of_continuous P.hΦ_cont
  rw [Metric.uniformContinuousOn_iff] at hΦ_uc
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hΦ_uc ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  let δ1 : ℝ := min (δ0 / 5) (1 / 20)
  have hδ1_pos : 0 < δ1 := lt_min (by positivity) (by norm_num)
  have hδ1_20 : δ1 ≤ 1 / 20 := min_le_right _ _
  have hδ1_Φ : ∀ p ∈ strip P.chain.m, ∀ q ∈ strip P.chain.m,
      dist p q ≤ 4 * δ1 → dist (P.Φ p) (P.Φ q) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro p hp q hq hdist
    have hlt : dist p q < δ0 := by
      have : δ1 ≤ δ0 / 5 := min_le_left _ _
      linarith
    exact (hδ0 p hp q hq hlt).le
  -- Step 2: uniform continuity of chainCoord P.chain on compact P.chain.W
  have hg_uc := (P.chain.hW.isClosed.isCompact).uniformContinuousOn_of_continuous
    (continuousOn_chainCoord P.chain)
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨ε0, hε0_pos, hε0⟩ := hg_uc (δ1 / 2) (by positivity)
  let ε' : ℝ := min ε0 ((1 / 2 : ℝ) ^ (n + 1))
  have hε'_pos : 0 < ε' := lt_min hε0_pos (by positivity)
  -- Step 3: get refined split chain cover of P.chain.W at mesh ε'
  obtain ⟨Ls, hLs_cov, hLs_disj, hLs_diam⟩ := exists_split_cover_on harcs P.chain.hW hε'_pos
  let s : ℕ := Ls.length
  have hs_pos : 0 < s := by
    by_contra hs0
    have hLs_nil : Ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hLs_nil] at hLs_cov
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty] at hLs_cov
    obtain ⟨x, hx⟩ := P.chain.hW_ne
    rw [← hLs_cov] at hx
    exact hx
  -- Shared parameterized helpers for index b : Fin s (avoids whnf blowup & duplication)
  let SOf (b : Fin s) : SplitChain X := Ls[b.val]'(by omega)
  let xSampleOf (b : Fin s) : Fin ((SOf b).m + 1) → X := fun j => ((SOf b).hU_ne j).choose
  let tOf (b : Fin s) : Fin ((SOf b).m + 1) → ℝ := fun j => chainCoord P.chain (xSampleOf b j)
  let α : ℝ := min (δ1 / 2) (1 / 4)
  let βOf (b : Fin s) : ℝ := min (δ1 / 2) (1 / (2 * (s : ℝ) * (((SOf b).m : ℝ) + 1)))
  let yLoOf (b : Fin s) : ℝ := (2 * (b.val : ℝ)) / (2 * (s : ℝ))
  let ΨOf (b : Fin s) : ℝ × ℝ → ℝ × ℝ := fun p => (pwLin (tOf b) p.1 + α * p.2, yLoOf b + βOf b * p.1)
  have hxSample_mem : ∀ (b : Fin s) (j : Fin ((SOf b).m + 1)), xSampleOf b j ∈ (SOf b).U j :=
    fun b j => ((SOf b).hU_ne j).choose_spec
  have hS_sub_PW : ∀ b : Fin s, (SOf b).W ⊆ P.chain.W := fun b => by
    rw [← hLs_cov]
    intro z hz; exact mem_iUnion₂.mpr ⟨SOf b, List.getElem_mem _, hz⟩
  have ht_bounds : ∀ (b : Fin s) (j : Fin ((SOf b).m + 1)),
      1 / 2 ≤ tOf b j ∧ tOf b j ≤ (P.chain.m : ℝ) + 1 / 2 :=
    fun b j => chainCoord_bounds P.chain (hS_sub_PW b ((SOf b).hsub j (hxSample_mem b j)))
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_le_d : α ≤ δ1 / 2 := min_le_left _ _
  have hα_le_4 : α ≤ 1 / 4 := min_le_right _ _
  have hβ_pos : ∀ b : Fin s, 0 < βOf b := fun b => lt_min (by positivity) (by positivity)
  have hβ_le_d : ∀ b : Fin s, βOf b ≤ δ1 / 2 := fun b => min_le_left _ _
  have hβ_mul_le : ∀ (b : Fin s) {u : ℝ}, 0 ≤ u → u ≤ ((SOf b).m : ℝ) + 1 →
      βOf b * u ≤ 1 / (2 * (s : ℝ)) := by
    intro b u _ hu1
    have hβ_le : βOf b ≤ 1 / (2 * (s : ℝ) * (((SOf b).m : ℝ) + 1)) := min_le_right _ _
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hSm1 : (0 : ℝ) < ((SOf b).m : ℝ) + 1 := by positivity
    calc βOf b * u ≤ βOf b * (((SOf b).m : ℝ) + 1) := mul_le_mul_of_nonneg_left hu1 (hβ_pos b).le
      _ ≤ (1 / (2 * (s : ℝ) * (((SOf b).m : ℝ) + 1))) * (((SOf b).m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hβ_le hSm1.le
      _ = 1 / (2 * (s : ℝ)) := by field_simp
  have hyLo_nonneg : ∀ b : Fin s, 0 ≤ yLoOf b := fun b => by dsimp only [yLoOf]; positivity
  have hy_slice : ∀ (b : Fin s) {u : ℝ}, 0 ≤ u → u ≤ ((SOf b).m : ℝ) + 1 →
      (2 * (b.val : ℝ)) / (2 * (s : ℝ)) ≤ yLoOf b + βOf b * u ∧
      yLoOf b + βOf b * u ≤ (2 * (b.val : ℝ) + 1) / (2 * (s : ℝ)) ∧
      (2 * (b.val : ℝ) + 1) / (2 * (s : ℝ)) ≤ 1 := by
    intro b u hu0 hu1
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hb_le : (b.val : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast b.isLt
    have hβu := hβ_mul_le b hu0 hu1
    have hlo : (2 * (b.val : ℝ)) / (2 * (s : ℝ)) ≤ yLoOf b + βOf b * u := by
      dsimp only [yLoOf]; linarith [mul_nonneg (hβ_pos b).le hu0]
    have hhi : yLoOf b + βOf b * u ≤ (2 * (b.val : ℝ) + 1) / (2 * (s : ℝ)) := by
      dsimp only [yLoOf]; rw [add_div]; linarith
    have hle1 : (2 * (b.val : ℝ) + 1) / (2 * (s : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact ⟨hlo, hhi, hle1⟩
  have hΨ_sub : ∀ (b : Fin s), ∀ p ∈ strip (SOf b).m, ΨOf b p ∈ strip P.chain.m := by
    rintro b ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    have hT := pwLin_bounds (ht_bounds b) u
    have hys := hy_slice b hu0 hu1
    refine ⟨⟨by nlinarith, by nlinarith⟩,
      ⟨add_nonneg (hyLo_nonneg b) (mul_nonneg (hβ_pos b).le hu0), le_trans hys.2.1 hys.2.2⟩⟩
  have hstep_t : ∀ (b : Fin s) (r : ℕ) (hr : r + 1 < (SOf b).m + 1),
      |tOf b ⟨r + 1, hr⟩ - tOf b ⟨r, by omega⟩| ≤ δ1 := by
    intro b r hr
    obtain ⟨z, hz1, hz2⟩ := (SOf b).hadj r hr
    have hS_mem : SOf b ∈ Ls := List.getElem_mem _
    have hd1 : dist (xSampleOf b ⟨r, by omega⟩) z < ε0 :=
      lt_of_lt_of_le (hLs_diam (SOf b) hS_mem ⟨r, by omega⟩ _ (hxSample_mem b _) z hz1) (min_le_left _ _)
    have hd2 : dist z (xSampleOf b ⟨r + 1, hr⟩) < ε0 :=
      lt_of_lt_of_le (hLs_diam (SOf b) hS_mem ⟨r + 1, hr⟩ z hz2 _ (hxSample_mem b _)) (min_le_left _ _)
    have hg1 : |tOf b ⟨r, by omega⟩ - chainCoord P.chain z| < δ1 / 2 :=
      hε0 _ (hS_sub_PW b ((SOf b).hsub _ (hxSample_mem b _))) z (hS_sub_PW b ((SOf b).hsub _ hz1)) hd1
    have hg2 : |chainCoord P.chain z - tOf b ⟨r + 1, hr⟩| < δ1 / 2 :=
      hε0 z (hS_sub_PW b ((SOf b).hsub _ hz2)) _ (hS_sub_PW b ((SOf b).hsub _ (hxSample_mem b _))) hd2
    have htri := abs_sub_le (tOf b ⟨r + 1, hr⟩) (chainCoord P.chain z) (tOf b ⟨r, by omega⟩)
    rw [abs_sub_comm (tOf b ⟨r + 1, hr⟩) (chainCoord P.chain z),
        abs_sub_comm (chainCoord P.chain z) (tOf b ⟨r, by omega⟩)] at htri
    linarith
  have hΨ_cont : ∀ b : Fin s, Continuous (ΨOf b) := fun b =>
    ((continuous_pwLin (tOf b)).comp continuous_fst |>.add (continuous_const.mul continuous_snd)).prodMk
      (continuous_const.add (continuous_const.mul continuous_fst))
  have hΨ_inj : ∀ b : Fin s, Function.Injective (ΨOf b) := by
    intro b ⟨u1, v1⟩ ⟨u2, v2⟩ heq
    have h2 : yLoOf b + βOf b * u1 = yLoOf b + βOf b * u2 := congrArg Prod.snd heq
    have hu : u1 = u2 := mul_left_cancel₀ (hβ_pos b).ne' (by linarith)
    subst hu
    have h1 : pwLin (tOf b) u1 + α * v1 = pwLin (tOf b) u1 + α * v2 := congrArg Prod.fst heq
    have hv : v1 = v2 := mul_left_cancel₀ hα_pos.ne' (by linarith)
    subst hv; rfl
  let mkSub (b : Fin s) : PlacedPiece X (n + 1) :=
    { chain := SOf b
      hdiam := fun i a ha b' hb' =>
        lt_of_lt_of_le (hLs_diam (SOf b) (List.getElem_mem _) i a ha b' hb') (min_le_right _ _)
      Φ := P.Φ ∘ ΨOf b
      hΦ_cont := P.hΦ_cont.comp (hΨ_cont b).continuousOn (hΨ_sub b)
      hΦ_inj := fun p hp q hq heq => hΨ_inj b (P.hΦ_inj (hΨ_sub b p hp) (hΨ_sub b q hq) heq)
      hΦ_diam := fun j p hp q hq => by
        have hj_le : (j.val : ℝ) + 1 ≤ ((SOf b).m : ℝ) + 1 := by exact_mod_cast j.isLt
        have hpS : p ∈ strip (SOf b).m :=
          ⟨⟨by linarith [hp.1.1, Nat.cast_nonneg (α := ℝ) j.val], by linarith [hp.1.2]⟩, hp.2⟩
        have hqS : q ∈ strip (SOf b).m :=
          ⟨⟨by linarith [hq.1.1, Nat.cast_nonneg (α := ℝ) j.val], by linarith [hq.1.2]⟩, hq.2⟩
        apply hδ1_Φ (ΨOf b p) (hΨ_sub b p hpS) (ΨOf b q) (hΨ_sub b q hqS)
        have hTp : |pwLin (tOf b) p.1 - tOf b j| ≤ δ1 :=
          (pwLin_dist_le hδ1_pos.le (hstep_t b) j p.1).1 (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        have hTq : |pwLin (tOf b) q.1 - tOf b j| ≤ δ1 :=
          (pwLin_dist_le hδ1_pos.le (hstep_t b) j q.1).1 (abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
        have hdx : |(pwLin (tOf b) p.1 + α * p.2) - (pwLin (tOf b) q.1 + α * q.2)| ≤ 4 * δ1 := by
          have heq : (pwLin (tOf b) p.1 + α * p.2) - (pwLin (tOf b) q.1 + α * q.2) =
              (pwLin (tOf b) p.1 - tOf b j) - (pwLin (tOf b) q.1 - tOf b j) + α * (p.2 - q.2) := by ring
          rw [heq]
          have hv : |p.2 - q.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
          calc |(pwLin (tOf b) p.1 - tOf b j) - (pwLin (tOf b) q.1 - tOf b j) + α * (p.2 - q.2)|
              ≤ |(pwLin (tOf b) p.1 - tOf b j) - (pwLin (tOf b) q.1 - tOf b j)| + |α * (p.2 - q.2)| := abs_add_le _ _
            _ ≤ |pwLin (tOf b) p.1 - tOf b j| + |pwLin (tOf b) q.1 - tOf b j| + α * |p.2 - q.2| := by
                rw [abs_mul, abs_of_pos hα_pos]
                linarith [abs_sub (pwLin (tOf b) p.1 - tOf b j) (pwLin (tOf b) q.1 - tOf b j)]
            _ ≤ δ1 + δ1 + (δ1 / 2) * 1 := by nlinarith
            _ ≤ 4 * δ1 := by linarith
        have hdy : |(yLoOf b + βOf b * p.1) - (yLoOf b + βOf b * q.1)| ≤ 4 * δ1 := by
          have heq : (yLoOf b + βOf b * p.1) - (yLoOf b + βOf b * q.1) = βOf b * (p.1 - q.1) := by ring
          rw [heq, abs_mul, abs_of_pos (hβ_pos b)]
          have hu : |p.1 - q.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
          have hβl := hβ_le_d b
          nlinarith [hβ_pos b, abs_nonneg (p.1 - q.1)]
        exact max_le hdx hdy }
  let Qs : List (PlacedPiece X (n + 1)) := List.ofFn mkSub
  refine ⟨Qs, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cover of P.chain.W
    rw [← hLs_cov]
    ext x
    simp only [Qs, mem_iUnion, List.mem_ofFn, exists_prop]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hx⟩
      exact ⟨Ls[b.val], List.getElem_mem _, hx⟩
    · rintro ⟨S, hS, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
      exact ⟨mkSub ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, hx⟩
  · -- Pairwise disjoint W
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Qs, List.length_ofFn] at hi hj
    simp only [Qs, List.getElem_ofFn]
    exact (List.pairwise_iff_getElem.mp hLs_disj) i j hi hj hij
  · -- Pairwise disjoint images
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Qs, List.length_ofFn] at hi hj
    simp only [Qs, List.getElem_ofFn]
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hΨ_eq : ΨOf ⟨i, hi⟩ p = ΨOf ⟨j, hj⟩ q :=
      P.hΦ_inj (hΨ_sub ⟨i, hi⟩ p hp) (hΨ_sub ⟨j, hj⟩ q hq) heq.symm
    have hy_eq : (ΨOf ⟨i, hi⟩ p).2 = (ΨOf ⟨j, hj⟩ q).2 := congrArg Prod.snd hΨ_eq
    have hi_sl := hy_slice ⟨i, hi⟩ hp.1.1 hp.1.2
    have hj_sl := hy_slice ⟨j, hj⟩ hq.1.1 hq.1.2
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hlt : (2 * (i : ℝ) + 1) / (2 * (s : ℝ)) < (2 * (j : ℝ)) / (2 * (s : ℝ)) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    dsimp only [ΨOf] at hy_eq
    linarith [hi_sl.2.1, hj_sl.1]
  · -- Image containment in P.Φ '' strip P.chain.m
    intro Q hQ
    rcases List.mem_ofFn.mp hQ with ⟨b, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ΨOf b p, hΨ_sub b p hp, rfl⟩
  · -- Exact boxAt nesting: boxAt Q x ⊆ boxAt P x
    intro Q hQ x hx
    rcases List.mem_ofFn.mp hQ with ⟨b, rfl⟩
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv0, hv1⟩⟩, rfl⟩
    have hS_mem : SOf b ∈ Ls := List.getElem_mem _
    have hu_b : 0 ≤ u ∧ u ≤ ((SOf b).m : ℝ) + 1 := by
      have hgS := chainCoord_bounds (SOf b) hx
      exact ⟨by linarith [hgS.1], by linarith [hgS.2]⟩
    have hys := hy_slice b hu_b.1 hu_b.2
    rcases mem_iUnion.mp ((SOf b).hcover hx) with ⟨j, hxj⟩
    have hxj_g := chainCoord_dist_link (SOf b) hxj
    have hu_j : |u - ((j.val : ℝ) + 1 / 2)| ≤ 3 / 2 := by
      rw [abs_le] at hxj_g ⊢
      exact ⟨by linarith, by linarith⟩
    have hTu_tj : |pwLin (tOf b) u - tOf b j| ≤ 2 * δ1 := (pwLin_dist_le hδ1_pos.le (hstep_t b) j u).2 hu_j
    have hdx_j : dist x (xSampleOf b j) < ε0 :=
      lt_of_lt_of_le (hLs_diam (SOf b) hS_mem j x hxj _ (hxSample_mem b j)) (min_le_left _ _)
    have hgx_tj : |chainCoord P.chain x - tOf b j| < δ1 / 2 :=
      hε0 x (hS_sub_PW b hx) _ (hS_sub_PW b ((SOf b).hsub j (hxSample_mem b j))) hdx_j
    have hclose : |(pwLin (tOf b) u + α * v) - chainCoord P.chain x| ≤ 1 / 2 := by
      have heq : (pwLin (tOf b) u + α * v) - chainCoord P.chain x =
          (pwLin (tOf b) u - tOf b j) - (chainCoord P.chain x - tOf b j) + α * v := by ring
      rw [heq]
      calc |(pwLin (tOf b) u - tOf b j) - (chainCoord P.chain x - tOf b j) + α * v|
          ≤ |(pwLin (tOf b) u - tOf b j) - (chainCoord P.chain x - tOf b j)| + |α * v| := abs_add_le _ _
        _ ≤ |pwLin (tOf b) u - tOf b j| + |chainCoord P.chain x - tOf b j| + α * v := by
            rw [abs_of_nonneg (mul_nonneg hα_pos.le hv0)]
            linarith [abs_sub (pwLin (tOf b) u - tOf b j) (chainCoord P.chain x - tOf b j)]
        _ ≤ 2 * δ1 + δ1 / 2 + (δ1 / 2) * 1 := by nlinarith
        _ ≤ 1 / 2 := by linarith
    refine ⟨ΨOf b (u, v),
      ⟨⟨by linarith [(abs_le.mp hclose).1], by linarith [(abs_le.mp hclose).2]⟩,
       ⟨add_nonneg (hyLo_nonneg b) (mul_nonneg (hβ_pos b).le hu_b.1), le_trans hys.2.1 hys.2.2⟩⟩, rfl⟩

-- ============================================================================
-- Section 4: Global stage sequence, uniform limit, injectivity, embedding
-- ============================================================================

private structure Stage (X : Type) (n : ℕ) [MetricSpace X] where
  pieces : List (PlacedPiece X n)
  hcover : (⋃ P ∈ pieces, P.chain.W) = Set.univ
  hdisjW : pieces.Pairwise (fun P Q => Disjoint P.chain.W Q.chain.W)
  hdisjIm : pieces.Pairwise (fun P Q => Disjoint (P.Φ '' strip P.chain.m) (Q.Φ '' strip Q.chain.m))

private lemma build_stage0 {X : Type} [MetricSpace X] [CompactSpace X]
    (harcs : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1)) :
    Nonempty (Stage X 0) := by
  obtain ⟨Ls, hcov, hdisj, hdiam⟩ := exists_split_cover_on harcs isClopen_univ one_pos
  let mk0 (b : Fin Ls.length) : PlacedPiece X 0 :=
    let S := Ls[b.val]
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / 2, 2 * (b.val : ℝ) + p.2 / 2)
    { chain := S
      hdiam := fun i a ha b' hb' => by simpa using hdiam S (List.getElem_mem _) i a ha b' hb'
      Φ := Φ
      hΦ_cont := ((continuous_fst.div_const 2).prodMk (continuous_const.add (continuous_snd.div_const 2))).continuousOn
      hΦ_inj := by
        rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
        have h1 : u1 / 2 = u2 / 2 := congrArg Prod.fst heq
        have h2 : 2 * (b.val : ℝ) + v1 / 2 = 2 * (b.val : ℝ) + v2 / 2 := congrArg Prod.snd heq
        exact Prod.ext (by linarith) (by linarith)
      hΦ_diam := fun j p hp q hq => by
        simp only [pow_zero]
        have h1 : |p.1 / 2 - q.1 / 2| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
        have h2 : |(2 * (b.val : ℝ) + p.2 / 2) - (2 * (b.val : ℝ) + q.2 / 2)| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
        exact max_le h1 h2 }
  refine ⟨{
    pieces := List.ofFn mk0
    hcover := by
      rw [← hcov]; ext x
      simp only [mem_iUnion, List.mem_ofFn, exists_prop]
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, hx⟩; exact ⟨Ls[b.val], List.getElem_mem _, hx⟩
      · rintro ⟨S, hS, hx⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
        exact ⟨mk0 ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, hx⟩
    hdisjW := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact (List.pairwise_iff_getElem.mp hdisj) i j hi hj hij
    hdisjIm := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      have h2 : 2 * (j : ℝ) + q.2 / 2 = 2 * (i : ℝ) + p.2 / 2 := congrArg Prod.snd heq
      have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2] }⟩

private lemma refine_stage {X : Type} [MetricSpace X] [CompactSpace X]
    (harcs : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1))
    {n : ℕ} (St : Stage X n) :
    ∃ St' : Stage X (n + 1),
      ∀ P ∈ St.pieces, ∀ Q ∈ St'.pieces, ∀ x ∈ P.chain.W, x ∈ Q.chain.W →
        boxAt Q x ⊆ boxAt P x := by
  classical
  have hrec : ∀ (M : List (PlacedPiece X n)),
      M.Pairwise (fun P Q => Disjoint P.chain.W Q.chain.W) →
      M.Pairwise (fun P Q => Disjoint (P.Φ '' strip P.chain.m) (Q.Φ '' strip Q.chain.m)) →
      ∃ Qs : List (PlacedPiece X (n + 1)),
        (⋃ Q ∈ Qs, Q.chain.W) = (⋃ P ∈ M, P.chain.W) ∧
        Qs.Pairwise (fun Q R => Disjoint Q.chain.W R.chain.W) ∧
        Qs.Pairwise (fun Q R => Disjoint (Q.Φ '' strip Q.chain.m) (R.Φ '' strip R.chain.m)) ∧
        (∀ Q ∈ Qs, Q.Φ '' strip Q.chain.m ⊆ ⋃ P ∈ M, P.Φ '' strip P.chain.m) ∧
        (∀ P ∈ M, ∀ Q ∈ Qs, ∀ x ∈ P.chain.W, x ∈ Q.chain.W → boxAt Q x ⊆ boxAt P x) := by
    intro M
    induction M with
    | nil =>
      intro _ _; exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
    | cons P Ms ih =>
      intro hdisjW hdisjIm
      rw [List.pairwise_cons] at hdisjW hdisjIm
      obtain ⟨Qrest, hRcov, hRdisjW, hRdisjIm, hRim, hRnest⟩ := ih hdisjW.2 hdisjIm.2
      obtain ⟨QP, hPcov, hPdisjW, hPdisjIm, hPim, hPnest⟩ := refine_piece harcs P
      refine ⟨QP ++ Qrest, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : (⋃ Q ∈ QP ++ Qrest, Q.chain.W) = (⋃ Q ∈ QP, Q.chain.W) ∪ (⋃ Q ∈ Qrest, Q.chain.W) := by
          ext x; simp [or_and_right, exists_or]
        have h2 : (⋃ R ∈ P :: Ms, R.chain.W) = P.chain.W ∪ ⋃ R ∈ Ms, R.chain.W := by
          ext x; simp
        rw [h1, hPcov, hRcov, h2]
      · rw [List.pairwise_append]
        refine ⟨hPdisjW, hRdisjW, fun Q1 hQ1 Q2 hQ2 => ?_⟩
        have h1 : Q1.chain.W ⊆ P.chain.W := by rw [← hPcov]; intro z hz; exact mem_iUnion₂.mpr ⟨Q1, hQ1, hz⟩
        have h2 : Q2.chain.W ⊆ ⋃ R ∈ Ms, R.chain.W := by rw [← hRcov]; intro z hz; exact mem_iUnion₂.mpr ⟨Q2, hQ2, hz⟩
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases mem_iUnion₂.mp (h2 hx2) with ⟨R, hR, hxR⟩
        exact Set.disjoint_left.mp (hdisjW.1 R hR) (h1 hx1) hxR
      · rw [List.pairwise_append]
        refine ⟨hPdisjIm, hRdisjIm, fun Q1 hQ1 Q2 hQ2 => ?_⟩
        have h1 := hPim Q1 hQ1
        have h2 := hRim Q2 hQ2
        rw [Set.disjoint_left]
        intro y hy1 hy2
        rcases mem_iUnion₂.mp (h2 hy2) with ⟨R, hR, hyR⟩
        exact Set.disjoint_left.mp (hdisjIm.1 R hR) (h1 hy1) hyR
      · intro Q hQ
        have h2 : (⋃ R ∈ P :: Ms, R.Φ '' strip R.chain.m) =
            (P.Φ '' strip P.chain.m) ∪ ⋃ R ∈ Ms, R.Φ '' strip R.chain.m := by
          ext y; simp
        rw [h2]
        rcases List.mem_append.mp hQ with hQ | hQ
        · exact (hPim Q hQ).trans Set.subset_union_left
        · exact (hRim Q hQ).trans Set.subset_union_right
      · intro R hR Q hQ x hxR hxQ
        rcases List.mem_cons.mp hR with rfl | hRMs
        · rcases List.mem_append.mp hQ with hQP | hQR
          · exact hPnest Q hQP x hxQ
          · have hxRest : x ∈ ⋃ R' ∈ Ms, R'.chain.W := by
              rw [← hRcov]; exact mem_iUnion₂.mpr ⟨Q, hQR, hxQ⟩
            rcases mem_iUnion₂.mp hxRest with ⟨R', hR', hxR'⟩
            exact (Set.disjoint_left.mp (hdisjW.1 R' hR') hxR hxR').elim
        · rcases List.mem_append.mp hQ with hQP | hQR
          · have hxP : x ∈ P.chain.W := by rw [← hPcov]; exact mem_iUnion₂.mpr ⟨Q, hQP, hxQ⟩
            exact (Set.disjoint_left.mp (hdisjW.1 R hRMs) hxP hxR).elim
          · exact hRnest R hRMs Q hQR x hxR hxQ
  obtain ⟨Qs, hcov, hdisjW, hdisjIm, _, hnest⟩ := hrec St.pieces St.hdisjW St.hdisjIm
  rw [St.hcover] at hcov
  exact ⟨⟨Qs, hcov, hdisjW, hdisjIm⟩, hnest⟩

private lemma piece_unique {X : Type} {n : ℕ} [MetricSpace X] (St : Stage X n)
    {P Q : PlacedPiece X n} (hP : P ∈ St.pieces) (hQ : Q ∈ St.pieces)
    {x : X} (hxP : x ∈ P.chain.W) (hxQ : x ∈ Q.chain.W) : P = Q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hQ
  by_contra hne
  have hij : i < j ∨ j < i := lt_or_gt_of_ne fun h => hne (by subst h; rfl)
  rcases hij with hlt | hlt
  · exact Set.disjoint_left.mp ((List.pairwise_iff_getElem.mp St.hdisjW) i j hi hj hlt) hxP hxQ
  · exact Set.disjoint_left.mp ((List.pairwise_iff_getElem.mp St.hdisjW) j i hj hi hlt) hxQ hxP

private noncomputable def stagePiece {X : Type} {n : ℕ} [MetricSpace X]
    (St : Stage X n) (x : X) : PlacedPiece X n := by
  classical
  have hex : ∃ P ∈ St.pieces, x ∈ P.chain.W := by
    have : x ∈ ⋃ P ∈ St.pieces, P.chain.W := St.hcover.symm ▸ Set.mem_univ x
    simpa only [mem_iUnion, exists_prop] using this
  exact hex.choose

private lemma stagePiece_mem {X : Type} {n : ℕ} [MetricSpace X] (St : Stage X n) (x : X) :
    stagePiece St x ∈ St.pieces ∧ x ∈ (stagePiece St x).chain.W := by
  classical
  have hex : ∃ P ∈ St.pieces, x ∈ P.chain.W := by
    have : x ∈ ⋃ P ∈ St.pieces, P.chain.W := St.hcover.symm ▸ Set.mem_univ x
    simpa only [mem_iUnion, exists_prop] using this
  exact hex.choose_spec

private lemma stagePiece_eq_of_mem {X : Type} {n : ℕ} [MetricSpace X] (St : Stage X n)
    {P : PlacedPiece X n} (hP : P ∈ St.pieces) {x : X} (hx : x ∈ P.chain.W) :
    stagePiece St x = P :=
  piece_unique St (stagePiece_mem St x).1 hP (stagePiece_mem St x).2 hx

private noncomputable def stageApprox {X : Type} {n : ℕ} [MetricSpace X]
    (St : Stage X n) (x : X) : ℝ × ℝ :=
  let P := stagePiece St x
  P.Φ (chainCoord P.chain x, 0)

private lemma stageApprox_mem_boxAt {X : Type} {n : ℕ} [MetricSpace X]
    (St : Stage X n) (x : X) :
    stageApprox St x ∈ boxAt (stagePiece St x) x :=
  ⟨(chainCoord (stagePiece St x).chain x, 0),
    ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩

private lemma continuous_stageApprox {X : Type} {n : ℕ} [MetricSpace X] (St : Stage X n) :
    Continuous (stageApprox St) := by
  rw [continuous_iff_continuousAt]
  intro x
  let P := stagePiece St x
  have hP := stagePiece_mem St x
  have hcont_on : ContinuousOn (fun y => P.Φ (chainCoord P.chain y, 0)) P.chain.W := by
    refine P.hΦ_cont.comp ((continuousOn_chainCoord P.chain).prodMk continuousOn_const) ?_
    intro y hy
    have hb := chainCoord_bounds P.chain hy
    exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ⟨le_rfl, by norm_num⟩⟩
  have hAt : ContinuousAt (fun y => P.Φ (chainCoord P.chain y, 0)) x :=
    hcont_on.continuousAt (P.chain.hW.isOpen.mem_nhds hP.2)
  refine hAt.congr ?_
  filter_upwards [P.chain.hW.isOpen.mem_nhds hP.2] with y hy
  dsimp only [stageApprox]
  rw [stagePiece_eq_of_mem St hP.1 hy]

-- ============================================================================
-- Main theorem assembly
-- ============================================================================

theorem main_proof :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X],
      (∀ x : X, Nonempty (connectedComponent x ≃ₜ Icc (0 : ℝ) 1)) →
      ∃ f : X → ℝ × ℝ, Topology.IsEmbedding f := by
  classical
  intro X _ _ harcs
  -- Build the nested sequence of stages by Nat.rec
  let seq : (n : ℕ) → Stage X n :=
    Nat.rec (build_stage0 harcs).some (fun _ s => (refine_stage harcs s).choose)
  have hnest_step : ∀ n (P : PlacedPiece X n), P ∈ (seq n).pieces →
      ∀ Q ∈ (seq (n + 1)).pieces, ∀ x ∈ P.chain.W, x ∈ Q.chain.W →
        boxAt Q x ⊆ boxAt P x :=
    fun n => (refine_stage harcs (seq n)).choose_spec
  have hbox_step : ∀ n x, boxAt (stagePiece (seq (n + 1)) x) x ⊆ boxAt (stagePiece (seq n) x) x :=
    fun n x => hnest_step n _ (stagePiece_mem (seq n) x).1 _ (stagePiece_mem (seq (n + 1)) x).1
      x (stagePiece_mem (seq n) x).2 (stagePiece_mem (seq (n + 1)) x).2
  have hbox_mono : ∀ {m n : ℕ}, m ≤ n → ∀ x,
      boxAt (stagePiece (seq n) x) x ⊆ boxAt (stagePiece (seq m) x) x := by
    intro m n hmn x
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact (hbox_step _ x).trans ih
  let F : ℕ → X → ℝ × ℝ := fun n => stageApprox (seq n)
  have hF_bound : ∀ {m n : ℕ}, m ≤ n → ∀ x : X, dist (F m x) (F n x) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m n hmn x
    have hm_in : F m x ∈ boxAt (stagePiece (seq m) x) x := stageApprox_mem_boxAt (seq m) x
    have hn_in : F n x ∈ boxAt (stagePiece (seq m) x) x :=
      hbox_mono hmn x (stageApprox_mem_boxAt (seq n) x)
    exact boxAt_diam (stagePiece (seq m) x) (stagePiece_mem (seq m) x).2 hm_in hn_in
  -- Uniform Cauchy => pointwise limit f is continuous and F n → f uniformly
  have hF_cauchy_pt : ∀ x : X, CauchySeq (fun n => F n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (F m x) (F n x)
        ≤ dist (F m x) (F N x) + dist (F N x) (F n x) := dist_triangle _ _ _
      _ = dist (F N x) (F m x) + dist (F N x) (F n x) := by rw [dist_comm (F m x)]
      _ ≤ 2 * (1 / 2 : ℝ) ^ N + 2 * (1 / 2 : ℝ) ^ N :=
          add_le_add (hF_bound hm x) (hF_bound hn x)
      _ < ε := by linarith
  choose f hf_lim using fun x => cauchySeq_tendsto_of_complete (hF_cauchy_pt x)
  have hf_bound : ∀ n x, dist (F n x) (f x) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n x
    have hlim : Tendsto (fun k => dist (F n x) (F k x)) atTop (𝓝 (dist (F n x) (f x))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp (hf_lim x)
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun k hk => hF_bound hk x⟩)
  have hf_unif : TendstoUniformly F f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [dist_comm]
    linarith [hf_bound n x]
  have hf_cont : Continuous f :=
    hf_unif.continuous ((Filter.Eventually.of_forall fun n => continuous_stageApprox (seq n)).frequently)
  -- f x ∈ boxAt (stagePiece (seq n) x) x for every n, x (since boxAt is compact hence closed)
  have hf_mem_box : ∀ n x, f x ∈ boxAt (stagePiece (seq n) x) x := by
    intro n x
    let P := stagePiece (seq n) x
    have hbox_closed : IsClosed (boxAt P x) := by
      have hcpt : IsCompact (Icc (chainCoord P.chain x - 1 / 2) (chainCoord P.chain x + 1 / 2) ×ˢ Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      have hsub : Icc (chainCoord P.chain x - 1 / 2) (chainCoord P.chain x + 1 / 2) ×ˢ Icc (0 : ℝ) 1 ⊆
          strip P.chain.m := by
        have hb := chainCoord_bounds P.chain (stagePiece_mem (seq n) x).2
        exact Set.prod_mono (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) subset_rfl
      exact (hcpt.image_of_continuousOn (P.hΦ_cont.mono hsub)).isClosed
    exact hbox_closed.mem_of_tendsto (hf_lim x)
      (Filter.eventually_atTop.mpr ⟨n, fun k hk => hbox_mono hk x (stageApprox_mem_boxAt (seq k) x)⟩)
  -- Injectivity of f
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < dist x y / 5)
      (by norm_num : (1 / 2 : ℝ) < 1)
    set Px := stagePiece (seq n) x
    set Py := stagePiece (seq n) y
    have hPx : Px ∈ (seq n).pieces ∧ x ∈ Px.chain.W := stagePiece_mem (seq n) x
    have hPy : Py ∈ (seq n).pieces ∧ y ∈ Py.chain.W := stagePiece_mem (seq n) y
    have hfx : f x ∈ boxAt Px x := hf_mem_box n x
    have hfy : f y ∈ boxAt Py y := hf_mem_box n y
    by_cases hPeq : Px = Py
    · -- Same piece: prove |chainCoord x - chainCoord y| ≥ 2, contradicting injectivity of Px.Φ
      have hfy' : f x ∈ boxAt Px y := hPeq ▸ (hxy ▸ hfy)
      have hyW : y ∈ Px.chain.W := hPeq ▸ hPy.2
      rcases mem_iUnion.mp (Px.chain.hcover hPx.2) with ⟨ix, hix⟩
      rcases mem_iUnion.mp (Px.chain.hcover hyW) with ⟨iy, hiy⟩
      have hdist_idx : 4 ≤ natDist ix.val iy.val := by
        -- If natDist ix.val iy.val ≤ 3, chain-walk gives dist x y < 4 * (1/2)^n < dist x y
        by_contra hlt4
        push Not at hlt4
        have hchain_dist : ∀ (a b : Fin (Px.chain.m + 1)), a.val ≤ b.val →
            ∀ p ∈ Px.chain.U a, ∀ q ∈ Px.chain.U b,
              dist p q ≤ ((b.val - a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
          intro a b hab
          have hstep : ∀ (d : ℕ) (a : ℕ) (ha : a + d < Px.chain.m + 1),
              ∀ p ∈ Px.chain.U ⟨a, by omega⟩, ∀ q ∈ Px.chain.U ⟨a + d, ha⟩,
                dist p q ≤ ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
            intro d
            induction d with
            | zero =>
              intro a ha p hp q hq
              have := Px.hdiam ⟨a, by omega⟩ p hp q hq
              simpa using this.le
            | succ d ih =>
              intro a ha p hp q hq
              obtain ⟨z, hz1, hz2⟩ := Px.chain.hadj (a + d) ha
              have h1 := ih a (by omega) p hp z hz1
              have h2 := Px.hdiam ⟨a + d + 1, ha⟩ z hz2 q hq
              have htri := dist_triangle p z q
              push_cast at h1 ⊢
              linarith
          intro p hp q hq
          have h := hstep (b.val - a.val) a.val (by omega) p hp q (by convert hq using 2; exact Fin.ext (by dsimp; omega))
          exact h
        have hdxy : dist x y ≤ 4 * (1 / 2 : ℝ) ^ n := by
          rcases le_total ix.val iy.val with hle | hle
          · have h1 := hchain_dist ix iy hle x hix y hiy
            have hle3 : iy.val - ix.val ≤ 3 := by rw [natDist_eq_sub_of_le hle] at hlt4; omega
            have hle4 : ((iy.val - ix.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : iy.val - ix.val + 1 ≤ 4)
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            nlinarith
          · have h1 := hchain_dist iy ix hle y hiy x hix
            rw [dist_comm] at h1
            have hle3 : ix.val - iy.val ≤ 3 := by
              rw [natDist_comm, natDist_eq_sub_of_le hle] at hlt4; omega
            have hle4 : ((ix.val - iy.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : ix.val - iy.val + 1 ≤ 4)
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            nlinarith
        linarith
      have hgx := chainCoord_dist_link Px.chain hix
      have hgy := chainCoord_dist_link Px.chain hiy
      have hg_sep : 2 ≤ |chainCoord Px.chain x - chainCoord Px.chain y| := by
        have hidx_r : (4 : ℝ) ≤ |(ix.val : ℝ) - (iy.val : ℝ)| := by
          rcases le_total ix.val iy.val with hle | hle
          · have hsub : 4 ≤ iy.val - ix.val := by rwa [natDist_eq_sub_of_le hle] at hdist_idx
            have : (4 : ℝ) ≤ (iy.val : ℝ) - (ix.val : ℝ) := by
              have : ix.val + 4 ≤ iy.val := by omega
              have : (ix.val : ℝ) + 4 ≤ (iy.val : ℝ) := by exact_mod_cast this
              linarith
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            exact this
          · have hsub : 4 ≤ ix.val - iy.val := by rwa [natDist_comm, natDist_eq_sub_of_le hle] at hdist_idx
            have : (4 : ℝ) ≤ (ix.val : ℝ) - (iy.val : ℝ) := by
              have : iy.val + 4 ≤ ix.val := by omega
              have : (iy.val : ℝ) + 4 ≤ (ix.val : ℝ) := by exact_mod_cast this
              linarith
            rw [abs_of_nonneg (by linarith)]
            exact this
        have htri1 := abs_sub_le ((ix.val : ℝ) + 1 / 2) (chainCoord Px.chain x) ((iy.val : ℝ) + 1 / 2)
        have htri2 := abs_sub_le (chainCoord Px.chain x) (chainCoord Px.chain y) ((iy.val : ℝ) + 1 / 2)
        rw [abs_sub_comm ((ix.val : ℝ) + 1 / 2) (chainCoord Px.chain x)] at htri1
        have heq_idx : ((ix.val : ℝ) + 1 / 2) - ((iy.val : ℝ) + 1 / 2) = (ix.val : ℝ) - (iy.val : ℝ) := by ring
        rw [heq_idx] at htri1
        linarith
      rcases hfx with ⟨px, ⟨hpx1, hpx2⟩, hpxeq⟩
      rcases hfy' with ⟨py, ⟨hpy1, hpy2⟩, hpyeq⟩
      have hpx_strip : px ∈ strip Px.chain.m := by
        have hb := chainCoord_bounds Px.chain hPx.2
        exact ⟨⟨by linarith [hpx1.1], by linarith [hpx1.2]⟩, hpx2⟩
      have hpy_strip : py ∈ strip Px.chain.m := by
        have hb := chainCoord_bounds Px.chain hyW
        exact ⟨⟨by linarith [hpy1.1], by linarith [hpy1.2]⟩, hpy2⟩
      have hpeq : px = py := Px.hΦ_inj hpx_strip hpy_strip (hpxeq.trans hpyeq.symm)
      subst hpeq
      have hle1 : |chainCoord Px.chain x - chainCoord Px.chain y| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hpx1.2, hpy1.1], by linarith [hpx1.1, hpy1.2]⟩
      linarith
    · -- Different pieces: images are disjoint!
      obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hPx.1
      obtain ⟨j, hj, hPj⟩ := List.mem_iff_getElem.mp hPy.1
      have hij : i ≠ j := fun h => hPeq (by subst h; rw [← hPi, ← hPj])
      have hdisj : Disjoint (Px.Φ '' strip Px.chain.m) (Py.Φ '' strip Py.chain.m) := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [← hPi, ← hPj]
          exact (List.pairwise_iff_getElem.mp (seq n).hdisjIm) i j hi hj hlt
        · rw [← hPi, ← hPj]
          exact ((List.pairwise_iff_getElem.mp (seq n).hdisjIm) j i hj hi hlt).symm
      exact Set.disjoint_left.mp hdisj (boxAt_sub_im Px hPx.2 hfx)
        (hxy ▸ boxAt_sub_im Py hPy.2 hfy)
  exact ⟨f, (Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hf_cont, hf_inj, hf_cont.isClosedMap⟩).isEmbedding⟩

end OMA_mo_491662

theorem OMA.solution : type_of% @OMA.S_mo_491662.main := OMA_mo_491662.main_proof

