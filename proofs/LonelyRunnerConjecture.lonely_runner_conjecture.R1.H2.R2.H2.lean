import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2
import Mathlib

namespace LRA

namespace RA

-- Bounded, maximally-sieved 6-runner integer regime (k = 5).
def H1 : Prop :=
  ∀ (w : Fin 5 → ℕ),
    (∀ i : Fin 5, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 5, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ i : Fin 5, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 5 => q ∣ w i)).card ≤ 2) →
    (∃ i j : Fin 5, i.val + 1 = j.val ∧ j.val + 1 < 5 ∧ (5 - 1) * w j < 2 * 5 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 6 2) ^ 4 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 5, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 + 1 : ℕ) : ℝ)

-- Bounded, prime-filtered 7-runner integer regime (k = 6, with 1 or 2 multiples of 7).
def H2 : Prop :=
  ∀ (w : Fin 6 → ℕ),
    (∀ i : Fin 6, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 6, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 7 → ∃ i : Fin 6, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 6 => q ∣ w i)).card ≤ 3) →
    (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 2 →
    (∃ i j : Fin 6, i.val + 1 = j.val ∧ j.val + 1 < 6 ∧ (6 - 1) * w j < 2 * 6 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 7 2) ^ 5 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ)

-- Bounded, prime-sieved 8-runner integer regime (k = 7).
def H3 : Prop :=
  ∀ (w : Fin 7 → ℕ),
    (∀ i : Fin 7, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 4) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 3) →
    (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ (7 - 1) * w j < 2 * 7 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ)

section ReductionProofs

noncomputable section

/- ### Module 1: UnitAddCircle & Small-Runner Base Cases (k = 1, 2, 3) -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

private lemma unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

private lemma unitAddCircle_dist_abs_single (x : ℝ) :
    dist ((|x| : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, unitAddCircle_dist_neg]

private lemma unitAddCircle_dist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    dist (x : UnitAddCircle) 0 = |x| := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hround_zero : round x = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have hint : (1 : ℤ) ≤ |round x| := Int.one_le_abs hne
      exact_mod_cast hint
    have h2 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have h3 : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
      calc
        |(round x : ℝ)| = |((round x : ℝ) - x) + x| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x| := by rw [abs_sub_comm]
    linarith
  rw [hround_zero, Int.cast_zero, sub_zero]

private lemma unitAddCircle_int_cast_eq_zero (z : ℤ) :
    (((z : ℝ) : UnitAddCircle)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma unitAddCircle_dist_ge_of_Icc_zero (x δ : ℝ)
    (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  refine unitAddCircle_dist_ge_of_Icc x δ 0 ?_ ?_
  · simp [h1]
  · simp [h2]

private lemma exists_subinterval_dist_ge (A B δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hLδ : L + 2 * δ ≤ 1) (hBA : 2 * L + 2 * δ ≤ B - A) :
    ∃ C D : ℝ, ∃ m : ℤ,
      A ≤ C ∧ D ≤ B ∧ D - C = L ∧ (m : ℝ) + δ ≤ C ∧ D ≤ (m : ℝ) + 1 - δ := by
  set k : ℤ := ⌊A⌋
  have hk1 : (k : ℝ) ≤ A := Int.floor_le A
  have hk2 : A < (k : ℝ) + 1 := Int.lt_floor_add_one A
  rcases le_or_gt A ((k : ℝ) + δ) with hA1 | hA1
  · refine ⟨(k : ℝ) + δ, (k : ℝ) + δ + L, k, hA1, ?_, by ring, le_rfl, ?_⟩
    · linarith
    · linarith
  · rcases le_or_gt (A + L) ((k : ℝ) + 1 - δ) with hA2 | hA2
    · refine ⟨A, A + L, k, le_rfl, ?_, by ring, hA1.le, hA2⟩
      linarith
    · refine ⟨(k : ℝ) + 1 + δ, (k : ℝ) + 1 + δ + L, k + 1, ?_, ?_, by ring, ?_, ?_⟩
      · linarith
      · linarith
      · push_cast; linarith
      · push_cast; linarith

private lemma lrc_pos_one (v : Fin 1 → ℝ) (hv : ∀ i : Fin 1, 0 < v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 1, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  refine ⟨1 / (2 * v 0), by positivity, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : 1 / (2 * v 0) * v 0 = (1 : ℝ) / 2 := by field_simp [ne_of_gt hv0]
  rw [hmul]
  have hcast : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  exact unitAddCircle_dist_ge_of_Icc_zero (1 / 2) (1 / 2) (by norm_num) (by norm_num)

private lemma lrc_pos_two (v : Fin 2 → ℝ) (hv : ∀ i : Fin 2, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 2, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((2 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv01 : v 0 < v 1 := hmono (by decide)
  have hcast : (1 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [hcast]
  rcases lt_or_ge (v 1) (2 * v 0) with hlt | hge
  · refine ⟨1 / (3 * v 0), by positivity, fun i => ?_⟩
    fin_cases i
    · change dist ((1 / (3 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have hmul : 1 / (3 * v 0) * v 0 = (1 : ℝ) / 3 := by field_simp [ne_of_gt hv0]
      rw [hmul]
      exact unitAddCircle_dist_ge_of_Icc_zero (1 / 3) (1 / 3) (by norm_num) (by norm_num)
    · change dist ((1 / (3 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h_eq : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := one_div_mul_eq_div (3 * v 0) (v 1)
      rw [h_eq]
      have hlo : (1 : ℝ) / 3 ≤ v 1 / (3 * v 0) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hhi : v 1 / (3 * v 0) ≤ 1 - 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
  · have hlen : 2 * (0 : ℝ) + 2 * (1 / 3 : ℝ) ≤
        (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) := by
      have hsub : (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) = v 1 / (3 * v 0) := by ring
      rw [hsub, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨C, D, m, hAC, hDB, hDC, hm1, hm2⟩ :=
      exists_subinterval_dist_ge (v 1 / (3 * v 0)) ((2 * v 1) / (3 * v 0)) (1 / 3) 0
        (by norm_num) le_rfl (by norm_num) hlen
    have hCD : C = D := by linarith
    refine ⟨C / v 1, le_div_iff₀ hv1 |>.mpr (by linarith [show (0 : ℝ) ≤ v 1 / (3 * v 0) by positivity]), fun i => ?_⟩
    fin_cases i
    · change dist ((C / v 1 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h1 : v 1 ≤ C * (3 * v 0) := (div_le_iff₀ (by positivity)).mp hAC
      have h2 : C * (3 * v 0) ≤ 2 * v 1 := (le_div_iff₀ (by positivity)).mp (hCD.symm ▸ hDB)
      rw [div_mul_eq_mul_div C (v 1) (v 0)]
      have hlo : (1 : ℝ) / 3 ≤ (C * v 0) / v 1 := by rw [le_div_iff₀ hv1]; linarith
      have hhi : (C * v 0) / v 1 ≤ 1 - 1 / 3 := by rw [div_le_iff₀ hv1]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
    · change dist ((C / v 1 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      rw [div_mul_cancel₀ C (ne_of_gt hv1)]
      exact unitAddCircle_dist_ge_of_Icc C (1 / 3) m hm1 (hCD ▸ hm2)

private lemma lrc_lacunary (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℝ)
    (hv_pos : ∀ i : Fin k, 0 < v i) (hv_mono : StrictMono v)
    (hlac : ∀ i j : Fin k, i.val + 1 = j.val → j.val + 1 < k →
      ((k : ℝ) - 1) * v j ≥ 2 * (k : ℝ) * v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  let L : ℝ := ((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hL_nonneg : 0 ≤ L := by
    refine div_nonneg ?_ hk_pos.le
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hLδ_sum : L + 2 * δ ≤ 1 := by
    have heq : L + 2 * δ = 1 := by dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
    exact heq.le
  have h_nested : ∀ (j : ℕ) (hj : j + 1 < k),
      ∃ a b : ℝ, 0 ≤ a ∧
        b - a = L / v ⟨j, by omega⟩ ∧
        ∀ (m : Fin k), m.val ≤ j → ∀ t : ℝ, a ≤ t → t ≤ b →
          dist ((t * v m : ℝ) : UnitAddCircle) 0 ≥ δ := by
    intro j
    induction j with
    | zero =>
      intro hj
      let i0 : Fin k := ⟨0, by omega⟩
      have hv0 : 0 < v i0 := hv_pos i0
      refine ⟨δ / v i0, (1 - δ) / v i0, by positivity, ?_, ?_⟩
      · have h1 : (1 - δ) / v i0 - δ / v i0 = (1 - 2 * δ) / v i0 := by ring
        rw [h1]; congr 1; dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
      · intro m hm t hta htb
        have hm_eq : m = i0 := Fin.ext (by dsimp [i0]; omega)
        rw [hm_eq]
        have hlo : δ ≤ t * v i0 := by have := (div_le_iff₀ hv0).mp hta; linarith
        have hhi : t * v i0 ≤ 1 - δ := by have := (le_div_iff₀ hv0).mp htb; linarith
        exact unitAddCircle_dist_ge_of_Icc_zero (t * v i0) δ hlo hhi
    | succ j ih =>
      intro hj_succ
      obtain ⟨a, b, ha0, hba, h_safe⟩ := ih (by omega)
      let ij : Fin k := ⟨j, by omega⟩
      let ij1 : Fin k := ⟨j + 1, by omega⟩
      have hvj : 0 < v ij := hv_pos ij
      have hvj1 : 0 < v ij1 := hv_pos ij1
      have hlac_step : ((k : ℝ) - 1) * v ij1 ≥ 2 * (k : ℝ) * v ij := hlac ij ij1 rfl hj_succ
      have hBA : 2 * L + 2 * δ ≤ v ij1 * b - v ij1 * a := by
        have h1 : v ij1 * b - v ij1 * a = v ij1 * (L / v ij) := by rw [← mul_sub, hba]
        have h2 : 2 * L + 2 * δ = (2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
        have h3 : v ij1 * (L / v ij) = (((k : ℝ) - 1) * v ij1) / (((k + 1 : ℕ) : ℝ) * v ij) := by
          dsimp [L]; ring
        rw [h1, h2, h3, div_le_div_iff₀ hk_pos (by positivity)]
        nlinarith
      obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
        exists_subinterval_dist_ge (v ij1 * a) (v ij1 * b) δ L hδ_nonneg hL_nonneg hLδ_sum hBA
      have ha_le : a ≤ C / v ij1 := (le_div_iff₀ hvj1).mpr (by linarith)
      have hb_le : D / v ij1 ≤ b := (div_le_iff₀ hvj1).mpr (by linarith)
      refine ⟨C / v ij1, D / v ij1, le_trans ha0 ha_le, ?_, ?_⟩
      · rw [← sub_div, hDC]
      · intro m hm t hta htb
        rcases Nat.of_le_succ hm with hm_le | hm_eq
        · exact h_safe m hm_le t (le_trans ha_le hta) (le_trans htb hb_le)
        · have hm_fin : m = ij1 := Fin.ext hm_eq
          rw [hm_fin]
          have hCt : C ≤ t * v ij1 := (div_le_iff₀ hvj1).mp hta
          have htD : t * v ij1 ≤ D := (le_div_iff₀ hvj1).mp htb
          exact unitAddCircle_dist_ge_of_Icc (t * v ij1) δ z (le_trans hz1 hCt) (le_trans htD hz2)
  obtain ⟨a, b, ha0, hba, h_safe⟩ := h_nested (k - 2) (by omega)
  let iprev : Fin k := ⟨k - 2, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  have hv_prev : 0 < v iprev := hv_pos iprev
  have hv_last : 0 < v ilast := hv_pos ilast
  have hv_lt : v iprev < v ilast := hv_mono (by rw [Fin.lt_def]; dsimp [iprev, ilast]; omega)
  have h2δ_le_1 : 0 + 2 * δ ≤ 1 := by linarith
  have hBA_last : 2 * (0 : ℝ) + 2 * δ ≤ v ilast * b - v ilast * a := by
    have h1 : v ilast * b - v ilast * a = (v ilast / v iprev) * L := by rw [← mul_sub, hba]; ring
    have h_ratio : 1 ≤ v ilast / v iprev := (one_le_div hv_prev).mpr hv_lt.le
    have hL_le : 1 * L ≤ (v ilast / v iprev) * L := mul_le_mul_of_nonneg_right h_ratio hL_nonneg
    have h2δ_le_L : 2 * δ ≤ L := by
      dsimp [δ, L]; rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
    exists_subinterval_dist_ge (v ilast * a) (v ilast * b) δ 0 hδ_nonneg le_rfl h2δ_le_1 hBA_last
  have hCD : C = D := by linarith
  have ha_t : a ≤ C / v ilast := (le_div_iff₀ hv_last).mpr (by linarith)
  have ht_b : C / v ilast ≤ b := (div_le_iff₀ hv_last).mpr (by linarith)
  refine ⟨C / v ilast, le_trans ha0 ha_t, fun m => ?_⟩
  rcases le_or_gt m.val (k - 2) with hm_le | hm_gt
  · exact h_safe m hm_le (C / v ilast) ha_t ht_b
  · have hm_eq : m = ilast := Fin.ext (by dsimp [ilast]; omega)
    rw [hm_eq, div_mul_cancel₀ C (ne_of_gt hv_last)]
    exact unitAddCircle_dist_ge_of_Icc C δ z hz1 (hCD ▸ hz2)

private lemma lrc_pos_three (v : Fin 3 → ℝ) (hv : ∀ i : Fin 3, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 3, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((3 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv2 : 0 < v 2 := hv 2
  have h01 : v 0 < v 1 := hmono (by decide)
  have h12 : v 1 < v 2 := hmono (by decide)
  rcases le_or_gt (3 * v 0) (v 1) with hlac01 | hlt3
  · refine lrc_lacunary 3 (by omega) v hv hmono ?_
    intro i j hij hj_lt
    have hi0 : i = 0 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    rw [hi0, hj1]
    push_cast
    linarith
  · have hcast : (1 : ℝ) / ((3 + 1 : ℕ) : ℝ) = 1 / 4 := by norm_num
    rw [hcast]
    rcases le_or_gt (7 * v 0) (3 * v 1) with hge7 | hlt7
    · have hlen : 2 * (0 : ℝ) + 2 * (1 / 4 : ℝ) ≤
          v 2 * (7 / (4 * v 1)) - v 2 * (5 / (4 * v 1)) := by
        have hsub : v 2 * (7 / (4 * v 1)) - v 2 * (5 / (4 * v 1)) = v 2 / (2 * v 1) := by ring
        rw [hsub, le_div_iff₀ (by positivity)]
        linarith
      obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
        exists_subinterval_dist_ge (v 2 * (5 / (4 * v 1))) (v 2 * (7 / (4 * v 1))) (1 / 4) 0
          (by norm_num) le_rfl (by norm_num) hlen
      have hCD : C = D := by linarith
      have ha_t : 5 / (4 * v 1) ≤ C / v 2 := (le_div_iff₀ hv2).mpr (by linarith)
      have ht_b : C / v 2 ≤ 7 / (4 * v 1) := (div_le_iff₀ hv2).mpr (by linarith)
      refine ⟨C / v 2, le_trans (by positivity) ha_t, fun i => ?_⟩
      fin_cases i
      · change dist ((C / v 2 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 0 := by
          have h1 : 5 * v 0 / (4 * v 1) ≤ C / v 2 * v 0 := by
            have := mul_le_mul_of_nonneg_right ha_t hv0.le
            linarith [show 5 / (4 * v 1) * v 0 = 5 * v 0 / (4 * v 1) by ring]
          have h2 : (1 : ℝ) / 4 ≤ 5 * v 0 / (4 * v 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          exact le_trans h2 h1
        have hhi : C / v 2 * v 0 ≤ 1 - 1 / 4 := by
          have h1 : C / v 2 * v 0 ≤ 7 * v 0 / (4 * v 1) := by
            have := mul_le_mul_of_nonneg_right ht_b hv0.le
            linarith [show 7 / (4 * v 1) * v 0 = 7 * v 0 / (4 * v 1) by ring]
          have h2 : 7 * v 0 / (4 * v 1) ≤ 1 - 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact le_trans h1 h2
        exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
      · change dist ((C / v 2 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        have hlo : ((1 : ℤ) : ℝ) + 1 / 4 ≤ C / v 2 * v 1 := by
          have := (div_le_iff₀ (by positivity)).mp ha_t
          push_cast; linarith
        have hhi : C / v 2 * v 1 ≤ ((1 : ℤ) : ℝ) + 1 - 1 / 4 := by
          have := (le_div_iff₀ (by positivity)).mp ht_b
          push_cast; linarith
        exact unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 hlo hhi
      · change dist ((C / v 2 * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        rw [div_mul_cancel₀ C (ne_of_gt hv2)]
        exact unitAddCircle_dist_ge_of_Icc C (1 / 4) z hz1 (hCD ▸ hz2)
    · rcases le_or_gt (v 2) (3 * v 0) with hle3 | hgt3
      · refine ⟨1 / (4 * v 0), by positivity, fun i => ?_⟩
        fin_cases i
        · change dist ((1 / (4 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          have hmul : 1 / (4 * v 0) * v 0 = (1 : ℝ) / 4 := by field_simp [ne_of_gt hv0]
          rw [hmul]
          exact unitAddCircle_dist_ge_of_Icc_zero (1 / 4) (1 / 4) (by norm_num) (by norm_num)
        · change dist ((1 / (4 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          rw [one_div_mul_eq_div]
          exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
            ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
            ((div_le_iff₀ (by positivity)).mpr (by linarith))
        · change dist ((1 / (4 * v 0) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          rw [one_div_mul_eq_div]
          exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
            ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
            ((div_le_iff₀ (by positivity)).mpr (by linarith))
      · rcases le_or_gt (2 * v 0 * v 1) (v 2 * (3 * v 0 - v 1)) with hI1_long | hI1_short
        · have hlen : 2 * (0 : ℝ) + 2 * (1 / 4 : ℝ) ≤
              v 2 * (3 / (4 * v 1)) - v 2 * (1 / (4 * v 0)) := by
            have hsub : v 2 * (3 / (4 * v 1)) - v 2 * (1 / (4 * v 0)) =
                v 2 * (3 * v 0 - v 1) / (4 * v 0 * v 1) := by
              field_simp [ne_of_gt hv0, ne_of_gt hv1]
            rw [hsub, le_div_iff₀ (by positivity)]
            linarith
          obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
            exists_subinterval_dist_ge (v 2 * (1 / (4 * v 0))) (v 2 * (3 / (4 * v 1))) (1 / 4) 0
              (by norm_num) le_rfl (by norm_num) hlen
          have hCD : C = D := by linarith
          have ha_t : 1 / (4 * v 0) ≤ C / v 2 := (le_div_iff₀ hv2).mpr (by linarith)
          have ht_b : C / v 2 ≤ 3 / (4 * v 1) := (div_le_iff₀ hv2).mpr (by linarith)
          refine ⟨C / v 2, le_trans (by positivity) ha_t, fun i => ?_⟩
          fin_cases i
          · change dist ((C / v 2 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 0 := by
              have := (div_le_iff₀ (by positivity)).mp ha_t; linarith
            have hhi : C / v 2 * v 0 ≤ 1 - 1 / 4 := by
              have h1 := mul_le_mul_of_nonneg_right ht_b hv0.le
              have h2 : 3 / (4 * v 1) * v 0 ≤ 3 / 4 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              linarith
            exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
          · change dist ((C / v 2 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 1 := by
              have h1 := mul_le_mul_of_nonneg_right ha_t hv1.le
              have h2 : (1 : ℝ) / 4 ≤ 1 / (4 * v 0) * v 1 := by
                rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
                linarith
              exact le_trans h2 h1
            have hhi : C / v 2 * v 1 ≤ 1 - 1 / 4 := by
              have := (le_div_iff₀ (by positivity)).mp ht_b; linarith
            exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
          · change dist ((C / v 2 * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            rw [div_mul_cancel₀ C (ne_of_gt hv2)]
            exact unitAddCircle_dist_ge_of_Icc C (1 / 4) z hz1 (hCD ▸ hz2)
        · rcases le_or_gt (5 * v 1) (3 * v 2) with hge5 | hlt5
          · rcases le_or_gt (3 * v 2) (7 * v 1) with hle7' | hgt7'
            · refine ⟨3 / (4 * v 1), by positivity, fun i => ?_⟩
              fin_cases i
              · change dist ((3 / (4 * v 1) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                  ((div_le_iff₀ (by positivity)).mpr (by linarith))
              · change dist ((3 / (4 * v 1) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                have hmul : 3 / (4 * v 1) * v 1 = (3 : ℝ) / 4 := by field_simp [ne_of_gt hv1]
                rw [hmul]
                exact unitAddCircle_dist_ge_of_Icc_zero (3 / 4) (1 / 4) (by norm_num) (by norm_num)
              · change dist ((3 / (4 * v 1) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 ?_ ?_
                · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
                · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
            · have hv2_lt7 : v 2 < 7 * v 0 := by nlinarith
              refine ⟨7 / (4 * v 2), by positivity, fun i => ?_⟩
              fin_cases i
              · change dist ((7 / (4 * v 2) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                  ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
              · change dist ((7 / (4 * v 2) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith))
                  ((div_le_iff₀ (by positivity)).mpr (by linarith))
              · change dist ((7 / (4 * v 2) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                have hmul : 7 / (4 * v 2) * v 2 = (7 : ℝ) / 4 := by field_simp [ne_of_gt hv2]
                rw [hmul]
                exact unitAddCircle_dist_ge_of_Icc (7 / 4) (1 / 4) 1
                  (by push_cast; norm_num) (by push_cast; norm_num)
          · refine ⟨9 / (4 * v 2), by positivity, fun i => ?_⟩
            fin_cases i
            · change dist ((9 / (4 * v 2) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              rw [div_mul_eq_mul_div]
              exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                ((div_le_iff₀ (by positivity)).mpr (by linarith))
            · change dist ((9 / (4 * v 2) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              rw [div_mul_eq_mul_div]
              refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 ?_ ?_
              · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
              · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
            · change dist ((9 / (4 * v 2) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              have hmul : 9 / (4 * v 2) * v 2 = (9 : ℝ) / 4 := by field_simp [ne_of_gt hv2]
              rw [hmul]
              exact unitAddCircle_dist_ge_of_Icc (9 / 4) (1 / 4) 2
                (by push_cast; norm_num) (by push_cast; norm_num)

private lemma lrc_lacunary_nat (m : ℕ) (hm3 : 3 ≤ m) (u : Fin m → ℕ)
    (hu_pos : ∀ i : Fin m, 0 < u i) (hu_mono : StrictMono u)
    (h_not_nonlac : ¬ ∃ i j : Fin m, i.val + 1 = j.val ∧ j.val + 1 < m ∧
      (m - 1) * u j < 2 * m * u i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  refine lrc_lacunary m hm3 (fun i => (u i : ℝ))
    (fun i => Nat.cast_pos.mpr (hu_pos i))
    (fun i j hij => Nat.cast_lt.mpr (hu_mono hij)) ?_
  intro i j hij hj_lt
  have h_ge : 2 * m * u i ≤ (m - 1) * u j := by
    by_contra hlt; exact h_not_nonlac ⟨i, j, hij, hj_lt, Nat.lt_of_not_le hlt⟩
  have h_cast : ((2 * m * u i : ℕ) : ℝ) ≤ (((m - 1) * u j : ℕ) : ℝ) := by exact_mod_cast h_ge
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  push_cast at h_cast; rw [hm_sub] at h_cast; exact h_cast

private lemma lrc_nat_gcd_reduction (m : ℕ) (hm : 1 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (h_prim : ∀ (w' : Fin m → ℕ), (∀ i : Fin m, 0 < w' i) → StrictMono w' →
      Finset.univ.gcd w' = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w' i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  let g : ℕ := Finset.univ.gcd w
  have i0_mem : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hg_ne : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos ⟨0, by omega⟩) ((Finset.gcd_eq_zero_iff.mp hg0) _ i0_mem)
  let w' : Fin m → ℕ := fun i => w i / g
  have hw_mul : ∀ i : Fin m, g * w' i = w i :=
    fun i => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw'_pos : ∀ i : Fin m, 0 < w' i := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with hw'0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos i) (by rw [← hw_mul i, hw'0, mul_zero])
    · exact hpos
  have hw'_mono : StrictMono w' := fun i j hij =>
    lt_of_mul_lt_mul_left' (by rw [hw_mul i, hw_mul j]; exact hw_mono hij)
  have hw'_gcd : Finset.univ.gcd w' = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * Finset.univ.gcd w' ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun i hi => ?_
      rw [← hw_mul i]; exact mul_dvd_mul_left g (Finset.gcd_dvd hi)
    exact (mul_dvd_mul_iff_left hg_ne).mp hdvd_g
  obtain ⟨t', ht'0, ht'⟩ := h_prim w' hw'_pos hw'_mono hw'_gcd
  refine ⟨t' / (g : ℝ), by positivity, fun i => ?_⟩
  have hwi_cast : (w i : ℝ) = (g : ℝ) * (w' i : ℝ) := by exact_mod_cast (hw_mul i).symm
  have h_scale : t' / (g : ℝ) * (w i : ℝ) = t' * (w' i : ℝ) := by
    rw [hwi_cast]; field_simp [Nat.cast_ne_zero.mpr hg_ne]
  rw [h_scale]; exact ht' i

private lemma lrc_nat_one_exception_sieve (m : ℕ) (hm3 : 3 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (hw_gcd : Finset.univ.gcd w = 1)
    (i₀ : Fin m) (h_sub_gcd : (Finset.univ.erase i₀).gcd w ≠ 1)
    (h_prev : ∀ (u : Fin (m - 1) → ℕ), (∀ l : Fin (m - 1), 0 < u l) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ l : Fin (m - 1), dist ((t * (u l : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m - 1 + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  let U : Finset (Fin m) := Finset.univ.erase i₀
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  let g : ℕ := U.gcd w
  have hj_ex : ∃ j : Fin m, j ∈ U := by
    rcases eq_or_ne i₀.val 0 with hi0 | hi0
    · have hne1 : (⟨1, by omega⟩ : Fin m) ≠ i₀ := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩
    · have hne0 : (⟨0, by omega⟩ : Fin m) ≠ i₀ := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩⟩
  obtain ⟨j_wit, hj_wit⟩ := hj_ex
  have hg_ne0 : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos j_wit) ((Finset.gcd_eq_zero_iff.mp hg0) j_wit hj_wit)
  let p : ℕ := g.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime h_sub_gcd
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_dvd_U : ∀ i ∈ U, p ∣ w i :=
    fun i hi => dvd_trans (Nat.minFac_dvd g) (Finset.gcd_dvd hi)
  have hp_ndvd_0 : ¬ p ∣ w i₀ := by
    intro hdvd0
    have hdvd_all : p ∣ Finset.univ.gcd w := by
      refine Finset.dvd_gcd fun i _ => ?_
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hdvd0
      · exact hp_dvd_U i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    rw [hw_gcd] at hdvd_all
    have hp1 : p ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd_all
    omega
  have hcop : Nat.Coprime (w i₀) p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_0).symm
  let emb := U.orderEmbOfFin hU_card
  let u : Fin (m - 1) → ℕ := fun l => w (emb l) / p
  have hu_mul : ∀ l : Fin (m - 1), p * u l = w (emb l) :=
    fun l => Nat.mul_div_cancel' (hp_dvd_U (emb l) (Finset.orderEmbOfFin_mem U hU_card l))
  have hu_pos : ∀ l : Fin (m - 1), 0 < u l := by
    intro l
    rcases Nat.eq_zero_or_pos (u l) with hu0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos (emb l)) (by rw [← hu_mul l, hu0, mul_zero])
    · exact hpos
  have hu_mono : StrictMono u := fun l₁ l₂ hlt =>
    lt_of_mul_lt_mul_left' (by rw [hu_mul l₁, hu_mul l₂]; exact hw_mono (emb.strictMono hlt))
  obtain ⟨t', ht'0, ht'_lonely⟩ := h_prev u hu_pos hu_mono
  let α : ℝ := t' * (w i₀ : ℝ) / (p : ℝ)
  let fr : ℝ := Int.fract α
  have hfr0 : 0 ≤ fr := Int.fract_nonneg α
  have hfr1 : fr < 1 := Int.fract_lt_one α
  have hex_res : ∃ (r : ℕ) (z : ℤ), r < p ∧
      (z : ℝ) + 1 / 4 ≤ fr + (r : ℝ) / (p : ℝ) ∧
      fr + (r : ℝ) / (p : ℝ) ≤ (z : ℝ) + 1 - 1 / 4 := by
    rcases lt_or_ge fr (1 / 4) with hlt14 | hge14
    · refine ⟨p / 2, 0, Nat.div_lt_self hp_prime.pos one_lt_two, ?_, ?_⟩
      · have h1 : p ≤ 4 * (p / 2) := by omega
        have h1_cast : (p : ℝ) ≤ 4 * ((p / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h1r : (1 : ℝ) / 4 ≤ ((p / 2 : ℕ) : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hp_pos_r]; linarith
        push_cast; linarith
      · have h2 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
        have h2_cast : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
        have h2r : ((p / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hp_pos_r (by norm_num)]; linarith
        push_cast; linarith
    · rcases le_or_gt fr (3 / 4) with hle34 | hgt34
      · refine ⟨0, 0, hp_prime.pos, ?_, ?_⟩
        · simp only [Nat.cast_zero, Int.cast_zero, zero_div, add_zero, zero_add]; linarith
        · simp only [Nat.cast_zero, Int.cast_zero, zero_div, add_zero, zero_add]; linarith
      · refine ⟨(p + 1) / 2, 1, by omega, ?_, ?_⟩
        · have h1 : p ≤ 2 * ((p + 1) / 2) := by omega
        --
          have h1_cast : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
          have h1r : (1 : ℝ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hp_pos_r]; linarith
          push_cast; linarith
        · have h2 : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
          have h2_cast : 4 * (((p + 1) / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast h2
          have h2r : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 3 / 4 := by
            rw [div_le_div_iff₀ hp_pos_r (by norm_num)]; linarith
          push_cast; linarith
  obtain ⟨r, z, hr_lt, hres_lo, hres_hi⟩ := hex_res
  let mulMod : Fin p → Fin p := fun s => ⟨(s.val * w i₀) % p, Nat.mod_lt _ hp_prime.pos⟩
  have h_inj : Function.Injective mulMod := by
    intro s₁ s₂ heq
    have hmod_eq : (s₁.val * w i₀) % p = (s₂.val * w i₀) % p := congr_arg Fin.val heq
    by_contra hne
    have hval_ne : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hdvd_sub : p ∣ (s₂.val - s₁.val) * w i₀ := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hlt.le)).mp hmod_eq
      have hdvd_diff : p ∣ s₂.val - s₁.val := hcop.symm.dvd_of_dvd_mul_right hdvd_sub
      have hle_p : p ≤ s₂.val - s₁.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_sub : p ∣ (s₁.val - s₂.val) * w i₀ := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hgt.le)).mp hmod_eq.symm
      have hdvd_diff : p ∣ s₁.val - s₂.val := hcop.symm.dvd_of_dvd_mul_right hdvd_sub
      have hle_p : p ≤ s₁.val - s₂.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have h_surj : Function.Surjective mulMod :=
    (Fintype.bijective_iff_injective_and_card mulMod).mpr ⟨h_inj, rfl⟩ |>.2
  obtain ⟨s, hs_eq⟩ := h_surj ⟨r, hr_lt⟩
  have hs_mod : (s.val * w i₀) % p = r := congr_arg Fin.val hs_eq
  let q_s : ℕ := (s.val * w i₀) / p
  have hs_div : p * q_s + r = s.val * w i₀ := by rw [← hs_mod]; exact Nat.div_add_mod _ _
  refine ⟨(t' + (s.val : ℝ)) / (p : ℝ), by positivity, fun i => ?_⟩
  rcases eq_or_ne i i₀ with hi_eq | hne
  · rw [hi_eq]
    have h_expand : (t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ) =
        ((⌊α⌋ + (q_s : ℤ) + z : ℤ) : ℝ) - (z : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by
      have hs_cast : (s.val : ℝ) * (w i₀ : ℝ) = (p : ℝ) * (q_s : ℝ) + (r : ℝ) := by
        exact_mod_cast hs_div.symm
      have hα_split : (⌊α⌋ : ℝ) + fr = α := Int.floor_add_fract α
      calc (t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ)
          = α + ((s.val : ℝ) * (w i₀ : ℝ)) / (p : ℝ) := by dsimp [α]; ring
        _ = ((⌊α⌋ : ℝ) + fr) + ((p : ℝ) * (q_s : ℝ) + (r : ℝ)) / (p : ℝ) := by rw [hα_split, hs_cast]
        _ = (⌊α⌋ : ℝ) + (q_s : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by field_simp [ne_of_gt hp_pos_r]; ring
        _ = ((⌊α⌋ + (q_s : ℤ) + z : ℤ) : ℝ) - (z : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by push_cast; ring
    have hdist_14 : dist (((t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 4 := by
      refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) (⌊α⌋ + (q_s : ℤ) + z) ?_ ?_
      · rw [h_expand]; linarith
      · rw [h_expand]; linarith
    have hm4 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ m + 1))
    exact le_trans hm4 hdist_14
  · have hi_U : i ∈ (U : Set (Fin m)) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    have hrange : Set.range emb = (U : Set (Fin m)) := Finset.range_orderEmbOfFin U hU_card
    obtain ⟨l, hl⟩ : ∃ l : Fin (m - 1), emb l = i := by rwa [← hrange] at hi_U
    have hw_eq : (w i : ℝ) = (p : ℝ) * (u l : ℝ) := by
      rw [← hl]; exact_mod_cast (hu_mul l).symm
    have h_mul : (t' + (s.val : ℝ)) / (p : ℝ) * (w i : ℝ) =
        t' * (u l : ℝ) + (((s.val * u l : ℕ) : ℤ) : ℝ) := by
      rw [hw_eq]; push_cast; field_simp [ne_of_gt hp_pos_r]
    have h_coe : (((t' + (s.val : ℝ)) / (p : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) =
        ((t' * (u l : ℝ) : ℝ) : UnitAddCircle) := by
      rw [h_mul, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
    rw [h_coe]
    have hstep := ht'_lonely l
    have hm_sub : m - 1 + 1 = m := by omega
    rw [hm_sub] at hstep
    have hfrac : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.le_succ m))
    exact le_trans hfrac hstep

/- ### Module 2: Small-Divisor Sieve, Prime Filtering & Unconditional 5-Runner Theorem (k = 4) -/

private lemma unitAddCircle_dist_ge_of_mod_Icc {N p : ℕ} (hN : 0 < N) (hp : 2 ≤ p)
    (lam w : ℕ) (hlo : N ≤ p * ((lam * w) % N)) (hhi : p * ((lam * w) % N) ≤ (p - 1) * N) :
    dist (((((lam : ℝ) / (N : ℝ)) * (w : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let q_nat : ℕ := (lam * w) / N
  let r_nat : ℕ := (lam * w) % N
  have hdiv : N * q_nat + r_nat = lam * w := Nat.div_add_mod (lam * w) N
  have hdiv_real : (N : ℝ) * (q_nat : ℝ) + (r_nat : ℝ) = (lam : ℝ) * (w : ℝ) := by
    exact_mod_cast hdiv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hx_eq : ((lam : ℝ) / (N : ℝ)) * (w : ℝ) = ((q_nat : ℤ) : ℝ) + (r_nat : ℝ) / (N : ℝ) := by
    push_cast
    field_simp [ne_of_gt hN_pos]
    linarith
  have hlo_real : (N : ℝ) ≤ (p : ℝ) * (r_nat : ℝ) := by exact_mod_cast hlo
  have hhi_real : (p : ℝ) * (r_nat : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hhi
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp1] at hhi_real
  refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) (q_nat : ℤ) ?_ ?_
  · rw [hx_eq]
    have h1 : 1 / (p : ℝ) ≤ (r_nat : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hN_pos]
      linarith
    linarith
  · rw [hx_eq]
    have h2 : (r_nat : ℝ) / (N : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [hsub, div_le_div_iff₀ hN_pos hp_pos]
      linarith
    linarith

private lemma lrc_small_divisor_sieve {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k + 1)
    (w : Fin k → ℕ) (hnot_dvd : ∀ i : Fin k, ¬ (j ∣ w i)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  refine ⟨1 / (j : ℝ), by positivity, fun i => ?_⟩
  have hmod_ne : (1 * w i) % j ≠ 0 := by
    rw [one_mul]
    intro h0
    exact hnot_dvd i (Nat.dvd_of_mod_eq_zero h0)
  have hmod_ge : 1 ≤ (1 * w i) % j := Nat.one_le_iff_ne_zero.mpr hmod_ne
  have hmod_lt : (1 * w i) % j < j := Nat.mod_lt _ (by omega)
  have hmod_le : (1 * w i) % j ≤ j - 1 := by omega
  have hdist_j : dist ((((1 : ℝ) / (j : ℝ)) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (j : ℝ) := by
    simpa [Nat.cast_one] using
      unitAddCircle_dist_ge_of_mod_Icc (N := j) (p := j) (by omega) hj2 1 (w i)
        (by nlinarith) (by nlinarith)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hjk_real : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hjk
  exact le_trans (one_div_le_one_div_of_le hj_pos hjk_real) hdist_j

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e u : ℕ, 0 < u ∧ ¬ (p ∣ u) ∧ n = p ^ e * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by nlinarith
      obtain ⟨e, u, hu_pos, hnot, hmu⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, u, hu_pos, hnot, ?_⟩
      rw [hm, hmu, pow_succ]
      ring
    · exact ⟨0, n, hn, hdvd, by simp⟩

private lemma div_pow_mod_pow_succ {p m : ℕ} (hp : 2 ≤ p) (a s : ℕ) (hs : s < p ^ m) :
    ((a * p ^ m + s) % p ^ (m + 1)) / p ^ m = a % p := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have ha_eq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : (a % p) * p ^ m + s < p ^ (m + 1) := by
    have hap : a % p ≤ p - 1 := by
      have := Nat.mod_lt a (by omega : 0 < p)
      omega
    calc
      (a % p) * p ^ m + s ≤ (p - 1) * p ^ m + s :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hap) s
      _ < (p - 1) * p ^ m + p ^ m := Nat.add_lt_add_left hs _
      _ = p ^ (m + 1) := by
        rw [pow_succ']
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
  have hrew : a * p ^ m + s = ((a % p) * p ^ m + s) + p ^ (m + 1) * (a / p) := by
    conv_lhs => rw [ha_eq]
    rw [pow_succ']
    ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hs, zero_add]

private lemma add_mul_mod_inj {p : ℕ} (hp : Nat.Prime p) {q₀ b : ℕ} (hb : ¬ (p ∣ b)) :
    Function.Injective (fun x : Fin p => (q₀ + x.val * b) % p) := by
  intro x₁ x₂ heq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hb
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hle : q₀ + x₁.val * b ≤ q₀ + x₂.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hlt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₂.val * b) - (q₀ + x₁.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq
    have hsub : (q₀ + x₂.val * b) - (q₀ + x₁.val * b) = (x₂.val - x₁.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₂.val - x₁.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega
  · have hle : q₀ + x₂.val * b ≤ q₀ + x₁.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hgt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₁.val * b) - (q₀ + x₂.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq.symm
    have hsub : (q₀ + x₁.val * b) - (q₀ + x₂.val * b) = (x₁.val - x₂.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₁.val - x₂.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega

private lemma card_filter_eq_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (y : β) :
    (s.filter (fun x => f x = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hf (ha.2.trans hb.2.symm)

private theorem prime_filtering_step {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hlevel : ∀ j < m, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (p - 1) / 2) :
    ∀ t ≤ m, ∃ lam : ℕ, ¬ (p ∣ lam) ∧
      ∀ i : Fin k, m - t ≤ e i → e i < m →
        1 ≤ ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ∧
        ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ≤ p - 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, ?_, fun i hge hlt => by omega⟩
    intro hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd
    omega
  | succ t ih =>
    intro ht_le
    obtain ⟨lam₀, hlam₀, hprev⟩ := ih (by omega)
    let j : ℕ := m - (t + 1)
    have hj_lt : j < m := by omega
    let Sj : Finset (Fin k) := Finset.univ.filter (fun i => e i = j)
    let f_digit : Fin k → Fin p → ℕ :=
      fun i x => (((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m
    have hdigit_formula : ∀ i ∈ Sj, ∀ x : Fin p,
        f_digit i x = ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) +
          x.val * (lam₀ * u i)) % p := by
      intro i hi x
      have hei : e i = j := (Finset.mem_filter.mp hi).2
      dsimp [f_digit]
      rw [hei]
      let q₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m
      let s₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) % p ^ m
      have hs₀_lt : s₀ < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
      have hrem_decomp : (lam₀ * (p ^ j * u i)) % p ^ (m + 1) = q₀ * p ^ m + s₀ := by
        dsimp only [q₀, s₀]
        rw [mul_comm _ (p ^ m), Nat.div_add_mod]
      have hpow_add : p ^ (m - j) * p ^ j = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
      have hexpand : (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i) =
          lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by
        calc
          (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)
            = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * (p ^ (m - j) * p ^ j) := by ring
          _ = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by rw [hpow_add]
      have hmod_N : ((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)) % p ^ (m + 1) =
          ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) % p ^ (m + 1) := by
        rw [hexpand]
        conv_lhs => rw [← Nat.div_add_mod (lam₀ * (p ^ j * u i)) (p ^ (m + 1)), hrem_decomp]
        have hring : p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) + (q₀ * p ^ m + s₀) +
            x.val * (lam₀ * u i) * p ^ m =
            ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) +
            p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) := by ring
        rw [hring, Nat.add_mul_mod_self_left]
      rw [hmod_N]
      exact div_pow_mod_pow_succ (by omega) (q₀ + x.val * (lam₀ * u i)) s₀ hs₀_lt
    let badFor : Fin k → Finset (Fin p) :=
      fun i => Finset.univ.filter (fun x : Fin p => f_digit i x = 0 ∨ f_digit i x = p - 1)
    have hbad_card : ∀ i ∈ Sj, (badFor i).card ≤ 2 := by
      intro i hi
      have hb_not : ¬ (p ∣ lam₀ * u i) := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hlam₀ h1
        · exact hu_not i h2
      let g : Fin p → ℕ :=
        fun x => ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) + x.val * (lam₀ * u i)) % p
      have hg_inj : Function.Injective g := add_mul_mod_inj hp hb_not
      have hsub : badFor i ⊆
          (Finset.univ.filter (fun x => g x = 0)) ∪ (Finset.univ.filter (fun x => g x = p - 1)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hdigit_formula i hi x] at hx
        rcases hx.2 with h0 | hp1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp1⟩)
      calc
        (badFor i).card ≤ ((Finset.univ.filter (fun x => g x = 0)) ∪
            (Finset.univ.filter (fun x => g x = p - 1))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun x => g x = 0)).card +
            (Finset.univ.filter (fun x => g x = p - 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 0)
            (card_filter_eq_le_one _ hg_inj (p - 1))
        _ = 2 := rfl
    let allBad : Finset (Fin p) := Sj.biUnion badFor
    have hallBad_lt : allBad.card < p := by
      calc
        allBad.card ≤ ∑ i ∈ Sj, (badFor i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sj, 2 := Finset.sum_le_sum hbad_card
        _ = 2 * Sj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 (hlevel j hj_lt)
        _ ≤ p - 1 := Nat.mul_div_le (p - 1) 2
        _ < p := by omega
    have hexists_good : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin p)) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_fin] at hcard
      omega
    obtain ⟨x₀, hx₀⟩ := hexists_good
    have hx₀_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
    let lam : ℕ := lam₀ * (1 + x₀.val * p ^ (m - j))
    have hlam_not : ¬ (p ∣ lam) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam₀ h1
      · have hdvd_pow : p ∣ x₀.val * p ^ (m - j) := by
          refine dvd_mul_of_dvd_right ?_ x₀.val
          exact dvd_pow_self p (by omega)
        have hdvd_one : p ∣ 1 := (Nat.dvd_add_left hdvd_pow).mp h2
        have := Nat.le_of_dvd zero_lt_one hdvd_one
        omega
    refine ⟨lam, hlam_not, fun i hge hlt => ?_⟩
    rcases eq_or_lt_of_le hge with hei_eq | hei_gt
    · have hi_mem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_eq.symm⟩
      have hx_not_i : x₀ ∉ badFor i := fun h => hx₀_not_bad (Finset.mem_biUnion.mpr ⟨i, hi_mem, h⟩)
      have hnot_or : ¬ (f_digit i x₀ = 0 ∨ f_digit i x₀ = p - 1) := by
        intro hor
        exact hx_not_i (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hor⟩)
      have hlt_p : f_digit i x₀ < p := by
        dsimp [f_digit]
        have hlt_N := Nat.mod_lt ((lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i))
          (pow_pos (by omega : 0 < p) (m + 1))
        rw [pow_succ] at hlt_N
        exact Nat.div_lt_of_lt_mul hlt_N
      change 1 ≤ f_digit i x₀ ∧ f_digit i x₀ ≤ p - 2
      omega
    · have hge_prev : m - t ≤ e i := by omega
      have hmod_same : (lam * (p ^ (e i) * u i)) % p ^ (m + 1) =
          (lam₀ * (p ^ (e i) * u i)) % p ^ (m + 1) := by
        dsimp [lam]
        have he_split : m - j + e i = (m + 1) + (e i - (j + 1)) := by omega
        have hexp : (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i) =
            lam₀ * (p ^ (e i) * u i) +
            p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
          calc
            (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i)
              = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * (p ^ (m - j) * p ^ (e i)) := by ring
            _ = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * p ^ ((m + 1) + (e i - (j + 1))) := by
                  rw [← pow_add, he_split]
            _ = lam₀ * (p ^ (e i) * u i) +
                p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
                  rw [pow_add]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod_same]
      exact hprev i hge_prev hlt

private theorem prime_filtering_finish {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (w e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hw_decomp : ∀ i, w i = p ^ (e i) * u i) (he_le : ∀ i, e i ≤ m)
    (lam : ℕ) (hlam_not : ¬ (p ∣ lam))
    (hdigits : ∀ i : Fin k, e i < m →
      1 ≤ ((lam * w i) % p ^ (m + 1)) / p ^ m ∧
      ((lam * w i) % p ^ (m + 1)) / p ^ m ≤ p - 2) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let N : ℕ := p ^ (m + 1)
  have hN_pos : 0 < N := pow_pos (by omega) (m + 1)
  refine ⟨(lam : ℝ) / (N : ℝ), by positivity, fun i => ?_⟩
  rcases lt_or_eq_of_le (he_le i) with hlt | heq
  · obtain ⟨hq_lo, hq_hi⟩ := hdigits i hlt
    let q_i : ℕ := ((lam * w i) % N) / p ^ m
    let s_i : ℕ := ((lam * w i) % N) % p ^ m
    have hq_lo' : 1 ≤ q_i := hq_lo
    have hq_hi' : q_i ≤ p - 2 := hq_hi
    have hs_lt : s_i < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
    have hrem_eq : (lam * w i) % N = p ^ m * q_i + s_i :=
      (Nat.div_add_mod ((lam * w i) % N) (p ^ m)).symm
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hrem_eq, hN_eq]
      have : p ^ m ≤ p ^ m * q_i := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hrem_eq, hN_eq]
      have h1 : p ^ m * q_i + s_i ≤ p ^ m * (p - 2) + (p ^ m - 1) := by
        have hmul : p ^ m * q_i ≤ p ^ m * (p - 2) := Nat.mul_le_mul_left _ hq_hi'
        omega
      have h2 : p ^ m * (p - 2) + (p ^ m - 1) < p ^ m * (p - 1) := by
        have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
        have hsub : p - 1 = (p - 2) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      have h3 : p ^ m * q_i + s_i ≤ p ^ m * (p - 1) := by omega
      nlinarith
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi
  · have hwi : w i = p ^ m * u i := by rw [hw_decomp i, heq]
    have hprod_not : ¬ (p ∣ lam * u i) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam_not h1
      · exact hu_not i h2
    let r_u : ℕ := (lam * u i) % p
    have hru_ge : 1 ≤ r_u := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      exact hprod_not (Nat.dvd_of_mod_eq_zero h0)
    have hru_lt : r_u < p := Nat.mod_lt _ (by omega)
    have hru_le : r_u ≤ p - 1 := by omega
    have hmod_eq : (lam * w i) % N = r_u * p ^ m := by
      dsimp [N]
      rw [hwi]
      have hrew : lam * (p ^ m * u i) = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by
        have hdiv := (Nat.div_add_mod (lam * u i) p).symm
        calc
          lam * (p ^ m * u i) = (lam * u i) * p ^ m := by ring
          _ = (p * ((lam * u i) / p) + r_u) * p ^ m := by rw [← hdiv]
          _ = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hru_lt (pow_pos (by omega) m)
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi

private lemma bs5_decidable_compression :
    ∀ (s : Fin 2) (c0 : Fin 4) (q1 : Fin 5) (c1 : Fin 4),
      ∃ (j : Fin 3) (k0 : Fin 5),
        (let r_val := s.val + 1
         let step_k := if s.val = 0 then 1 else 3
         let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
           if jv = 0 then 0
           else if jv = 1 then (if c.val < 2 then 0 else 1)
           else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
         let d0_good1 := (c_lookup c0 j.val + k0.val * r_val) % 5
         let d1_good1 := ((j.val + 1) * q1.val + c_lookup c1 j.val + k0.val * r_val) % 5
         let d0_good2 := (c_lookup c0 j.val + (k0.val + step_k) * r_val) % 5
         let d1_good2 := ((j.val + 1) * q1.val + c_lookup c1 j.val + (k0.val + step_k) * r_val) % 5
         1 ≤ d0_good1 ∧ d0_good1 ≤ 3 ∧ 1 ≤ d1_good1 ∧ d1_good1 ≤ 3 ∧
         1 ≤ d0_good2 ∧ d0_good2 ≤ 3 ∧ 1 ≤ d1_good2 ∧ d1_good2 ≤ 3) := by
  decide

private lemma bs5_decidable_same_class :
    ∀ (s : Fin 2) (c0 : Fin 4) (q1 : Fin 5) (c1 : Fin 4) (q2 : Fin 5) (c2 : Fin 4),
      ∃ (j : Fin 3) (k : Fin 5),
        (let r_val := s.val + 1
         let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
           if jv = 0 then 0
           else if jv = 1 then (if c.val < 2 then 0 else 1)
           else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
         let v0 := (c_lookup c0 j.val + k.val * r_val) % 5
         let v1 := ((j.val + 1) * q1.val + c_lookup c1 j.val + k.val * r_val) % 5
         let v2 := ((j.val + 1) * q2.val + c_lookup c2 j.val + k.val * r_val) % 5
         1 ≤ v0 ∧ v0 ≤ 3 ∧ 1 ≤ v1 ∧ v1 ≤ 3 ∧ 1 ≤ v2 ∧ v2 ≤ 3) := by
  decide

private lemma carry_code_exists {m : ℕ} (rem : ℕ) (hrem : rem < 5 ^ m) :
    ∃ c : Fin 4,
      (let c_lookup := fun (jv : ℕ) =>
         if jv = 0 then 0
         else if jv = 1 then (if c.val < 2 then 0 else 1)
         else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
       (1 * rem) / 5 ^ m = c_lookup 0 ∧
       (2 * rem) / 5 ^ m = c_lookup 1 ∧
       (3 * rem) / 5 ^ m = c_lookup 2) := by
  have h5m_pos : 0 < 5 ^ m := pow_pos (by omega) m
  have h5m_odd : Odd (5 ^ m) := Odd.pow (by decide : Odd 5)
  obtain ⟨h_half, hh_eq⟩ := h5m_odd
  have hc1 : (1 * rem) / 5 ^ m = 0 := by rw [one_mul]; exact Nat.div_eq_of_lt hrem
  let d2 : ℕ := (2 * rem) / 5 ^ m
  let d3 : ℕ := (3 * rem) / 5 ^ m
  have hd2_lt : d2 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hd3_lt : d3 < 3 := Nat.div_lt_of_lt_mul (by omega)
  rcases Nat.eq_zero_or_pos d2 with hd2_0 | hd2_pos
  · have h2rem_lt : 2 * rem < 5 ^ m := by
      by_contra hge
      have : 1 ≤ d2 := Nat.div_pos (by omega) h5m_pos
      omega
    have hd3_lt2 : d3 < 2 := Nat.div_lt_of_lt_mul (by omega)
    rcases Nat.eq_zero_or_pos d3 with hd3_0 | hd3_pos
    · refine ⟨⟨0, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_0, hd3_0⟩
    · have hd3_1 : d3 = 1 := by omega
      refine ⟨⟨1, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_0, hd3_1⟩
  · have hd2_1 : d2 = 1 := by omega
    have h2rem_ge : 5 ^ m ≤ 2 * rem := by
      by_contra hlt
      have : d2 = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have h2rem_gt : 5 ^ m + 1 ≤ 2 * rem := by omega
    have hd3_ge1 : 1 ≤ d3 := Nat.div_pos (by omega) h5m_pos
    rcases eq_or_lt_of_le hd3_ge1 with hd3_1 | hd3_gt1
    · refine ⟨⟨2, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_1, hd3_1.symm⟩
    · have hd3_2 : d3 = 2 := by omega
      refine ⟨⟨3, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_1, hd3_2⟩

private lemma bs5_three_unit_runners {m : ℕ} (hm : 1 ≤ m) (d : Fin 3 → ℕ)
    (hd_not : ∀ a : Fin 3, ¬ (5 ∣ d a)) :
    ∃ lam : ℕ, ¬ (5 ∣ lam) ∧
      ∀ a : Fin 3,
        1 ≤ ((lam * d a) % 5 ^ (m + 1)) / 5 ^ m ∧
        ((lam * d a) % 5 ^ (m + 1)) / 5 ^ m ≤ 3 := by
  have hp5 : Nat.Prime 5 := by decide
  let N : ℕ := 5 ^ (m + 1)
  have hN_eq : N = 5 * 5 ^ m := pow_succ' 5 m
  have h5m_pos : 0 < 5 ^ m := pow_pos (by omega) m
  have hN_pos : 0 < N := pow_pos (by omega) (m + 1)
  let v : Fin 3 → ℕ := fun a =>
    if (d a) % 5 = 1 ∨ (d a) % 5 = 2 then (d a) % N else N - ((d a) % N)
  have hv_mod5 : ∀ a, v a % 5 = 1 ∨ v a % 5 = 2 := by
    intro a
    have hmodN_mod5 : ((d a) % N) % 5 = (d a) % 5 :=
      Nat.mod_mod_of_dvd (d a) ⟨5 ^ m, hN_eq⟩
    have hrem5_ne : (d a) % 5 ≠ 0 := fun h0 => hd_not a (Nat.dvd_of_mod_eq_zero h0)
    have hrem5_lt : (d a) % 5 < 5 := Nat.mod_lt _ (by omega)
    dsimp [v]
    split_ifs with h12
    · rwa [hmodN_mod5]
    · have h34 : (d a) % 5 = 3 ∨ (d a) % 5 = 4 := by omega
      have hmod_lt : (d a) % N < N := Nat.mod_lt _ hN_pos
      have hsub_mod5 : (N - (d a) % N) % 5 = (5 - ((d a) % N) % 5) % 5 := by
        let r := (d a) % N
        have hr_lt5 : r % 5 < 5 := Nat.mod_lt _ (by decide)
        have hdiv_lt : r / 5 < 5 ^ m := by
          have hr_lt_mul : r < 5 * 5 ^ m := by dsimp [r]; rwa [← hN_eq]
          exact Nat.div_lt_of_lt_mul hr_lt_mul
        have hdiv_le : r / 5 + 1 ≤ 5 ^ m := hdiv_lt
        have hrew_z : (((N - r) : ℕ) : ℤ) =
            ((((5 - r % 5) + 5 * (5 ^ m - (r / 5 + 1))) : ℕ) : ℤ) := by
          have hq_z : (5 : ℤ) * ((r / 5 : ℕ) : ℤ) + ((r % 5 : ℕ) : ℤ) = (r : ℤ) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
          have hN_z : (N : ℤ) = (5 : ℤ) * ((5 ^ m : ℕ) : ℤ) := by
            rw [hN_eq, Nat.cast_mul, Nat.cast_ofNat]
          have hr_le_N : r ≤ N := hmod_lt.le
          rw [Nat.cast_sub hr_le_N, Nat.cast_add, Nat.cast_sub hr_lt5.le,
            Nat.cast_mul, Nat.cast_sub hdiv_le, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          linarith
        have hrew : N - r = (5 - r % 5) + 5 * (5 ^ m - (r / 5 + 1)) :=
          Int.ofNat.inj hrew_z
        dsimp [r] at hrew
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [hsub_mod5, hmodN_mod5]
      rcases h34 with h3 | h4 <;> [right; left] <;> omega
  have hv_to_d : ∀ (lam : ℕ) (a : Fin 3), ¬ (5 ∣ lam) →
      (1 ≤ ((lam * v a) % N) / 5 ^ m ∧ ((lam * v a) % N) / 5 ^ m ≤ 3) →
      (1 ≤ ((lam * d a) % N) / 5 ^ m ∧ ((lam * d a) % N) / 5 ^ m ≤ 3) := by
    intro lam a hlam ⟨hlo, hhi⟩
    dsimp [v] at hlo hhi
    split_ifs at hlo hhi with h12
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hlo hhi
      exact ⟨hlo, hhi⟩
    · have h5m_not : ¬ (5 ^ m ∣ lam * d a) := by
        intro hdvd
        have h5_dvd_5m : 5 ∣ 5 ^ m := dvd_pow_self 5 (by omega)
        rcases hp5.dvd_mul.mp (dvd_trans h5_dvd_5m hdvd) with h1 | h2
        · exact hlam h1
        · exact hd_not a h2
      have hrem_pos : 0 < ((lam * d a) % N) % 5 ^ m := by
        refine Nat.pos_of_ne_zero ?_
        intro h0
        have hdvd1 : 5 ^ m ∣ (lam * d a) % N := Nat.dvd_of_mod_eq_zero h0
        have hdvdN : 5 ^ m ∣ N := ⟨5, by rw [hN_eq]; ring⟩
        have hdvd_tot : 5 ^ m ∣ lam * d a := by
          have h := (Nat.div_add_mod (lam * d a) N).symm
          rw [h]
          exact dvd_add (dvd_mul_of_dvd_left hdvdN _) hdvd1
        exact h5m_not hdvd_tot
      have hmod_lt : (d a) % N < N := Nat.mod_lt _ hN_pos
      have hlam_sub : (lam * (N - (d a) % N)) % N = N - (lam * d a) % N := by
        let r : ℕ := (d a) % N
        let rem : ℕ := (lam * r) % N
        let quot : ℕ := (lam * r) / N
        have hrem_eq : rem = (lam * d a) % N := by
          dsimp [rem, r]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hrem_pos' : 0 < rem := by
          rw [hrem_eq]
          exact Nat.pos_of_ne_zero (fun h0 => hrem_pos.ne' (by rw [h0, Nat.zero_mod]))
        have hrem_lt : rem < N := Nat.mod_lt _ hN_pos
        have hlam_pos : 0 < lam := by
          rcases Nat.eq_zero_or_pos lam with rfl | hpos
          · simp [rem] at hrem_pos'
          · exact hpos
        have hquot_lt : quot < lam := by
          have hdiv : N * quot + rem = lam * r := Nat.div_add_mod (lam * r) N
          have h1 : N * quot < lam * r := by omega
          have h2 : lam * r < N * lam := by
            rw [mul_comm N lam]
            exact Nat.mul_lt_mul_of_pos_left hmod_lt hlam_pos
          exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h2)
        have hquot_le : quot + 1 ≤ lam := hquot_lt
        have hrew_z : (((lam * (N - r)) : ℕ) : ℤ) =
            ((((N - rem) + N * (lam - (quot + 1))) : ℕ) : ℤ) := by
          have hdiv_z : (N : ℤ) * (quot : ℤ) + (rem : ℤ) = (lam : ℤ) * (r : ℤ) := by
            exact_mod_cast Nat.div_add_mod (lam * r) N
          rw [Nat.cast_mul, Nat.cast_sub hmod_lt.le, Nat.cast_add, Nat.cast_sub hrem_lt.le,
            Nat.cast_mul, Nat.cast_sub hquot_le, Nat.cast_add, Nat.cast_one]
          linarith
        have hrew : lam * (N - r) = (N - rem) + N * (lam - (quot + 1)) :=
          Int.ofNat.inj hrew_z
        dsimp [r] at hrew
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), hrem_eq]
      rw [hlam_sub] at hlo hhi
      let q_d : ℕ := ((lam * d a) % N) / 5 ^ m
      let s_d : ℕ := ((lam * d a) % N) % 5 ^ m
      have hs_lt : s_d < 5 ^ m := Nat.mod_lt _ h5m_pos
      have hdecomp : (lam * d a) % N = 5 ^ m * q_d + s_d :=
        (Nat.div_add_mod ((lam * d a) % N) (5 ^ m)).symm
      have hqd_lt : q_d < 5 := by
        have hltN : (lam * d a) % N < 5 ^ m * 5 := by
          rw [← pow_succ]
          exact Nat.mod_lt _ hN_pos
        exact Nat.div_lt_of_lt_mul hltN
      have hsub_div : (N - (lam * d a) % N) / 5 ^ m = 4 - q_d := by
        have hltN : (lam * d a) % N < N := Nat.mod_lt _ hN_pos
        have hqd_le : q_d ≤ 4 := by omega
        have hrew_z : (((N - (lam * d a) % N) : ℕ) : ℤ) =
            ((((5 ^ m - s_d) + (4 - q_d) * 5 ^ m) : ℕ) : ℤ) := by
          have hdec_z : (((lam * d a) % N : ℕ) : ℤ) = (5 ^ m : ℤ) * (q_d : ℤ) + (s_d : ℤ) := by
            exact_mod_cast hdecomp
          have hN_z : (N : ℤ) = 5 * (5 ^ m : ℤ) := by exact_mod_cast hN_eq
          rw [Nat.cast_sub hltN.le, Nat.cast_add, Nat.cast_sub hs_lt.le,
            Nat.cast_mul, Nat.cast_sub hqd_le]
          push_cast
          linarith
        have hrew : N - (lam * d a) % N = (5 ^ m - s_d) + (4 - q_d) * 5 ^ m :=
          Int.ofNat.inj hrew_z
        have h5s_lt : 5 ^ m - s_d < 5 ^ m := by omega
        rw [hrew, Nat.add_mul_div_right _ _ h5m_pos, Nat.div_eq_of_lt h5s_lt, zero_add]
      rw [hsub_div] at hlo hhi
      omega
  have hs12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hexists_perm : ∃ perm : Equiv.Perm (Fin 3), v (perm 0) % 5 = v (perm 1) % 5 := by
    rcases hv_mod5 0 with h0 | h0 <;> rcases hv_mod5 1 with h1 | h1 <;> rcases hv_mod5 2 with h2 | h2
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.swap 1 2, by rw [hs12_0, hs12_1, h0, h2]⟩
    · exact ⟨Equiv.swap 0 2, by rw [hs02_0, hs02_1, h2, h1]⟩
    · exact ⟨Equiv.swap 0 2, by rw [hs02_0, hs02_1, h2, h1]⟩
    · exact ⟨Equiv.swap 1 2, by rw [hs12_0, hs12_1, h0, h2]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
  obtain ⟨perm, hperm01⟩ := hexists_perm
  let u : Fin 3 → ℕ := fun a => v (perm a)
  have hu0_not : ¬ (5 ∣ u 0) := by
    intro hdvd
    have h0 : u 0 % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [u] at h0
    rcases hv_mod5 (perm 0) with h | h <;> omega
  have hshift_inj := add_mul_mod_inj hp5 hu0_not (q₀ := (u 0) / 5 ^ m)
  have hshift_surj : Function.Surjective
      (fun x : Fin 5 => ⟨((u 0) / 5 ^ m + x.val * u 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5 → Fin 5) := by
    refine Finite.injective_iff_surjective.mp ?_
    intro x₁ x₂ h
    exact hshift_inj (congr_arg Fin.val h)
  obtain ⟨x_init, hx_init⟩ := hshift_surj ⟨0, by decide⟩
  let mu₀ : ℕ := 1 + x_init.val * 5 ^ m
  have hmu₀_not : ¬ (5 ∣ mu₀) := by
    intro hdvd
    have hdvd_pow : 5 ∣ x_init.val * 5 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have hdvd1 : 5 ∣ 1 := (Nat.dvd_add_left hdvd_pow).mp hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  let w' : Fin 3 → ℕ := fun a => (mu₀ * u a) % N
  have hw'_mod5 : ∀ a, w' a % 5 = u a % 5 := by
    intro a
    dsimp [w', mu₀]
    have hdvd5 : 5 ∣ N := ⟨5 ^ m, hN_eq⟩
    rw [Nat.mod_mod_of_dvd _ hdvd5]
    have hrew : (1 + x_init.val * 5 ^ m) * u a =
        u a + 5 * (x_init.val * 5 ^ (m - 1) * u a) := by
      have hm1 : 5 ^ m = 5 * 5 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hm1]; ring
    rw [hrew, Nat.add_mul_mod_self_left]
  have hw'0_div : w' 0 / 5 ^ m = 0 := by
    dsimp [w', mu₀, N]
    let q_u0 : ℕ := u 0 / 5 ^ m
    let s_u0 : ℕ := u 0 % 5 ^ m
    have hs_lt : s_u0 < 5 ^ m := Nat.mod_lt _ h5m_pos
    have hu0_eq : u 0 = q_u0 * 5 ^ m + s_u0 := by
      dsimp only [q_u0, s_u0]
      rw [mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hrew : (1 + x_init.val * 5 ^ m) * u 0 =
        ((q_u0 + x_init.val * u 0) * 5 ^ m + s_u0) := by
      calc
        (1 + x_init.val * 5 ^ m) * u 0 = u 0 + (x_init.val * u 0) * 5 ^ m := by ring
        _ = (q_u0 * 5 ^ m + s_u0) + (x_init.val * u 0) * 5 ^ m := by rw [hu0_eq]
        _ = (q_u0 + x_init.val * u 0) * 5 ^ m + s_u0 := by ring
    rw [hrew, div_pow_mod_pow_succ (by decide) _ _ hs_lt]
    exact congr_arg Fin.val hx_init
  let q_fn : Fin 3 → Fin 5 := fun a =>
    ⟨w' a / 5 ^ m, by
      have hlt : w' a < 5 ^ m * 5 := by
        rw [← pow_succ]
        exact Nat.mod_lt _ hN_pos
      exact Nat.div_lt_of_lt_mul hlt⟩
  let rem_fn : Fin 3 → ℕ := fun a => w' a % 5 ^ m
  obtain ⟨c0, hc0⟩ := carry_code_exists (rem_fn 0) (Nat.mod_lt _ h5m_pos)
  obtain ⟨c1, hc1⟩ := carry_code_exists (rem_fn 1) (Nat.mod_lt _ h5m_pos)
  obtain ⟨c2, hc2⟩ := carry_code_exists (rem_fn 2) (Nat.mod_lt _ h5m_pos)
  let s_class : Fin 2 := if w' 0 % 5 = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hs_val : s_class.val + 1 = w' 0 % 5 := by
    dsimp [s_class]
    have h012 : w' 0 % 5 = 1 ∨ w' 0 % 5 = 2 := by rw [hw'_mod5 0]; exact hv_mod5 (perm 0)
    rcases h012 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hw'1_mod5 : w' 1 % 5 = s_class.val + 1 := by
    rw [hs_val, hw'_mod5 1, hw'_mod5 0]
    exact hperm01.symm
  let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
    if jv = 0 then 0
    else if jv = 1 then (if c.val < 2 then 0 else 1)
    else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
  have h_eval_digit : ∀ (a : Fin 3) (c_a : Fin 4),
      ((1 * rem_fn a) / 5 ^ m = c_lookup c_a 0 ∧
       (2 * rem_fn a) / 5 ^ m = c_lookup c_a 1 ∧
       (3 * rem_fn a) / 5 ^ m = c_lookup c_a 2) →
      ∀ (j : Fin 3) (k : ℕ),
        ((((j.val + 1) + k * 5 ^ m) * w' a) % N) / 5 ^ m =
          ((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) % 5 := by
    intro a c_a ⟨hc_0, hc_1, hc_2⟩ j k
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have hc_j : ((j.val + 1) * rem_fn a) / 5 ^ m = c_lookup c_a j.val := by
      rcases hj012 with rfl | rfl | rfl
      · exact hc_0
      · exact hc_1
      · exact hc_2
    let s_rem : ℕ := ((j.val + 1) * rem_fn a) % 5 ^ m
    have hs_rem_lt : s_rem < 5 ^ m := Nat.mod_lt _ h5m_pos
    have hj_rem_eq : (j.val + 1) * rem_fn a = c_lookup c_a j.val * 5 ^ m + s_rem := by
      dsimp only [s_rem]
      rw [← hc_j, mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hw'_eq : w' a = (q_fn a).val * 5 ^ m + rem_fn a := by
      dsimp only [q_fn, rem_fn]
      rw [mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hrem_mod5 : rem_fn a % 5 = w' a % 5 := by
      dsimp [rem_fn]
      exact Nat.mod_mod_of_dvd (w' a) (dvd_pow_self 5 (by omega))
    have hrem_div5 : rem_fn a = 5 * (rem_fn a / 5) + (w' a % 5) := by
      rw [← hrem_mod5]
      exact (Nat.div_add_mod (rem_fn a) 5).symm
    have h2m : 5 ^ m * 5 ^ m = N * 5 ^ (m - 1) := by
      dsimp [N]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hexp : (((j.val + 1) + k * 5 ^ m) * w' a) % N =
        (((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) * 5 ^ m + s_rem) % N := by
      conv_lhs => rw [hw'_eq]
      have h1 : ((j.val + 1) + k * 5 ^ m) * ((q_fn a).val * 5 ^ m + rem_fn a) =
          (j.val + 1) * (q_fn a).val * 5 ^ m + (j.val + 1) * rem_fn a +
          k * (q_fn a).val * (5 ^ m * 5 ^ m) + k * rem_fn a * 5 ^ m := by ring
      have h2 : k * rem_fn a * 5 ^ m = k * (w' a % 5) * 5 ^ m + N * (k * (rem_fn a / 5)) := by
        conv_lhs => rw [hrem_div5]
        rw [hN_eq]
        ring
      rw [h1, hj_rem_eq, h2m, h2]
      have h3 : (j.val + 1) * (q_fn a).val * 5 ^ m + (c_lookup c_a j.val * 5 ^ m + s_rem) +
          k * (q_fn a).val * (N * 5 ^ (m - 1)) +
          (k * (w' a % 5) * 5 ^ m + N * (k * (rem_fn a / 5))) =
          (((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) * 5 ^ m + s_rem) +
          N * (k * (q_fn a).val * 5 ^ (m - 1) + k * (rem_fn a / 5)) := by ring
      rw [h3, Nat.add_mul_mod_self_left]
    rw [hexp]
    exact div_pow_mod_pow_succ (by decide) _ _ hs_rem_lt
  have hq0_zero : (q_fn 0).val = 0 := hw'0_div
  have hexists_jk : ∃ (j : Fin 3) (k_nat : ℕ),
      ∀ a : Fin 3,
        1 ≤ ((((j.val + 1) + k_nat * 5 ^ m) * w' a) % N) / 5 ^ m ∧
        ((((j.val + 1) + k_nat * 5 ^ m) * w' a) % N) / 5 ^ m ≤ 3 := by
    by_cases hsame2 : w' 2 % 5 = s_class.val + 1
    · obtain ⟨j, k, hk_good⟩ := bs5_decidable_same_class s_class c0 (q_fn 1) c1 (q_fn 2) c2
      refine ⟨j, k.val, fun a => ?_⟩
      dsimp at hk_good
      have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases ha012 with rfl | rfl | rfl
      · rw [h_eval_digit 0 c0 hc0 j k.val, hq0_zero, mul_zero, zero_add, ← hs_val]
        exact ⟨hk_good.1, hk_good.2.1⟩
      · rw [h_eval_digit 1 c1 hc1 j k.val, hw'1_mod5]
        exact ⟨hk_good.2.2.1, hk_good.2.2.2.1⟩
      · rw [h_eval_digit 2 c2 hc2 j k.val, hsame2]
        exact ⟨hk_good.2.2.2.2.1, hk_good.2.2.2.2.2⟩
    · obtain ⟨j, k0, hk_comp⟩ := bs5_decidable_compression s_class c0 (q_fn 1) c1
      dsimp at hk_comp
      let step_k : ℕ := if s_class.val = 0 then 1 else 3
      have hw'2_12 : w' 2 % 5 = 1 ∨ w' 2 % 5 = 2 := by rw [hw'_mod5 2]; exact hv_mod5 (perm 2)
      let base2 : ℕ := ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + k0.val * (w' 2 % 5)) % 5
      let next2 : ℕ := ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + (k0.val + step_k) * (w' 2 % 5)) % 5
      have hstep_prod : (step_k * (w' 2 % 5)) % 5 = 2 ∨ (step_k * (w' 2 % 5)) % 5 = 3 := by
        have hs_lt2 : s_class.val < 2 := s_class.isLt
        dsimp [step_k]
        rcases hw'2_12 with h2_1 | h2_2
        · have hs1 : s_class.val = 1 := by omega
          rw [if_neg (by omega), h2_1]; right; rfl
        · have hs0 : s_class.val = 0 := by omega
          rw [if_pos hs0, h2_2]; left; rfl
      have h_one_good : (1 ≤ base2 ∧ base2 ≤ 3) ∨ (1 ≤ next2 ∧ next2 ≤ 3) := by
        have hstep : next2 = (base2 + (step_k * (w' 2 % 5)) % 5) % 5 := by
          dsimp [base2, next2]
          have h1 : (j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + (k0.val + step_k) * (w' 2 % 5) =
              ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + k0.val * (w' 2 % 5)) +
              step_k * (w' 2 % 5) := by ring
          rw [h1, Nat.add_mod]
        have hb_lt : base2 < 5 := Nat.mod_lt _ (by decide)
        rcases hstep_prod with hp2 | hp3
        · rw [hp2] at hstep; omega
        · rw [hp3] at hstep; omega
      rcases h_one_good with hbase | hnext
      · refine ⟨j, k0.val, fun a => ?_⟩
        have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha012 with rfl | rfl | rfl
        · rw [h_eval_digit 0 c0 hc0 j k0.val, hq0_zero, mul_zero, zero_add, ← hs_val]
          exact ⟨hk_comp.1, hk_comp.2.1⟩
        · rw [h_eval_digit 1 c1 hc1 j k0.val, hw'1_mod5]
          exact ⟨hk_comp.2.2.1, hk_comp.2.2.2.1⟩
        · rw [h_eval_digit 2 c2 hc2 j k0.val]
          exact hbase
      · refine ⟨j, k0.val + step_k, fun a => ?_⟩
        have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha012 with rfl | rfl | rfl
        · rw [h_eval_digit 0 c0 hc0 j (k0.val + step_k), hq0_zero, mul_zero, zero_add, ← hs_val]
          exact ⟨hk_comp.2.2.2.2.1, hk_comp.2.2.2.2.2.1⟩
        · rw [h_eval_digit 1 c1 hc1 j (k0.val + step_k), hw'1_mod5]
          exact ⟨hk_comp.2.2.2.2.2.2.1, hk_comp.2.2.2.2.2.2.2⟩
        · rw [h_eval_digit 2 c2 hc2 j (k0.val + step_k)]
          exact hnext
  obtain ⟨j, k_nat, hjk⟩ := hexists_jk
  let lam₁ : ℕ := (j.val + 1) + k_nat * 5 ^ m
  have hlam₁_not : ¬ (5 ∣ lam₁) := by
    intro hdvd
    have hdvd_pow : 5 ∣ k_nat * 5 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have hdvd_j : 5 ∣ (j.val + 1) := (Nat.dvd_add_left hdvd_pow).mp hdvd
    have hj_lt : j.val < 3 := j.isLt
    have := Nat.le_of_dvd (by omega) hdvd_j
    omega
  let lam : ℕ := lam₁ * mu₀
  have hlam_not : ¬ (5 ∣ lam) := by
    intro hdvd
    rcases hp5.dvd_mul.mp hdvd with h1 | h2
    · exact hlam₁_not h1
    · exact hmu₀_not h2
  refine ⟨lam, hlam_not, fun a => ?_⟩
  apply hv_to_d lam a hlam_not
  let a' : Fin 3 := perm.symm a
  have hua' : u a' = v a := by dsimp [u, a']; simp
  have hmod_eq : (lam * v a) % N = (lam₁ * w' a') % N := by
    rw [← hua']
    dsimp [lam, w']
    rw [Nat.mul_mod lam₁, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  rw [hmod_eq]
  exact hjk a'

private lemma lrc_nat_four (w : Fin 4 → ℕ) (hw : ∀ i : Fin 4, 0 < w i)
    (hgcd : Finset.univ.gcd w = 1) (hdvd5 : ∃ i : Fin 4, 5 ∣ w i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 4, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 + 1 : ℕ) : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  have hex := fun i => exists_pow_mul_not_dvd (p := 5) (by decide) (w i) (hw i)
  let e : Fin 4 → ℕ := fun i => Classical.choose (hex i)
  let u : Fin 4 → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (5 ∣ u i) ∧ w i = 5 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (5 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_decomp : ∀ i, w i = 5 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm_ge : 1 ≤ m := by
    obtain ⟨i₀, hi₀⟩ := hdvd5
    have he_pos : 1 ≤ e i₀ := by
      rcases Nat.eq_zero_or_pos (e i₀) with h0 | hpos
      · exfalso
        rw [hw_decomp i₀, h0, pow_zero, one_mul] at hi₀
        exact hu_not i₀ hi₀
      · exact hpos
    exact le_trans he_pos (he_le i₀)
  have h5_cast : (((4 + 1 : ℕ) : ℝ)) = (5 : ℝ) := by norm_num
  rw [h5_cast]
  by_cases hlevels : ∀ j < m, (Finset.univ.filter (fun i : Fin 4 => e i = j)).card ≤ (5 - 1) / 2
  · obtain ⟨lam, hlam_not, hstep⟩ := prime_filtering_step hp5 (by decide) hm_ge e u hu_not hlevels m le_rfl
    refine prime_filtering_finish hp5 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
    intro i hlt
    rw [hw_decomp i]
    exact hstep i (by omega) hlt
  · simp only [not_forall, not_le] at hlevels
    obtain ⟨j₀, hj₀_lt, hj₀_card⟩ := hlevels
    let S₀ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = 0)
    let Sₘ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = m)
    let Sj₀ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = j₀)
    have hS₀_ne : S₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall_dvd : ∀ i : Fin 4, 5 ∣ w i := by
        intro i
        have hei_ne : e i ≠ 0 := by
          intro h0
          have : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        rw [hw_decomp i]
        exact dvd_mul_of_dvd_left (dvd_pow_self 5 hei_ne) _
      have hdvd_gcd : 5 ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun i _ => hall_dvd i)
      rw [hgcd] at hdvd_gcd
      have := Nat.le_of_dvd zero_lt_one hdvd_gcd
      omega
    have hSₘ_ne : Sₘ.Nonempty := by
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨0, Finset.mem_univ 0⟩
      have he_max : e i_max = m := le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
      exact ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, he_max⟩⟩
    have hdisj_jm : Disjoint Sj₀ Sₘ := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; omega
    have hcard_Sj₀ : 3 ≤ Sj₀.card := by
      change (5 - 1) / 2 < Sj₀.card at hj₀_card
      omega
    have hcard_Sₘ : 1 ≤ Sₘ.card := Finset.card_pos.mpr hSₘ_ne
    have hsum_le : Sj₀.card + Sₘ.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_jm]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hSj₀_eq3 : Sj₀.card = 3 := by omega
    have hunion_univ : Sj₀ ∪ Sₘ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj_jm, Finset.card_fin]
      omega
    have hj₀_zero : j₀ = 0 := by
      obtain ⟨i₀, hi₀⟩ := hS₀_ne
      have hi₀_mem : i₀ ∈ Sj₀ ∪ Sₘ := by rw [hunion_univ]; exact Finset.mem_univ i₀
      have hei₀ : e i₀ = 0 := (Finset.mem_filter.mp hi₀).2
      rcases Finset.mem_union.mp hi₀_mem with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    subst hj₀_zero
    let emb := S₀.orderEmbOfFin hSj₀_eq3
    let d : Fin 3 → ℕ := fun a => w (emb a)
    have hd_not : ∀ a : Fin 3, ¬ (5 ∣ d a) := by
      intro a
      have hmem : emb a ∈ S₀ := Finset.orderEmbOfFin_mem S₀ hSj₀_eq3 a
      have he0 : e (emb a) = 0 := (Finset.mem_filter.mp hmem).2
      dsimp [d]
      rw [hw_decomp (emb a), he0, pow_zero, one_mul]
      exact hu_not (emb a)
    obtain ⟨lam, hlam_not, hlam_good⟩ := bs5_three_unit_runners hm_ge d hd_not
    refine prime_filtering_finish hp5 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
    intro i hlt
    have hi_in_union : i ∈ Sj₀ ∪ Sₘ := by rw [hunion_univ]; exact Finset.mem_univ i
    have hi_not_Sm : i ∉ Sₘ := by
      intro hm_in
      have := (Finset.mem_filter.mp hm_in).2
      omega
    have hi_in_S₀ : i ∈ S₀ := (Finset.mem_union.mp hi_in_union).resolve_right hi_not_Sm
    have hi_range : i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hi_in_S₀
    obtain ⟨a, ha⟩ := hi_range
    rw [← ha]
    exact hlam_good a

private lemma lrc_six_three_mult_seven (w : Fin 6 → ℕ) (hw : ∀ i : Fin 6, 0 < w i)
    (hdvd7 : ∃ i : Fin 6, 7 ∣ w i)
    (hcard3 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card = 3) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hp7 : Nat.Prime 7 := by decide
  have hex := fun i => exists_pow_mul_not_dvd (p := 7) (by decide) (w i) (hw i)
  let e : Fin 6 → ℕ := fun i => Classical.choose (hex i)
  let u : Fin 6 → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (7 ∣ u i) ∧ w i = 7 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (7 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_decomp : ∀ i, w i = 7 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm_ge : 1 ≤ m := by
    obtain ⟨i₀, hi₀⟩ := hdvd7
    have he_pos : 1 ≤ e i₀ := by
      rcases Nat.eq_zero_or_pos (e i₀) with h0 | hpos
      · exfalso
        rw [hw_decomp i₀, h0, pow_zero, one_mul] at hi₀
        exact hu_not i₀ hi₀
      · exact hpos
    exact le_trans he_pos (he_le i₀)
  let S₀ : Finset (Fin 6) := Finset.univ.filter (fun i => e i = 0)
  have hS₀_eq_sdiff : S₀ = Finset.univ \ (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)) := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro he0 hdvd
      rw [hw_decomp i, he0, pow_zero, one_mul] at hdvd
      exact hu_not i hdvd
    · intro hndvd
      rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
      · exact h0
      · exfalso
        apply hndvd
        rw [hw_decomp i]
        exact dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) _
  have hS₀_card : S₀.card = 3 := by
    rw [hS₀_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hcard3]
  let Sₘ : Finset (Fin 6) := Finset.univ.filter (fun i => e i = m)
  have hSₘ_ne : Sₘ.Nonempty := by
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨0, Finset.mem_univ 0⟩
    have he_max : e i_max = m := le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
    exact ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, he_max⟩⟩
  have hcard_Sₘ : 1 ≤ Sₘ.card := Finset.card_pos.mpr hSₘ_ne
  have hlevels : ∀ j < m, (Finset.univ.filter (fun i : Fin 6 => e i = j)).card ≤ (7 - 1) / 2 := by
    intro j hj_lt
    rcases eq_or_ne j 0 with rfl | hj0
    · change S₀.card ≤ (7 - 1) / 2
      omega
    · let Sj : Finset (Fin 6) := Finset.univ.filter (fun i => e i = j)
      have hdisj0j : Disjoint S₀ Sj := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; omega
      have hdisj_m : Disjoint (S₀ ∪ Sj) Sₘ := by
        rw [Finset.disjoint_left]
        intro i hi_u hi_m
        have hem : e i = m := (Finset.mem_filter.mp hi_m).2
        rcases Finset.mem_union.mp hi_u with hi0 | hij
        · have := (Finset.mem_filter.mp hi0).2; omega
        · have := (Finset.mem_filter.mp hij).2; omega
      have htot : S₀.card + Sj.card + Sₘ.card ≤ 6 := by
        rw [← Finset.card_union_of_disjoint hdisj0j, ← Finset.card_union_of_disjoint hdisj_m]
        exact le_trans (Finset.card_le_univ _) (by simp)
      change Sj.card ≤ (7 - 1) / 2
      omega
  have h7_cast : (((6 + 1 : ℕ) : ℝ)) = (7 : ℝ) := by norm_num
  rw [h7_cast]
  obtain ⟨lam, hlam_not, hstep⟩ := prime_filtering_step hp7 (by decide) hm_ge e u hu_not hlevels m le_rfl
  refine prime_filtering_finish hp7 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
  intro i hlt
  rw [hw_decomp i]
  exact hstep i (by omega) hlt

/- ### Module 3: Generalized Prime-Multiplicity Shift Sieve & Universal Bounds -/

private lemma strictMono_gap_bound {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ℝ) {δ : ℝ}
    (hgap : ∀ i j : Fin r, i < j → δ ≤ f j - f i) :
    ((r - 1 : ℕ) : ℝ) * δ ≤ f ⟨r - 1, by omega⟩ - f ⟨0, by omega⟩ := by
  have hind : ∀ m : ℕ, (hm : m < r) → (m : ℝ) * δ ≤ f ⟨m, hm⟩ - f ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm1
      have hm : m < r := by omega
      have h1 := ih hm
      have hlt : (⟨m, hm⟩ : Fin r) < ⟨m + 1, hm1⟩ := Fin.mk_lt_mk.mpr (by omega)
      have h2 := hgap ⟨m, hm⟩ ⟨m + 1, hm1⟩ hlt
      push_cast
      linarith
  exact hind (r - 1) (by omega)

private lemma lrc_nat_prime_multiplicity_sieve {k q m₀ : ℕ} (hk : 3 ≤ k) (hq : Nat.Prime q)
    (hm₀_ge : 1 ≤ m₀)
    (hcap : (k - m₀) * (1 + (2 * q - 1) / (k + 1)) < q)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w) (hgcd : Finset.univ.gcd w = 1)
    (hmult : m₀ ≤ (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let Mset : Finset (Fin k) := Finset.univ.filter (fun i => q ∣ w i)
  have hM_lt : Mset.card < k := by
    by_contra hge
    have heq_univ : Mset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_fin]; omega
    have hdvd_all : ∀ i : Fin k, q ∣ w i := by
      intro i
      have : i ∈ Mset := by rw [heq_univ]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    have hdvd_gcd : q ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun i _ => hdvd_all i)
    rw [hgcd] at hdvd_gcd
    have := Nat.le_of_dvd zero_lt_one hdvd_gcd
    omega
  let m_div : ℕ := Mset.card
  have hm_ge : 1 ≤ m_div := le_trans hm₀_ge hmult
  let embM := Mset.orderEmbOfFin rfl
  let u_sub : Fin m_div → ℕ := fun j => w (embM j)
  have hu_pos : ∀ j, 0 < u_sub j := fun j => hw (embM j)
  have hu_mono : StrictMono u_sub := hmono.comp embM.strictMono
  obtain ⟨t₀, ht₀_nonneg, ht₀⟩ := h_smaller m_div hm_ge hM_lt u_sub hu_pos hu_mono
  let candT : Fin q → ℝ := fun s => t₀ + (s.val : ℝ) / (q : ℝ)
  let badShifts : Fin k → Finset (Fin q) := fun i =>
    Finset.univ.filter (fun s : Fin q =>
      dist ((candT s * (w i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ))
  have hbad_per_runner : ∀ i ∈ Finset.univ \ Mset,
      (badShifts i).card ≤ 1 + (2 * q - 1) / (k + 1) := by
    intro i hi_sdiff
    have hi_not_dvd : ¬ (q ∣ w i) := by
      intro hdvd
      exact (Finset.mem_sdiff.mp hi_sdiff).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdvd⟩)
    by_cases hemp : (badShifts i) = ∅
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hne_bad : (badShifts i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let xFn : Fin q → ℝ := fun s =>
        candT s * (w i : ℝ) - (round (candT s * (w i : ℝ)) : ℝ)
      have hx_lt : ∀ s ∈ badShifts i, |xFn s| < 1 / ((k + 1 : ℕ) : ℝ) := by
        intro s hs
        have hlt := (Finset.mem_filter.mp hs).2
        rw [dist_zero_right, UnitAddCircle.norm_eq] at hlt
        exact hlt
      have hx_sep : ∀ s₁ s₂ : Fin q, s₁ ≠ s₂ → 1 / (q : ℝ) ≤ |xFn s₁ - xFn s₂| := by
        intro s₁ s₂ hs_ne
        let Z : ℤ := ((s₁.val : ℤ) - (s₂.val : ℤ)) * (w i : ℤ) -
          (q : ℤ) * (round (candT s₁ * (w i : ℝ)) - round (candT s₂ * (w i : ℝ)))
        have hZ_real : (q : ℝ) * (xFn s₁ - xFn s₂) = (Z : ℝ) := by
          dsimp [xFn, candT, Z]
          push_cast
          field_simp [ne_of_gt hq_pos]
          ring
        have hZ_ne : Z ≠ 0 := by
          intro hZ0
          have heq_z : ((s₁.val : ℤ) - (s₂.val : ℤ)) * (w i : ℤ) =
              (q : ℤ) * (round (candT s₁ * (w i : ℝ)) - round (candT s₂ * (w i : ℝ))) :=
            sub_eq_zero.mp hZ0
          have habs_eq := congr_arg Int.natAbs heq_z
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs_eq
          have hdvd_mul : q ∣ ((s₁.val : ℤ) - (s₂.val : ℤ)).natAbs * w i :=
            ⟨_, habs_eq⟩
          have hdvd_diff : q ∣ ((s₁.val : ℤ) - (s₂.val : ℤ)).natAbs :=
            (hq.dvd_mul.mp hdvd_mul).resolve_right hi_not_dvd
          have hval_ne : s₁.val ≠ s₂.val := fun hv => hs_ne (Fin.ext hv)
          have h1 := s₁.isLt
          have h2 := s₂.isLt
          have hdiff_pos : 0 < ((s₁.val : ℤ) - (s₂.val : ℤ)).natAbs := by omega
          have hdiff_lt : ((s₁.val : ℤ) - (s₂.val : ℤ)).natAbs < q := by omega
          have := Nat.le_of_dvd hdiff_pos hdvd_diff
          omega
        have hZ_abs : (1 : ℝ) ≤ |(Z : ℝ)| := by
          have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
          exact_mod_cast this
        rw [← hZ_real, abs_mul, abs_of_pos hq_pos] at hZ_abs
        rw [div_le_iff₀ hq_pos]
        linarith
      have hx_inj : Set.InjOn xFn (badShifts i) := by
        intro s₁ _ s₂ _ heq
        by_contra hne
        have hsep := hx_sep s₁ s₂ hne
        rw [heq, sub_self, abs_zero] at hsep
        have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
        linarith
      let imgX : Finset ℝ := (badShifts i).image xFn
      let r : ℕ := imgX.card
      have hr_eq : r = (badShifts i).card := Finset.card_image_of_injOn hx_inj
      have hr_ge : 1 ≤ r := by rw [hr_eq]; exact Finset.card_pos.mpr hne_bad
      let embX := imgX.orderEmbOfFin rfl
      have hgap : ∀ a b : Fin r, a < b → 1 / (q : ℝ) ≤ embX b - embX a := by
        intro a b hab
        have ha_mem : embX a ∈ imgX := Finset.orderEmbOfFin_mem imgX rfl a
        have hb_mem : embX b ∈ imgX := Finset.orderEmbOfFin_mem imgX rfl b
        obtain ⟨s₁, _, hs₁⟩ := Finset.mem_image.mp ha_mem
        obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp hb_mem
        have hab_lt : embX a < embX b := embX.strictMono hab
        have hs_ne : s₁ ≠ s₂ := fun h => by rw [h, hs₂] at hs₁; linarith
        have hsep := hx_sep s₂ s₁ hs_ne.symm
        rw [hs₁, hs₂, abs_of_pos (sub_pos.mpr hab_lt)] at hsep
        exact hsep
      have htele := strictMono_gap_bound hr_ge embX hgap
      have h0_mem : embX ⟨0, by omega⟩ ∈ imgX := Finset.orderEmbOfFin_mem imgX rfl ⟨0, by omega⟩
      have hlast_mem : embX ⟨r - 1, by omega⟩ ∈ imgX :=
        Finset.orderEmbOfFin_mem imgX rfl ⟨r - 1, by omega⟩
      obtain ⟨s_lo, hs_lo_mem, hs_lo_eq⟩ := Finset.mem_image.mp h0_mem
      obtain ⟨s_hi, hs_hi_mem, hs_hi_eq⟩ := Finset.mem_image.mp hlast_mem
      have hlo_bound := (abs_lt.mp (hx_lt s_lo hs_lo_mem)).1
      have hhi_bound := (abs_lt.mp (hx_lt s_hi hs_hi_mem)).2
      rw [hs_lo_eq] at hlo_bound
      rw [hs_hi_eq] at hhi_bound
      have hspan_lt : embX ⟨r - 1, by omega⟩ - embX ⟨0, by omega⟩ < 2 / ((k + 1 : ℕ) : ℝ) := by
        have : 2 / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) - (-(1 / ((k + 1 : ℕ) : ℝ))) := by ring
        linarith
      have hr_ineq_real : ((r - 1 : ℕ) : ℝ) * (1 / (q : ℝ)) < 2 / ((k + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt htele hspan_lt
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul_real : ((r - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) < 2 * (q : ℝ) := by
        rw [mul_one_div, div_lt_div_iff₀ hq_pos hk1_pos] at hr_ineq_real
        linarith
      have hmul_nat : (r - 1) * (k + 1) < 2 * q := by exact_mod_cast hmul_real
      have hmul_le : (r - 1) * (k + 1) ≤ 2 * q - 1 := by omega
      have hdiv_le : r - 1 ≤ (2 * q - 1) / (k + 1) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr hmul_le
      rw [← hr_eq]
      omega
  let allBad : Finset (Fin q) := (Finset.univ \ Mset).biUnion badShifts
  have hallBad_lt : allBad.card < q := by
    have hsdiff_card : (Finset.univ \ Mset).card = k - m_div := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Mset), Finset.card_fin]
    have hsub_le : k - m_div ≤ k - m₀ := Nat.sub_le_sub_left hmult k
    calc
      allBad.card ≤ ∑ i ∈ Finset.univ \ Mset, (badShifts i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.univ \ Mset, (1 + (2 * q - 1) / (k + 1)) :=
        Finset.sum_le_sum hbad_per_runner
      _ = (k - m_div) * (1 + (2 * q - 1) / (k + 1)) := by
        rw [Finset.sum_const, hsdiff_card, smul_eq_mul]
      _ ≤ (k - m₀) * (1 + (2 * q - 1) / (k + 1)) := Nat.mul_le_mul_right _ hsub_le
      _ < q := hcap
  have hexists_s : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin q)) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_fin] at hcard
    omega
  obtain ⟨s₀, hs₀⟩ := hexists_s
  have hs₀_not_bad : s₀ ∉ allBad := (Finset.mem_sdiff.mp hs₀).2
  refine ⟨candT s₀, by dsimp [candT]; positivity, fun i => ?_⟩
  by_cases hiM : i ∈ Mset
  · have hq_dvd : q ∣ w i := (Finset.mem_filter.mp hiM).2
    let w_div : ℕ := w i / q
    have hw_mul : q * w_div = w i := Nat.mul_div_cancel' hq_dvd
    have hw_real : (q : ℝ) * (w_div : ℝ) = (w i : ℝ) := by exact_mod_cast hw_mul
    let prodReal : ℝ := candT s₀ * (w i : ℝ)
    let baseReal : ℝ := t₀ * (w i : ℝ)
    have hmk_eq : (prodReal : UnitAddCircle) = (baseReal : UnitAddCircle) := by
      have hsplit : prodReal = baseReal + (((s₀.val * w_div : ℕ) : ℤ) : ℝ) := by
        dsimp [prodReal, baseReal, candT]
        rw [← hw_real]
        push_cast
        field_simp [ne_of_gt hq_pos]
      rw [hsplit, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
    change dist (prodReal : UnitAddCircle) 0 ≥ _
    rw [hmk_eq]
    have hi_range : i ∈ Set.range embM := by
      rw [Finset.range_orderEmbOfFin]
      exact hiM
    obtain ⟨j, hj⟩ := hi_range
    have hbase_eq : baseReal = t₀ * (u_sub j : ℝ) := by
      dsimp [baseReal, u_sub]
      rw [hj]
    have hm_le : ((m_div + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m_div + 1 ≤ k + 1)
    have hdist_sub : dist ((baseReal : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m_div + 1 : ℕ) : ℝ) := by
      rw [hbase_eq]
      exact ht₀ j
    exact le_trans (one_div_le_one_div_of_le (by positivity) hm_le) hdist_sub
  · have hi_sdiff : i ∈ Finset.univ \ Mset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiM⟩
    have hs_not_i : s₀ ∉ badShifts i :=
      fun h => hs₀_not_bad (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, h⟩)
    have hnot_lt : ¬ (dist ((candT s₀ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ)) :=
      fun hlt => hs_not_i (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hlt⟩)
    exact le_of_not_gt hnot_lt

private lemma odd_prime_cap_le {k q : ℕ} (hk : 5 ≤ k) (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (k - (k - 2)) * (1 + (2 * q - 1) / (k + 1)) < q := by
  have hsub : k - (k - 2) = 2 := by omega
  have hdiv_le : (2 * q - 1) / (k + 1) ≤ (2 * q - 1) / 6 :=
    Nat.div_le_div_left (by omega : 6 ≤ k + 1) (by decide : 0 < 6)
  have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
  rw [hsub]
  omega

private lemma prime_ge_seven_cap_le {k q : ℕ} (hk : 7 ≤ k) (hq : Nat.Prime q) (hq7 : 7 ≤ q) :
    (k - (k - 3)) * (1 + (2 * q - 1) / (k + 1)) < q := by
  have hsub : k - (k - 3) = 3 := by omega
  have hdiv_le : (2 * q - 1) / (k + 1) ≤ (2 * q - 1) / 8 :=
    Nat.div_le_div_left (by omega : 8 ≤ k + 1) (by decide : 0 < 8)
  have hq9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide)
  rw [hsub]
  omega

/- ### Module 4: Zero-`def` Malikiosis-Santos-Schymura GCD-Sum Bound -/

private lemma mss_gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  · exact GCDMonoid.dvd_gcd (Nat.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)

private lemma finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd w : ℕ) : ℤ) = ∑ i ∈ s, c i * (w i : ℤ) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | cons a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_cons, mss_gcd_eq_nat_gcd]
    let A := Nat.gcdA (w a) (s.gcd w)
    let B := Nat.gcdB (w a) (s.gcd w)
    refine ⟨fun i => if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_cons]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ s, (if x = a then A else B * c x) * (w x : ℤ) =
        B * ∑ x ∈ s, c x * (w x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => has (h ▸ hx)
      rw [if_neg hne, mul_assoc]
    rw [hsum, ← hc]
    have hbez := Nat.gcd_eq_gcd_ab (w a) (s.gcd w)
    linarith

private lemma exists_short_nonproportional_vec {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (hsum : (Nat.choose (k + 1) 2) ^ (k - 1) <
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) :
    ∃ (q : Fin k → ℤ) (β : ℝ),
      (¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) ∧
      (∀ i : Fin k, |(q i : ℝ) + β * (w i : ℝ)| ≤ 2 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  obtain ⟨c, hc0⟩ := finset_gcd_bezout (Finset.univ : Finset (Fin k)) w
  rw [hgcd] at hc0
  have hc : ∑ i : Fin k, c i * (w i : ℤ) = 1 := hc0.symm
  let ℓ : ℕ := Nat.choose (k + 1) 2
  have hℓ_two : 2 * ℓ = k * (k + 1) := two_mul_choose_two k
  have hk_mul_pos : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have hℓ_pos : 0 < ℓ := by omega
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
  let bLin : (Fin k → ZMod ℓ) → ZMod ℓ := fun y => ∑ i : Fin k, (c i : ZMod ℓ) * y i
  have hbLin_w : bLin (fun i => (w i : ZMod ℓ)) = 1 := by
    have h := congr_arg (Int.cast : ℤ → ZMod ℓ) hc
    simpa [bLin, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h
  have hbLin_add : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i + t * (w i : ZMod ℓ)) = bLin y + t := by
    intro y t
    dsimp [bLin]
    have h1 : ∑ i : Fin k, (c i : ZMod ℓ) * (y i + t * (w i : ZMod ℓ)) =
        (∑ i : Fin k, (c i : ZMod ℓ) * y i) +
        t * (∑ i : Fin k, (c i : ZMod ℓ) * (w i : ZMod ℓ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    change bLin y + t * bLin (fun i => (w i : ZMod ℓ)) = bLin y + t
    rw [hbLin_w, mul_one]
  have hbLin_sub : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i - t * (w i : ZMod ℓ)) = bLin y - t := by
    intro y t
    have h := hbLin_add y (-t)
    simpa [sub_eq_add_neg, neg_mul] using h
  let kerEquiv : { u : Fin k → ZMod ℓ // bLin u = 0 } × ZMod ℓ ≃ (Fin k → ZMod ℓ) :=
    { toFun := fun p i => p.1.1 i + p.2 * (w i : ZMod ℓ)
      invFun := fun y => (⟨fun i => y i - bLin y * (w i : ZMod ℓ), by
        rw [hbLin_sub, sub_self]⟩, bLin y)
      left_inv := by
        rintro ⟨⟨u, hu⟩, t⟩
        have hL : bLin (fun i => u i + t * (w i : ZMod ℓ)) = t := by
          rw [hbLin_add, hu, zero_add]
        ext i
        · dsimp; rw [hL]; ring
        · dsimp; exact hL
      right_inv := by
        intro y; ext i; dsimp; ring }
  have hcard_ker : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } = ℓ ^ (k - 1) := by
    have hcard := Fintype.card_congr kerEquiv
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hk_eq : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hk_eq] at hcard
    exact Nat.mul_right_cancel hℓ_pos hcard
  let NP : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let Idx : Type := Σ S : { S : Finset (Fin k) // S ∈ NP }, Fin (S.1.gcd w)
  have hcard_idx : Fintype.card Idx = ∑ S ∈ NP, S.gcd w := by
    dsimp [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach NP (fun S => S.gcd w)
  have hsub_ne : ∀ {S : Finset (Fin k)}, S ∈ NP → S.Nonempty :=
    fun hS => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hsub_gcd_pos : ∀ {S : Finset (Fin k)}, S ∈ NP → 0 < S.gcd w := by
    intro S hS
    obtain ⟨i₀, hi₀⟩ := hsub_ne hS
    have hdvd : S.gcd w ∣ w i₀ := Finset.gcd_dvd hi₀
    rcases Nat.eq_zero_or_pos (S.gcd w) with h0 | hpos
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (Nat.ne_of_gt (hw i₀))
    · exact hpos
  let alphaVal : Idx → ℝ := fun x => (x.2.val : ℝ) / ((x.1.1.gcd w : ℕ) : ℝ)
  have halpha_nonneg : ∀ x : Idx, 0 ≤ alphaVal x := fun x => by dsimp [alphaVal]; positivity
  have halpha_lt_one : ∀ x : Idx, alphaVal x < 1 := by
    intro x
    dsimp [alphaVal]
    have hg : (0 : ℝ) < ((x.1.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    rw [div_lt_one hg]
    exact Nat.cast_lt.mpr x.2.isLt
  let zVec : Idx → Fin k → ℤ := fun x i =>
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    if i ∈ x.1.1 then - ((x.2.val : ℤ) * (q_div : ℤ))
    else ⌊(1 : ℝ) - alphaVal x * (w i : ℝ)⌋
  have hz_mem : ∀ (x : Idx) {i : Fin k}, i ∈ x.1.1 →
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 := by
    intro x i hi
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    have hz : zVec x i = - ((x.2.val : ℤ) * (q_div : ℤ)) := by simp [zVec, hi, g, q_div]
    have hdvd : g ∣ w i := Finset.gcd_dvd hi
    have hmul : q_div * g = w i := Nat.div_mul_cancel hdvd
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    have hmul_real : (q_div : ℝ) * (g : ℝ) = (w i : ℝ) := by exact_mod_cast hmul
    have ha : alphaVal x = (x.2.val : ℝ) / (g : ℝ) := rfl
    rw [hz, ha, ← hmul_real]
    push_cast
    field_simp [ne_of_gt hg_pos]
    ring
  have hz_not_mem : ∀ (x : Idx) {i : Fin k}, i ∉ x.1.1 →
      0 < (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i hi
    dsimp [zVec]
    simp only [hi, ↓reduceIte]
    have h1 := Int.sub_one_lt_floor ((1 : ℝ) - alphaVal x * (w i : ℝ))
    have h2 := Int.floor_le ((1 : ℝ) - alphaVal x * (w i : ℝ))
    constructor <;> linarith
  have hz_Icc : ∀ (x : Idx) (i : Fin k),
      0 ≤ (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i
    by_cases hi : i ∈ x.1.1
    · rw [hz_mem x hi]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨hpos, hle⟩ := hz_not_mem x hi; exact ⟨le_of_lt hpos, hle⟩
  have hz_zero_iff : ∀ (x : Idx) (i : Fin k),
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 ↔ i ∈ x.1.1 := by
    intro x i
    constructor
    · intro h0
      by_contra hi
      have hpos := (hz_not_mem x hi).1
      linarith
    · exact hz_mem x
  have hz_inj : ∀ {x₁ x₂ : Idx} {m : ℤ},
      (∀ i : Fin k, zVec x₁ i - zVec x₂ i = m * (w i : ℤ)) → x₁ = x₂ := by
    intro x₁ x₂ m hmod
    obtain ⟨i₁, hi₁⟩ := hsub_ne x₁.1.2
    obtain ⟨i₂, hi₂⟩ := hsub_ne x₂.1.2
    have hm_le : (m : ℝ) ≤ alphaVal x₂ - alphaVal x₁ := by
      have hz1 := hz_mem x₁ hi₁
      have hz2 := (hz_Icc x₂ i₁).1
      have hdiff : (zVec x₁ i₁ : ℝ) - (zVec x₂ i₁ : ℝ) = (m : ℝ) * (w i₁ : ℝ) := by
        exact_mod_cast hmod i₁
      have hw1 : (0 : ℝ) < (w i₁ : ℝ) := Nat.cast_pos.mpr (hw i₁)
      have hprod : 0 ≤ (alphaVal x₂ - alphaVal x₁ - (m : ℝ)) * (w i₁ : ℝ) := by linarith
      have hnonneg : 0 ≤ alphaVal x₂ - alphaVal x₁ - (m : ℝ) :=
        nonneg_of_mul_nonneg_left hprod hw1
      linarith
    have hm_ge : alphaVal x₂ - alphaVal x₁ ≤ (m : ℝ) := by
      have hz2 := hz_mem x₂ hi₂
      have hz1 := (hz_Icc x₁ i₂).1
      have hdiff : (zVec x₁ i₂ : ℝ) - (zVec x₂ i₂ : ℝ) = (m : ℝ) * (w i₂ : ℝ) := by
        exact_mod_cast hmod i₂
      have hw2 : (0 : ℝ) < (w i₂ : ℝ) := Nat.cast_pos.mpr (hw i₂)
      have hprod : 0 ≤ ((m : ℝ) - (alphaVal x₂ - alphaVal x₁)) * (w i₂ : ℝ) := by linarith
      have hnonneg : 0 ≤ (m : ℝ) - (alphaVal x₂ - alphaVal x₁) :=
        nonneg_of_mul_nonneg_left hprod hw2
      linarith
    have hm_eq : (m : ℝ) = alphaVal x₂ - alphaVal x₁ := le_antisymm hm_le hm_ge
    have ha1_0 := halpha_nonneg x₁
    have ha1_1 := halpha_lt_one x₁
    have ha2_0 := halpha_nonneg x₂
    have ha2_1 := halpha_lt_one x₂
    have hm_gt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_gt_int : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm_lt_int : m < 1 := Int.cast_lt.mp hm_lt
    have hm0 : m = 0 := by omega
    have halpha : alphaVal x₁ = alphaVal x₂ := by
      rw [hm0, Int.cast_zero] at hm_eq
      linarith
    have hz_eq : ∀ i : Fin k, zVec x₁ i = zVec x₂ i := by
      intro i
      have h := hmod i
      rw [hm0, zero_mul, sub_eq_zero] at h
      exact h
    have hS_eq : x₁.1 = x₂.1 := by
      apply Subtype.ext
      ext i
      rw [← hz_zero_iff x₁ i, ← hz_zero_iff x₂ i, hz_eq i, halpha]
    rcases x₁ with ⟨S₁, r₁⟩
    rcases x₂ with ⟨S₂, r₂⟩
    dsimp at hS_eq
    subst hS_eq
    congr 1
    apply Fin.ext
    dsimp [alphaVal] at halpha
    have hg_pos : (0 : ℝ) < ((S₁.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos S₁.2)
    have hr_real : (r₁.val : ℝ) = (r₂.val : ℝ) := (div_left_inj' (ne_of_gt hg_pos)).mp halpha
    exact_mod_cast hr_real
  let proj : Idx → { u : Fin k → ZMod ℓ // bLin u = 0 } :=
    fun x => (kerEquiv.symm (fun i => (zVec x i : ZMod ℓ))).1
  have hcard_lt : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } < Fintype.card Idx := by
    rw [hcard_ker, hcard_idx]
    exact hsum
  obtain ⟨x₁, x₂, hne, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard_lt
  let y₁ : Fin k → ZMod ℓ := fun i => (zVec x₁ i : ZMod ℓ)
  let y₂ : Fin k → ZMod ℓ := fun i => (zVec x₂ i : ZMod ℓ)
  let t_mod : ZMod ℓ := bLin y₁ - bLin y₂
  let m : ℤ := (t_mod.val : ℤ)
  have hdvd : ∀ i : Fin k, (ℓ : ℤ) ∣ (zVec x₁ i - zVec x₂ i - m * (w i : ℤ)) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h_eq_i := congr_fun (congr_arg Subtype.val hproj) i
    dsimp [proj, kerEquiv] at h_eq_i
    have ht_cast : (m : ZMod ℓ) = t_mod := by
      dsimp [m]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [ht_cast]
    dsimp [t_mod, y₁, y₂]
    linear_combination h_eq_i
  let q : Fin k → ℤ := fun i => Classical.choose (hdvd i)
  have hq_spec : ∀ i : Fin k, zVec x₁ i - zVec x₂ i - m * (w i : ℤ) = (ℓ : ℤ) * q i :=
    fun i => Classical.choose_spec (hdvd i)
  have hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ) := by
    rintro ⟨γ, hγ⟩
    have hreal : ∀ i : Fin k,
        (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) = ((m : ℝ) + (ℓ : ℝ) * γ) * (w i : ℝ) := by
      intro i
      have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
          (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
      rw [hγ i] at hi
      linarith
    let m' : ℤ := ∑ i : Fin k, c i * (zVec x₁ i - zVec x₂ i)
    have hm'_real : (m' : ℝ) = (m : ℝ) + (ℓ : ℝ) * γ := by
      dsimp [m']
      push_cast
      have hsum_eq : ∑ i : Fin k, (c i : ℝ) * ((zVec x₁ i : ℝ) - (zVec x₂ i : ℝ)) =
          ((m : ℝ) + (ℓ : ℝ) * γ) * ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hreal i]
        ring
      have hc_real : ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) = 1 := by exact_mod_cast hc
      rw [hsum_eq, hc_real, mul_one]
    have hmod_m' : ∀ i : Fin k, zVec x₁ i - zVec x₂ i = m' * (w i : ℤ) := by
      intro i
      have hi := hreal i
      rw [← hm'_real] at hi
      exact_mod_cast hi
    exact hne (hz_inj hmod_m')
  let β : ℝ := (alphaVal x₁ - alphaVal x₂ + (m : ℝ)) / (ℓ : ℝ)
  refine ⟨q, β, hnot_prop, ?_⟩
  intro i
  have hℓ_real_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hℓ_real_eq : (ℓ : ℝ) = ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by
    have h2 : (2 : ℝ) * (ℓ : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hℓ_two
    linarith
  have hlin : (ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ)) =
      ((zVec x₁ i : ℝ) + alphaVal x₁ * (w i : ℝ)) -
      ((zVec x₂ i : ℝ) + alphaVal x₂ * (w i : ℝ)) := by
    have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
        (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
    dsimp [β]
    field_simp [ne_of_gt hℓ_real_pos]
    linarith
  obtain ⟨hz1_0, hz1_1⟩ := hz_Icc x₁ i
  obtain ⟨hz2_0, hz2_1⟩ := hz_Icc x₂ i
  have habs_mul : |(ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ))| ≤ 1 := by
    rw [hlin, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hℓ_real_pos] at habs_mul
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [hℓ_real_eq] at habs_mul
  rw [le_div_iff₀ hk_pos]
  linarith

private lemma exists_merged_speeds {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hmono : StrictMono w) {q : Fin k → ℤ}
    (hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) :
    ∃ (Δw Δq : ℤ) (m : ℕ) (u : Fin m → ℕ),
      1 ≤ m ∧ m < k ∧ (∀ j : Fin m, 0 < u j) ∧ StrictMono u ∧
      ∀ i : Fin k, ∃ j : Fin m, |q i * Δw - (w i : ℤ) * Δq| = (u j : ℤ) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ratio : Fin k → ℝ := fun i => (q i : ℝ) / (w i : ℝ)
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ ratio huniv_ne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ ratio huniv_ne
  have hlt_ratio : ratio i_min < ratio i_max := by
    rcases lt_or_eq_of_le (hmin i_max (Finset.mem_univ _)) with hlt | heq
    · exact hlt
    · exfalso
      apply hnot_prop
      refine ⟨ratio i_min, fun i => ?_⟩
      have hi_ge := hmin i (Finset.mem_univ _)
      have hi_le := hmax i (Finset.mem_univ _)
      have hi_eq : ratio i = ratio i_min := by linarith
      dsimp [ratio] at hi_eq
      have hwi : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
      exact (div_eq_iff (ne_of_gt hwi)).mp hi_eq
  have hne_idx : i_min ≠ i_max := fun h => by rw [h] at hlt_ratio; exact lt_irrefl _ hlt_ratio
  let a : Fin k := if i_min < i_max then i_min else i_max
  let b : Fin k := if i_min < i_max then i_max else i_min
  have hab_lt : a < b := by
    dsimp [a, b]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne_idx.symm
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  have hwa_lt_wb : w a < w b := hmono hab_lt
  let Δw : ℤ := (w b : ℤ) - (w a : ℤ)
  let Δq : ℤ := q b - q a
  have hΔw_pos : (0 : ℝ) < (Δw : ℝ) := by
    dsimp [Δw]
    push_cast
    exact sub_pos.mpr (Nat.cast_lt.mpr hwa_lt_wb)
  have hdet_ne : ∀ i : Fin k, q i * Δw - (w i : ℤ) * Δq ≠ 0 := by
    intro i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
    have hwa_pos : (0 : ℝ) < (w a : ℝ) := Nat.cast_pos.mpr (hw a)
    have hwb_pos : (0 : ℝ) < (w b : ℝ) := Nat.cast_pos.mpr (hw b)
    have hreal_ne : (q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ) ≠ 0 := by
      by_cases hcond : i_min < i_max
      · have ha_eq : a = i_min := if_pos hcond
        have hb_eq : b = i_max := if_pos hcond
        have hi_le : ratio i ≤ ratio b := by rw [hb_eq]; exact hmax i (Finset.mem_univ _)
        have ha_lt_b : ratio a < ratio b := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_le ha_lt_b
        rw [div_lt_div_iff₀ hwa_pos hwb_pos] at ha_lt_b
        rw [div_le_div_iff₀ hwi_pos hwb_pos] at hi_le
        have h1 : (q i : ℝ) * (w b : ℝ) ≤ (q b : ℝ) * (w i : ℝ) := hi_le
        have h2 : (q a : ℝ) * (w b : ℝ) < (q b : ℝ) * (w a : ℝ) := ha_lt_b
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) < 0 := by
          calc
            ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ)
              = ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by ring
            _ < 0 := by
              have hterm1 : ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              have hterm2 : (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) < 0 :=
                mul_neg_of_pos_of_neg hwi_pos (by linarith)
              linarith
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
      · have ha_eq : a = i_max := if_neg hcond
        have hb_eq : b = i_min := if_neg hcond
        have hi_ge : ratio b ≤ ratio i := by rw [hb_eq]; exact hmin i (Finset.mem_univ _)
        have hb_lt_a : ratio b < ratio a := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_ge hb_lt_a
        rw [div_lt_div_iff₀ hwb_pos hwa_pos] at hb_lt_a
        rw [div_le_div_iff₀ hwb_pos hwi_pos] at hi_ge
        have h1 : (q b : ℝ) * (w i : ℝ) ≤ (q i : ℝ) * (w b : ℝ) := hi_ge
        have h2 : (q b : ℝ) * (w a : ℝ) < (q a : ℝ) * (w b : ℝ) := hb_lt_a
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : 0 < ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by
          calc
            0 < ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by
              have hterm1 : 0 ≤ ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2 : 0 < (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) :=
                mul_pos hwi_pos (by linarith)
              linarith
            _ = ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by ring
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
    intro hzero
    apply hreal_ne
    exact_mod_cast hzero
  have hdet_ab : q a * Δw - (w a : ℤ) * Δq = q b * Δw - (w b : ℤ) * Δq := by
    dsimp [Δw, Δq]
    ring
  let D : Fin k → ℕ := fun i => (q i * Δw - (w i : ℤ) * Δq).natAbs
  let U : Finset ℕ := (Finset.univ.erase b).image D
  have ha_mem_erase : a ∈ Finset.univ.erase b :=
    Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩
  have hU_nonempty : U.Nonempty := ⟨D a, Finset.mem_image_of_mem D ha_mem_erase⟩
  let m : ℕ := U.card
  have hm_ge : 1 ≤ m := Finset.card_pos.mpr hU_nonempty
  have hm_lt : m < k := by
    calc
      m ≤ (Finset.univ.erase b).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      _ < k := by omega
  let emb := U.orderEmbOfFin rfl
  let u : Fin m → ℕ := fun j => emb j
  have hu_mono : StrictMono u := emb.strictMono
  have hu_pos : ∀ j : Fin m, 0 < u j := by
    intro j
    have hj_mem : u j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hj_mem
    rw [← hi_eq]
    exact Int.natAbs_pos.mpr (hdet_ne i)
  refine ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, ?_⟩
  intro i
  have hDi_mem : D i ∈ U := by
    by_cases hib : i = b
    · subst hib
      have hDa_eq : D b = D a := by
        dsimp [D]
        rw [hdet_ab]
      rw [hDa_eq]
      exact Finset.mem_image_of_mem D ha_mem_erase
    · exact Finset.mem_image_of_mem D (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)
  have hDi_range : D i ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hDi_mem
  obtain ⟨j, hj⟩ := hDi_range
  refine ⟨j, ?_⟩
  have hcast : ((D i : ℕ) : ℤ) = |q i * Δw - (w i : ℤ) * Δq| := Int.natCast_natAbs _
  rw [← hcast, ← hj]

private lemma mss_gcd_sum_reduction (k : ℕ) (hk : 3 ≤ k) (w : Fin k → ℕ)
    (hw : ∀ i : Fin k, 0 < w i) (hmono : StrictMono w) (hgcd : Finset.univ.gcd w = 1)
    (hsum : (Nat.choose (k + 1) 2) ^ (k - 1) <
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨q, β, hnot_prop, hshort⟩ := exists_short_nonproportional_vec hk hw hgcd hsum
  obtain ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, hu_cover⟩ :=
    exists_merged_speeds hk hw hmono hnot_prop
  obtain ⟨τ, hτ_nonneg, hτ⟩ := h_smaller m hm_ge hm_lt u hu_pos hu_mono
  let s : ℝ := τ * (Δw : ℝ)
  let t₀ : ℝ := -τ * (Δq : ℝ)
  let sqReal : Fin k → ℝ := fun i => s * (q i : ℝ) + t₀ * (w i : ℝ)
  have hdist_sq : ∀ i : Fin k,
      dist ((sqReal i : ℝ) : UnitAddCircle) 0 ≥ 1 / (k : ℝ) := by
    intro i
    obtain ⟨j, hj⟩ := hu_cover i
    have hj_real : |(q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)| = (u j : ℝ) := by
      exact_mod_cast hj
    have hexpr : sqReal i = τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)) := by
      dsimp [sqReal, s, t₀]
      ring
    have habs_tau : |τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ))| = τ * (u j : ℝ) := by
      rw [abs_mul, abs_of_nonneg hτ_nonneg, hj_real]
    rw [hexpr, ← unitAddCircle_dist_abs_single, habs_tau]
    have hm_le_k : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      dist ((τ * (u j : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := hτ j
      _ ≥ 1 / (k : ℝ) := one_div_le_one_div_of_le hm_pos hm_le_k
  let z_s : ℤ := ⌊s + 1 / 2⌋
  let θ : ℝ := (z_s : ℝ) - s
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ, z_s]
    rw [abs_le]
    have h1 := Int.sub_one_lt_floor (s + 1 / 2)
    have h2 := Int.floor_le (s + 1 / 2)
    constructor <;> linarith
  let t₁ : ℝ := t₀ + θ * β
  let t : ℝ := |t₁|
  refine ⟨t, abs_nonneg t₁, ?_⟩
  intro i
  have ht_abs : dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 =
      dist ((t₁ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := by
    dsimp [t]
    have hw_abs : |(w i : ℝ)| = (w i : ℝ) := abs_of_pos (Nat.cast_pos.mpr (hw i))
    have hmul : |t₁| * (w i : ℝ) = |t₁ * (w i : ℝ)| := by
      rw [abs_mul, hw_abs]
    rw [hmul, unitAddCircle_dist_abs_single]
  rw [ht_abs]
  let yReal : ℝ := t₁ * (w i : ℝ)
  let errReal : ℝ := -θ * ((q i : ℝ) + β * (w i : ℝ))
  let X : UnitAddCircle := (sqReal i : UnitAddCircle)
  let Y : UnitAddCircle := (yReal : UnitAddCircle)
  have hdiff_eq : X - Y = (errReal : UnitAddCircle) := by
    change (sqReal i : UnitAddCircle) - (yReal : UnitAddCircle) = (errReal : UnitAddCircle)
    rw [← QuotientAddGroup.mk_sub]
    have hring : sqReal i - yReal = (((z_s * q i : ℤ) : ℝ)) + errReal := by
      dsimp [sqReal, yReal, errReal, t₁, θ]
      push_cast
      ring
    rw [hring, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, zero_add]
  have herr_le : |errReal| ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    dsimp [errReal]
    calc
      |-θ * ((q i : ℝ) + β * (w i : ℝ))| = |θ| * |(q i : ℝ) + β * (w i : ℝ)| := by
        rw [abs_mul, abs_neg]
      _ ≤ (1 / 2) * (2 / ((k : ℝ) * ((k : ℝ) + 1))) :=
        mul_le_mul hθ_abs (hshort i) (abs_nonneg _) (by norm_num)
      _ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by ring
  have herr_lt_half : |errReal| < 1 / 2 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_prod : (12 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hfrac_lt : 1 / ((k : ℝ) * ((k : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt herr_le hfrac_lt
  have hdist_XY : dist X Y ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [dist_eq_norm, hdiff_eq, ← dist_zero_right, unitAddCircle_dist_eq_abs_of_lt_half herr_lt_half]
    exact herr_le
  have htri : dist X 0 ≤ dist X Y + dist Y 0 := dist_triangle X Y 0
  have hX0 : 1 / (k : ℝ) ≤ dist X 0 := hdist_sq i
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : 1 / (k : ℝ) - 1 / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    ring
  linarith

/- ### Module 5: Unified Sieve Bootstrap for k = 1..7 -/

private lemma lrc_nat_le_four :
    ∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  intro m hm1 hm4 u hu_pos hu_mono
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · exact lrc_pos_one (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu_pos i))
  rcases eq_or_ne m 2 with rfl | hm_ne2
  · exact lrc_pos_two (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  rcases eq_or_ne m 3 with rfl | hm_ne3
  · exact lrc_pos_three (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  have hm_eq4 : m = 4 := by omega
  subst hm_eq4
  refine lrc_nat_gcd_reduction 4 (by decide) u hu_pos hu_mono ?_
  intro w hw_pos _ hw_gcd
  by_cases hdvd5 : ∃ i : Fin 4, 5 ∣ w i
  · exact lrc_nat_four w hw_pos hw_gcd hdvd5
  · exact lrc_small_divisor_sieve (k := 4) (j := 5) (by decide) (by decide) w
      (fun i hi => hdvd5 ⟨i, hi⟩)

private lemma lrc_sieved_prim_step {k : ℕ} (hk5 : 5 ≤ k)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ))
    (h_core : ∀ (w : Fin k → ℕ),
      (∀ i : Fin k, 0 < w i) →
      StrictMono w →
      Finset.univ.gcd w = 1 →
      (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
      (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
      (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 3) →
      (7 ≤ k → ∀ q : ℕ, Nat.Prime q → 7 ≤ q →
        (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 4) →
      (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
        (Nat.choose (k + 1) 2) ^ (k - 1) →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∀ (w : Fin k → ℕ), (∀ i : Fin k, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  intro w hw_pos hw_mono hw_gcd
  rcases lt_or_ge ((Nat.choose (k + 1) 2) ^ (k - 1))
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) with hsum_gt | hsum_le
  · exact mss_gcd_sum_reduction k (by omega) w hw_pos hw_mono hw_gcd hsum_gt h_smaller
  by_cases h_sub : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1
  · by_cases h_sdiv : ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i
    · by_cases h_odd : ∀ q : ℕ, Nat.Prime q → 3 ≤ q →
          (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 3
      · by_cases h_p7 : 7 ≤ k → ∀ q : ℕ, Nat.Prime q → 7 ≤ q →
            (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 4
        · by_cases hlac : ∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧
              (k - 1) * w j < 2 * k * w i
          · exact h_core w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd h_p7 hlac hsum_le
          · exact lrc_lacunary_nat k (by omega) w hw_pos hw_mono hlac
        · simp only [not_forall, not_le] at h_p7
          obtain ⟨hk7, q, hq, hq7, hmult⟩ := h_p7
          exact lrc_nat_prime_multiplicity_sieve (m₀ := k - 3) (by omega) hq (by omega)
            (prime_ge_seven_cap_le hk7 hq hq7) w hw_pos hw_mono hw_gcd (by omega) h_smaller
      · simp only [not_forall, not_le] at h_odd
        obtain ⟨q, hq, hq3, hmult⟩ := h_odd
        exact lrc_nat_prime_multiplicity_sieve (m₀ := k - 2) (by omega) hq (by omega)
          (odd_prime_cap_le hk5 hq hq3) w hw_pos hw_mono hw_gcd (by omega) h_smaller
    · simp only [not_forall, not_exists] at h_sdiv
      obtain ⟨j, hj2, hjk, hndvd⟩ := h_sdiv
      exact lrc_small_divisor_sieve hj2 hjk w hndvd
  · simp only [not_forall] at h_sub
    obtain ⟨i₀, hi₀⟩ := h_sub
    exact lrc_nat_one_exception_sieve k (by omega) w hw_pos hw_mono hw_gcd i₀ hi₀
      (fun u hu_pos hu_mono => h_smaller (k - 1) (by omega) (by omega) u hu_pos hu_mono)

end

end ReductionProofs

theorem le6 : H1 → H2 → ∀ (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ (u : Fin m → ℕ), (∀ i, 0 < u i) → StrictMono u →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  intro h1 h2
  have h_le5 : ∀ (m : ℕ), 1 ≤ m → m ≤ 5 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm1 hm5 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm5 with hlt | rfl
    · exact lrc_nat_le_four m hm1 (by omega) u hu_pos hu_mono
    · refine lrc_nat_gcd_reduction 5 (by decide) u hu_pos hu_mono ?_
      exact lrc_sieved_prim_step (by decide)
        (fun m' hm'1 hm'lt u' hu'_pos hu'_mono => lrc_nat_le_four m' hm'1 (by omega) u' hu'_pos hu'_mono)
        (fun w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd _ hlac hsum_le =>
          h1 w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd hlac hsum_le)
  have h_le6 : ∀ (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm1 hm6 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm6 with hlt | rfl
    · exact h_le5 m hm1 (by omega) u hu_pos hu_mono
    · refine lrc_nat_gcd_reduction 6 (by decide) u hu_pos hu_mono ?_
      refine lrc_sieved_prim_step (by decide)
        (fun m' hm'1 hm'lt u' hu'_pos hu'_mono => h_le5 m' hm'1 (by omega) u' hu'_pos hu'_mono) ?_
      intro w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd _ hlac hsum_le
      have hc7_le3 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 3 :=
        h_odd 7 (by decide) (by decide)
      rcases lt_or_eq_of_le hc7_le3 with hc7_lt3 | hc7_eq3
      · exact h2 w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd (by omega) hlac hsum_le
      · exact lrc_six_three_mult_seven w hw_pos (h_sdiv 7 (by decide) (by decide)) hc7_eq3
  exact h_le6

end RA

namespace LRC

/-- `x mod N` lies in `[N/6, 5N/6]`. -/
def g (N x : ℕ) : Bool := Nat.ble N (6 * (x % N)) && Nat.ble (6 * (x % N)) (5 * N)

/-- Evaluate `x` before continuing (keeps the kernel computation shared). -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Bitmask of `{j < n | f j}`. -/
def mk (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk f n ||| (bif f n then 2 ^ n else 0)

theorem mk_spec (f : ℕ → Bool) (n s : ℕ) (h : (mk f n).testBit s = true) : s < n ∧ f s = true := by
  induction n with
  | zero => simp [mk] at h
  | succ n ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · cases hf : f n with
      | false => simp [hf] at h
      | true =>
        simp only [hf, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨Nat.lt_succ_self _, hf⟩

/-- Table with one `W`-bit row per residue `r < n`: bit `s` of row `r` says `g N (s * r)`. -/
def tbl (N W : ℕ) (need : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    force (bif need n then acc ||| (mk (fun s => g N (s * n)) W <<< (W * n)) else acc)
      (tbl N W need n)

def row (T W r : ℕ) : ℕ := (T >>> (W * r)) % 2 ^ W

def Inv (N W T : ℕ) : Prop := ∀ i, T.testBit i = true → g N ((i % W) * (i / W)) = true

theorem inv_zero (N W : ℕ) : Inv N W 0 := by
  intro i hi
  simp at hi

theorem tbl_inv (N W : ℕ) (need : ℕ → Bool) (hW : 0 < W) (n acc : ℕ) (h : Inv N W acc) :
    Inv N W (tbl N W need n acc) := by
  induction n generalizing acc with
  | zero => simpa [tbl] using h
  | succ n ih =>
    rw [tbl, force_eq]
    apply ih
    cases need n with
    | false => simpa using h
    | true =>
      intro i hi
      simp only [cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | ⟨hge, hi⟩
      · exact h i hi
      · obtain ⟨hlt, hg⟩ := mk_spec _ _ _ hi
        obtain ⟨s, rfl⟩ : ∃ s, i = W * n + s := ⟨i - W * n, by omega⟩
        rw [Nat.add_sub_cancel_left] at hlt hg
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
          Nat.add_zero]
        exact hg

theorem row_spec {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {r s : ℕ}
    (h : (row T W r).testBit s = true) : g N (s * r) = true := by
  rw [row, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  have := hT _ h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div hW, Nat.div_eq_of_lt h.1,
    Nat.add_zero] at this

def G (N s a b c d e : ℕ) : Prop :=
  g N (s * a) = true ∧ g N (s * b) = true ∧ g N (s * c) = true ∧ g N (s * d) = true ∧
    g N (s * e) = true

theorem leaf {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {a b c d e : ℕ}
    (h : Nat.ble 1 (row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e) = true) :
    ∃ s, G N s a b c d e := by
  have hne : row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e ≠ 0 := by
    have := Nat.le_of_ble_eq_true h
    omega
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  simp only [Nat.testBit_and, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hs
  exact ⟨s, row_spec hT hW ha, row_spec hT hW hb, row_spec hT hW hc, row_spec hT hW hd,
    row_spec hT hW he⟩

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

theorem allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) (x : ℕ) (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
    · exact ih h.2 h1
    · rw [h1]
      exact h.1

def allGe : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, f => Nat.blt n lo || (f n && allGe n lo f)

theorem allGe_spec {n lo : ℕ} {f : ℕ → Bool} (h : allGe n lo f = true) (x : ℕ) (hlo : lo ≤ x)
    (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allGe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [Nat.blt_eq] at h
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
      · exact ih h.2 h1
      · rw [h1]
        exact h.1

def c2 (a b c d e : ℕ) : Bool := Nat.ble 2 (a % 2 + b % 2 + c % 2 + d % 2 + e % 2)

def c3 (a b c d e : ℕ) : Bool :=
  Nat.ble 2 ((a % 3 + 1) / 2 + (b % 3 + 1) / 2 + (c % 3 + 1) / 2 + (d % 3 + 1) / 2 + (e % 3 + 1) / 2)

def lift6 (p W T a b c d e : ℕ) : Bool :=
  allB 3 fun i => force (row T W (a + 2 * (p * i))) fun m0 =>
  allB 3 fun j => force (m0 &&& row T W (b + 2 * (p * j))) fun m1 =>
  allB 3 fun k => force (m1 &&& row T W (c + 2 * (p * k))) fun m2 =>
  allB 3 fun l => force (m2 &&& row T W (d + 2 * (p * l))) fun m3 =>
  allB 3 fun m => Nat.ble 1 (m3 &&& row T W (e + 2 * (p * m)))
    || !(c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l)) (e + 2 * (p * m)))

def lift2 (p W2 T2 W6 T6 a b c d e : ℕ) : Bool :=
  allB 2 fun i => force (row T2 W2 (a + p * i)) fun m0 =>
  allB 2 fun j => force (m0 &&& row T2 W2 (b + p * j)) fun m1 =>
  allB 2 fun k => force (m1 &&& row T2 W2 (c + p * k)) fun m2 =>
  allB 2 fun l => force (m2 &&& row T2 W2 (d + p * l)) fun m3 =>
  allB 2 fun m => Nat.ble 1 (m3 &&& row T2 W2 (e + p * m))
    || !(c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m))
    || lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)

def chk (p h : ℕ) : Bool :=
  force (tbl p (h + 1) (fun _ => true) (h + 1) 0) fun T1 =>
  force (tbl (2 * p) (p + 1) (fun _ => true) (2 * p) 0) fun T2 =>
  force (tbl (6 * p) (3 * p + 1) (fun r => Nat.ble (r % p) h) (6 * p) 0) fun T6 =>
  force (row T1 (h + 1) 1) fun m0 =>
  allGe (h + 1) 1 fun a1 => force (m0 &&& row T1 (h + 1) a1) fun m1 =>
  allGe (h + 1) a1 fun a2 => force (m1 &&& row T1 (h + 1) a2) fun m2 =>
  allGe (h + 1) a2 fun a3 => force (m2 &&& row T1 (h + 1) a3) fun m3 =>
  allGe (h + 1) a3 fun a4 => Nat.ble 1 (m3 &&& row T1 (h + 1) a4)
    || lift2 p (p + 1) T2 (3 * p + 1) T6 1 a1 a2 a3 a4

theorem lift6_sound {p W T a b c d e : ℕ} (hT : Inv (6 * p) W T) (hW : 0 < W)
    (h : lift6 p W T a b c d e = true) (i j k l m : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hl : l < 3) (hm : m < 3)
    (hc : c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) = true) :
    ∃ s, G (6 * p) s (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) := by
  simp only [lift6, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false] at h1
  exact leaf hT hW h1

theorem lift2_sound {p W2 T2 W6 T6 a b c d e : ℕ} (h2 : Inv (2 * p) W2 T2) (hW2 : 0 < W2)
    (h : lift2 p W2 T2 W6 T6 a b c d e = true) (i j k l m : ℕ) (hi : i < 2) (hj : j < 2)
    (hk : k < 2) (hl : l < 2) (hm : m < 2)
    (hc : c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true) :
    (∃ s, G (2 * p) s (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)) ∨
      lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true := by
  simp only [lift2, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (leaf h2 hW2 h1)
  · exact Or.inr h1

theorem chk_all {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (a1 a2 a3 a4 : ℕ) (h1 : 1 ≤ a1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h4 : a4 ≤ h)
    (e0 e1 e2 e3 e4 : ℕ) (he0 : e0 < 2) (he1 : e1 < 2) (he2 : e2 < 2) (he3 : e3 < 2) (he4 : e4 < 2)
    (c0 c1 c2' c3' c4 : ℕ) (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2' < 3) (hc3 : c3' < 3)
    (hc4 : c4 < 3)
    (hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true)
    (htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1)) (a2 + p * e2 + 2 * (p * c2'))
      (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4)) = true) :
    (∃ s, G p s 1 a1 a2 a3 a4) ∨
    (∃ s, G (2 * p) s (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4)) ∨
    (∃ s, G (6 * p) s (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))) := by
  simp only [chk, force_eq] at hc
  have h5 := allGe_spec (allGe_spec (allGe_spec (allGe_spec hc a1 h1 (by omega)) a2 h12 (by omega))
    a3 h23 (by omega)) a4 h34 (by omega)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · exact Or.inl (leaf (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5)
  · rcases lift2_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5 e0 e1 e2 e3 e4
      he0 he1 he2 he3 he4 hpar with h6 | h6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (lift6_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h6
        c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 htri))

/-- The runner with speed `z` is at distance at least `1/6` from the origin at time `t`. -/
def far (t : ℝ) (z : ℤ) : Prop := (1 : ℝ) / 6 ≤ dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 6 ≤ f) (h2 : f ≤ 5 / 6) :
    (1 : ℝ) / 6 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

theorem far_of_g {N s r : ℕ} {z k : ℤ} (hN : 0 < N) (hz : z = (r : ℤ) + (N : ℤ) * k)
    (hg : g N (s * r) = true) : far ((s : ℝ) / N) z := by
  rw [g, Bool.and_eq_true] at hg
  have h1 : N ≤ 6 * (s * r % N) := Nat.le_of_ble_eq_true hg.1
  have h2 : 6 * (s * r % N) ≤ 5 * N := Nat.le_of_ble_eq_true hg.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdm : ((s : ℝ) * r) = (N : ℝ) * ((s * r / N : ℕ) : ℝ) + ((s * r % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * r) N).symm
  have h1' : (N : ℝ) ≤ 6 * ((s * r % N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 6 * ((s * r % N : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast h2
  unfold far
  refine dist_ge _ (((s * r / N : ℕ) : ℤ) + s * k) (((s * r % N : ℕ) : ℝ) / N) ?_ ?_ ?_
  · rw [hz]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN']
    linarith
  · rw [div_le_iff₀ hN']
    linarith

theorem decomp (p : ℕ) (hp : 0 < p) (y : ℤ) :
    ∃ (a e c : ℕ) (k1 k2 k3 : ℤ), (a : ℤ) = y % p ∧ e < 2 ∧ c < 3 ∧
      y = (a : ℤ) + (p : ℤ) * k1 ∧
      y = ((a + p * e : ℕ) : ℤ) + 2 * ((p : ℤ) * k2) ∧
      y = ((a + p * e + 2 * (p * c) : ℕ) : ℤ) + 6 * ((p : ℤ) * k3) := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hy : y = y % p + p * (y / p) := (Int.emod_add_mul_ediv y p).symm
  have hm2 : y / p = y / p % 2 + 2 * (y / p / 2) := (Int.emod_add_mul_ediv _ 2).symm
  have hm3 : y / p / 2 = y / p / 2 % 3 + 3 * (y / p / 2 / 3) := (Int.emod_add_mul_ediv _ 3).symm
  have ha : ((y % p).toNat : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp')
  have he : ((y / p % 2).toNat : ℤ) = y / p % 2 := Int.toNat_of_nonneg (by omega)
  have hc : ((y / p / 2 % 3).toNat : ℤ) = y / p / 2 % 3 := Int.toNat_of_nonneg (by omega)
  refine ⟨(y % p).toNat, (y / p % 2).toNat, (y / p / 2 % 3).toNat, y / p, y / p / 2, y / p / 2 / 3,
    ha, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ha]
    exact hy
  · push_cast
    rw [ha, he]
    linear_combination hy + (p : ℤ) * hm2
  · push_cast
    rw [ha, he, hc]
    linear_combination hy + (p : ℤ) * hm2 + 2 * (p : ℤ) * hm3

theorem core {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (y0 y1 y2 y3 y4 : ℤ)
    (h0 : y0 % p = 1) (h1 : 1 ≤ y1 % p) (h12 : y1 % p ≤ y2 % p) (h23 : y2 % p ≤ y3 % p)
    (h34 : y3 % p ≤ y4 % p) (h4 : y4 % p ≤ h)
    (hE : 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2)
    (hT : 2 ≤ (y0 % 3 + 1) / 2 + (y1 % 3 + 1) / 2 + (y2 % 3 + 1) / 2 + (y3 % 3 + 1) / 2
      + (y4 % 3 + 1) / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ far t y0 ∧ far t y1 ∧ far t y2 ∧ far t y3 ∧ far t y4 := by
  obtain ⟨a0, e0, c0, k0, l0, n0, ha0, he0, hc0, hA0, hB0, hC0⟩ := decomp p hp y0
  obtain ⟨a1, e1, c1, k1, l1, n1, ha1, he1, hc1, hA1, hB1, hC1⟩ := decomp p hp y1
  obtain ⟨a2, e2, c2', k2, l2, n2, ha2, he2, hc2, hA2, hB2, hC2⟩ := decomp p hp y2
  obtain ⟨a3, e3, c3', k3, l3, n3, ha3, he3, hc3, hA3, hB3, hC3⟩ := decomp p hp y3
  obtain ⟨a4, e4, c4, k4, l4, n4, ha4, he4, hc4, hA4, hB4, hC4⟩ := decomp p hp y4
  have ha0' : a0 = 1 := by omega
  subst ha0'
  have hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))
      = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have hp2 : 0 < 2 * p := by omega
  have hp6 : 0 < 6 * p := by omega
  rcases chk_all hc hp a1 a2 a3 a4 (by omega) (by omega) (by omega) (by omega) (by omega)
      e0 e1 e2 e3 e4 he0 he1 he2 he3 he4 c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 hpar htri with
    ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩
  · exact ⟨(s : ℝ) / p, by positivity, far_of_g hp hA0 g0, far_of_g hp hA1 g1, far_of_g hp hA2 g2,
      far_of_g hp hA3 g3, far_of_g hp hA4 g4⟩
  · exact ⟨(s : ℝ) / (2 * p : ℕ), by positivity,
      far_of_g (k := l0) hp2 (by rw [hB0]; push_cast; ring) g0, far_of_g (k := l1) hp2 (by rw [hB1]; push_cast; ring) g1,
      far_of_g (k := l2) hp2 (by rw [hB2]; push_cast; ring) g2, far_of_g (k := l3) hp2 (by rw [hB3]; push_cast; ring) g3,
      far_of_g (k := l4) hp2 (by rw [hB4]; push_cast; ring) g4⟩
  · exact ⟨(s : ℝ) / (6 * p : ℕ), by positivity,
      far_of_g (k := n0) hp6 (by rw [hC0]; push_cast; ring) g0, far_of_g (k := n1) hp6 (by rw [hC1]; push_cast; ring) g1,
      far_of_g (k := n2) hp6 (by rw [hC2]; push_cast; ring) g2, far_of_g (k := n3) hp6 (by rw [hC3]; push_cast; ring) g3,
      far_of_g (k := n4) hp6 (by rw [hC4]; push_cast; ring) g4⟩

theorem prime_case {p h : ℕ} (hc : chk p h = true) (hp : p.Prime) (hh : p = 2 * h + 1) (h5 : 5 ≤ p)
    (w : Fin 5 → ℕ) (hE : 2 ≤ ∑ i, (w i : ℤ) % 2) (hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2)
    (hnd : ∀ i, ¬ p ∣ w i) : ∃ t : ℝ, 0 ≤ t ∧ ∀ i, far t (w i) := by
  have hp0 : 0 < p := hp.pos
  have hco6 : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> omega
  have hcow : Nat.Coprime (w 0) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnd 0))
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcow hp.one_lt
  obtain ⟨u, hu6, hup⟩ := Nat.chineseRemainder hco6 1 v
  have hu6' : u % 6 = 1 := hu6
  have hu0 : u * w 0 % p = 1 := by
    have h1 := hup.mul_right (w 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := by
    intro hd
    have h1 : p ∣ u * w 0 := Dvd.dvd.mul_right hd _
    rw [Nat.dvd_iff_mod_eq_zero] at h1
    omega
  have hpuw : ∀ i, ¬ p ∣ u * w i := fun i hd => (hp.dvd_mul.1 hd).elim hpu (hnd i)
  obtain ⟨u', hu'⟩ : ∃ u', u = 6 * u' + 1 := ⟨u / 6, by omega⟩
  let z : Fin 5 → ℤ := fun i =>
    if u * w i % p ≤ h then ((u * w i : ℕ) : ℤ) else -((u * w i : ℕ) : ℤ)
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ h ∧ z i % 2 = (w i : ℤ) % 2 ∧
      (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 ∧ ∀ t : ℝ, far t (z i) → far (t * u) (w i) := by
    intro i
    have hr0 : u * w i % p ≠ 0 := fun h0 => hpuw i (Nat.dvd_of_mod_eq_zero h0)
    have hrlt : u * w i % p < p := Nat.mod_lt _ hp0
    have hx : u * w i = 6 * (u' * w i) + w i := by
      rw [hu']
      ring
    have hdm : ((u * w i : ℕ) : ℤ) = (p : ℤ) * ((u * w i / p : ℕ) : ℤ) + ((u * w i % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (u * w i) p).symm
    obtain ⟨r, hr⟩ : ∃ r, r = u * w i % p := ⟨_, rfl⟩
    rw [← hr] at hr0 hrlt hdm
    by_cases hle : u * w i % p ≤ h
    · have hzi : z i = ((u * w i : ℕ) : ℤ) := if_pos hle
      rw [← hr] at hle
      have hmod : z i % p = (r : ℤ) := by
        rw [hzi, hdm, Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = t * u * (((w i : ℕ) : ℤ) : ℝ) := by
        rw [hzi]
        push_cast
        ring
      rwa [h1] at ht
    · have hzi : z i = -((u * w i : ℕ) : ℤ) := if_neg hle
      rw [← hr] at hle
      have hmod : z i % p = (p : ℤ) - (r : ℤ) := by
        have h1 : z i = ((p : ℤ) - (r : ℤ)) + (p : ℤ) * (-((u * w i / p : ℕ) : ℤ) - 1) := by
          rw [hzi, hdm]
          ring
        rw [h1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h3 : (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 := by
        rcases (by omega : (w i : ℤ) % 3 = 0 ∨ (w i : ℤ) % 3 = 1 ∨ (w i : ℤ) % 3 = 2) with
          h3 | h3 | h3 <;> omega
      refine ⟨by omega, by omega, by omega, h3, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = -(t * u * (((w i : ℕ) : ℤ) : ℝ)) := by
        rw [hzi]
        push_cast
        ring
      rw [h1, AddCircle.coe_neg, dist_zero_right, norm_neg, ← dist_zero_right] at ht
      exact ht
  let σ := Tuple.sort (fun i => z i % (p : ℤ))
  have hmono : Monotone ((fun i => z i % (p : ℤ)) ∘ σ) := Tuple.monotone_sort _
  have hle0 : u * w 0 % p ≤ h := by omega
  have hz0 : z 0 % p = 1 := by
    have hzi : z 0 = ((u * w 0 : ℕ) : ℤ) := if_pos hle0
    rw [hzi, ← Int.natCast_mod, hu0]
    rfl
  have hy0 : z (σ 0) % p = 1 := by
    have h1 := (hz (σ 0)).1
    have h2 : z (σ 0) % p ≤ z (σ (σ.symm 0)) % p := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hz0] at h2
    omega
  have hE' : 2 ≤ z (σ 0) % 2 + z (σ 1) % 2 + z (σ 2) % 2 + z (σ 3) % 2 + z (σ 4) % 2 := by
    have h1 : ∑ i, z (σ i) % 2 = ∑ i, (w i : ℤ) % 2 := by
      rw [Equiv.sum_comp σ (fun i => z i % 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  have hT' : 2 ≤ (z (σ 0) % 3 + 1) / 2 + (z (σ 1) % 3 + 1) / 2 + (z (σ 2) % 3 + 1) / 2
      + (z (σ 3) % 3 + 1) / 2 + (z (σ 4) % 3 + 1) / 2 := by
    have h1 : ∑ i, (z (σ i) % 3 + 1) / 2 = ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
      rw [Equiv.sum_comp σ (fun i => (z i % 3 + 1) / 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  obtain ⟨t, ht, f0, f1, f2, f3, f4⟩ := core hc hp0 (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))
    (z (σ 4)) hy0 (hz _).1 (hmono (by decide : (1 : Fin 5) ≤ 2)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (hmono (by decide : (3 : Fin 5) ≤ 4)) (hz _).2.1 hE' hT'
  have hall : ∀ k : Fin 5, far t (z (σ k)) := by
    intro k
    fin_cases k <;> assumption
  refine ⟨t * u, by positivity, fun i => ?_⟩
  have h1 := hall (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact (hz i).2.2.2.2 t h1

theorem amgm5 (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 5) ^ 5 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 5 => (1 : ℝ) / 5) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 5, (1 : ℝ) / 5 * x i = (∑ i, x i) / 5 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 5)) ^ 5 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 5

theorem chk29 : chk 29 14 = true := by decide +kernel

theorem chk31 : chk 31 15 = true := by decide +kernel

theorem chk37 : chk 37 18 = true := by decide +kernel

theorem chk41 : chk 41 20 = true := by decide +kernel

theorem chk43 : chk 43 21 = true := by decide +kernel

theorem chk47 : chk 47 23 = true := by decide +kernel

theorem chk53 : chk 53 26 = true := by decide +kernel

theorem chk59 : chk 59 29 = true := by decide +kernel

theorem chk61 : chk 61 30 = true := by decide +kernel

theorem chk67 : chk 67 33 = true := by decide +kernel

theorem chk71 : chk 71 35 = true := by decide +kernel

end LRC


theorem h1_proof : RA.H1 := by
  intro w hpos _ _ herase hsieve _ _ hsum
  have hunit : ∀ q : ℕ, 1 < q → ∃ i j : Fin 5, i ≠ j ∧ ¬ q ∣ w i ∧ ¬ q ∣ w j := by
    intro q hq
    have key : ∀ i₀ : Fin 5, ∃ j, j ≠ i₀ ∧ ¬ q ∣ w j := by
      intro i₀
      by_contra hcon
      push Not at hcon
      have h1 : q ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hcon j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have hE : 2 ≤ ∑ i, (w i : ℤ) % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 2 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => (w i : ℤ) % 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : (w i : ℤ) % 2 = 1 := by omega
    have h3 : (w j : ℤ) % 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  have hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 3 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => ((w i : ℤ) % 3 + 1) / 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : ((w i : ℤ) % 3 + 1) / 2 = 1 := by omega
    have h3 : ((w j : ℤ) % 3 + 1) / 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  by_contra hcon
  have key : ∀ p h : ℕ, LRC.chk p h = true → p.Prime → p = 2 * h + 1 → 5 ≤ p → ∃ i, p ∣ w i := by
    intro p h hc hp hh h5
    by_contra hnd
    push Not at hnd
    obtain ⟨t, ht, hfar⟩ := LRC.prime_case hc hp hh h5 w hE hT hnd
    refine hcon ⟨t, ht, fun i => ?_⟩
    have h6 : (1 : ℝ) / ((5 + 1 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h7 := hfar i
    unfold LRC.far at h7
    rw [Int.cast_natCast] at h7
    rw [ge_iff_le, h6]
    exact h7
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  obtain ⟨_, q4⟩ := hsieve 4 (by norm_num) (by norm_num)
  obtain ⟨_, q3⟩ := hsieve 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsieve 5 (by norm_num) (by norm_num)
  obtain ⟨_, q29⟩ := key 29 14 LRC.chk29 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q31⟩ := key 31 15 LRC.chk31 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q37⟩ := key 37 18 LRC.chk37 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q41⟩ := key 41 20 LRC.chk41 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q43⟩ := key 43 21 LRC.chk43 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q47⟩ := key 47 23 LRC.chk47 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q53⟩ := key 53 26 LRC.chk53 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q59⟩ := key 59 29 LRC.chk59 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q61⟩ := key 61 30 LRC.chk61 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q67⟩ := key 67 33 LRC.chk67 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q71⟩ := key 71 35 LRC.chk71 (by norm_num) (by norm_num) (by norm_num)
  have d1 : 4 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q4.trans (hd _)) (q3.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q5.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (q29.trans (hd _))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (q31.trans (hd _))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (q37.trans (hd _))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (q41.trans (hd _))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (q43.trans (hd _))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (q47.trans (hd _))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (q53.trans (hd _))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (q59.trans (hd _))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (q61.trans (hd _))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (q67.trans (hd _))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (q71.trans (hd _))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 150056117022484571820 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d13
    norm_num at h1
    exact h1
  have hS : ∑ i, w i ≤ 50625 := by
    have h1 : ∑ i : Fin 5, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 5, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h2 : (Nat.choose 6 2) ^ 4 = 50625 := by decide
    omega
  have hA := LRC.amgm5 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (150056117022484571820 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 50625 := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 5) ^ 5 ≤ ((50625 : ℝ) / 5) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  norm_num at hB
  linarith


namespace RB

open Finset

/-- The sieve for the primes 37, 41, 53, 73, 107. -/
def H1 : Prop :=
  ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 47, 67, 79, 103. -/
def H2 : Prop :=
  ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 13, 31, 59, 89, 101. -/
def H3 : Prop :=
  ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 19, 61, 71, 83, 97. -/
def H4 : Prop :=
  ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- A point `q + f` with `q` an integer and `1/7 ≤ f ≤ 6/7` is at distance at least `1/7` from
`0` on the unit circle. -/
theorem dist_ge_seventh (y f : ℝ) (q : ℤ) (hy : y = q + f) (h1 : 1 / 7 ≤ f) (h2 : f ≤ 6 / 7) :
    dist (y : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((q : ℝ) + f) = m
  rcases le_or_gt (m - q) 0 with h | h
  · have h' : ((m : ℝ) - q) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - q := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - q := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 7p` in `[p, 6p]` makes `s / (7p)` a lonely time for the speed `x`. -/
theorem lonely_of_mod (p s x : ℕ) (hp : 0 < p) (h1 : p ≤ s * x % (7 * p))
    (h2 : s * x % (7 * p) ≤ 6 * p) :
    dist ((((s : ℝ) / (7 * p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < 7 * p := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = s * x / (7 * p) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s * x % (7 * p) := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hdm : ((s : ℝ) * x) = (7 * p : ℝ) * (q : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod (s * x) (7 * p)).symm
    rw [← hq, ← hr] at this
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge_seventh _ ((r : ℝ) / (7 * p : ℝ)) (q : ℤ) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

/-- AM-GM for six nonnegative reals. -/
theorem amgm6 (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / 6) ^ 6 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 / 6 : ℝ)) z
    (fun _ _ => by norm_num) (by simp) (fun i _ => hz i)
  have hl : (∏ i, z i ^ (1 / 6 : ℝ)) ^ 6 = ∏ i, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    norm_num
  have hr : ∑ i, (1 / 6 : ℝ) * z i = (∑ i, z i) / 6 := by
    rw [← Finset.mul_sum]
    ring
  rw [← hl, ← hr]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hz i) _)) h 6

/-- AM-GM in natural numbers: `6^6 ∏ w ≤ (∑ w)^6`. -/
theorem amgm6_nat (w : Fin 6 → ℕ) : 6 ^ 6 * ∏ i, w i ≤ (∑ i, w i) ^ 6 := by
  have h := amgm6 (fun i => (w i : ℝ)) (fun i => by positivity)
  have h' : (6 : ℝ) ^ 6 * ∏ i, (w i : ℝ) ≤ (∑ i, (w i : ℝ)) ^ 6 := by
    have h6 : ((∑ i, (w i : ℝ)) / 6) ^ 6 = (∑ i, (w i : ℝ)) ^ 6 / 6 ^ 6 := by ring
    rw [h6, le_div_iff₀ (by norm_num)] at h
    linarith
  exact_mod_cast h'

/-- The sum of the speeds is at most the subset-gcd sum. -/
theorem sum_le_gcd_sum (w : Fin 6 → ℕ) :
    ∑ i, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i, w i = ∑ S ∈ (Finset.univ : Finset (Fin 6)).image (fun i => ({i} : Finset (Fin 6))),
      S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _
    exact Nat.zero_le _

theorem main : H1 → H2 → H3 → H4 →
    LRA.RA.H2 := by
  intro h1 h2 h3 h4 w hpos _ _ _ hdiv _ h7 _ hsum
  by_contra hno
  have h7lo : 1 ≤ (Finset.univ.filter (fun i => 7 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 7 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  -- every prime of the sieve divides some speed
  have key : ∀ p : ℕ, 0 < p →
      (∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
        1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
        (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
        ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p) →
      p ∣ ∏ i, w i := by
    intro p hp hP
    by_cases hd : ∃ i, p ∣ w i
    · obtain ⟨i, hi⟩ := hd
      exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · obtain ⟨s, hs⟩ := hP w (fun i hi => hd ⟨i, hi⟩) h7lo h7
      exact absurd ⟨(s : ℝ) / (7 * p : ℝ), by positivity,
        fun i => lonely_of_mod p s (w i) hp (hs i).1 (hs i).2⟩ hno
  have hd1 : ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h1 p hp)
  have hd2 : ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h2 p hp)
  have hd3 : ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h3 p hp)
  have hd4 : ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h4 p hp)
  set P : Finset ℕ := {37, 41, 53, 73, 107, 47, 67, 79, 103, 13, 31, 59, 89, 101, 19, 61, 71, 83,
    97} with hPdef
  have hPdvd : ∏ p ∈ P, p ∣ ∏ i, w i := by
    apply Finset.prod_primes_dvd
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.prime_iff.mp (by norm_num)
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp),
        hd1 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp),
        hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp),
        hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp)]
  have hsmall : ∀ j, 2 ≤ j → j ≤ 7 → j ∣ ∏ i, w i := by
    intro j hj2 hj7
    obtain ⟨i, hi⟩ := hdiv j hj2 hj7
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h420 : 420 ∣ ∏ i, w i := by
    have h12 : 12 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3)
      (hsmall 4 (by norm_num) (by norm_num)) (hsmall 3 (by norm_num) (by norm_num))
    have h60 : 60 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 5)
      h12 (hsmall 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 60 7)
      h60 (hsmall 7 (by norm_num) (by norm_num))
  have hPval : ∏ p ∈ P, p = 2278584371888353098558292597922681 := by
    rw [hPdef]
    decide
  have hcop : Nat.Coprime 420 2278584371888353098558292597922681 := by norm_num
  have hall : 420 * 2278584371888353098558292597922681 ∣ ∏ i, w i := by
    rw [← hPval] at hcop ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h420 hPdvd
  have hpos' : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hle : 420 * 2278584371888353098558292597922681 ≤ ∏ i, w i := Nat.le_of_dvd hpos' hall
  have hS : ∑ i, w i ≤ 21 ^ 5 := by
    have := sum_le_gcd_sum w
    have h75 : (Nat.choose 7 2) ^ 5 = 21 ^ 5 := by decide
    rw [h75] at hsum
    omega
  have hamgm := amgm6_nat w
  have hpow : (∑ i, w i) ^ 6 ≤ (21 ^ 5) ^ 6 := Nat.pow_le_pow_left hS 6
  have hfinal : 6 ^ 6 * (420 * 2278584371888353098558292597922681) ≤ (21 ^ 5) ^ 6 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

end RB

namespace LR7

/-! ## Kernel helpers -/

/-- `force x f = f x`, but the kernel evaluates `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Run `f lo`, `f (lo + 1)`, ..., `f (lo + n - 1)` on a state, stopping at the first `none`. -/
def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

/-! ## Slot sums -/

/-- `slots B f n = ∑_{a < n} f a * 2^(B * a)`: the values `f a` side by side in slots of `B` bits. -/
def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

/-! ## Rows: the level `p` test -/

/-- `s * a mod p` lies in `[p/7, 6p/7]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (7 * (s * a % p)) && Nat.ble (7 * (s * a % p)) (6 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 7 * (s * a % p) ∧ 7 * (s * a % p) ≤ 6 * p := by
  simp [good, Nat.ble_eq]

/-- Bit `s < W` is set iff `good p a s`. -/
def row (p W a : ℕ) : ℕ := slots 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := slots_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_slots (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

/-- The rows `0..h` of `p` (with `h = p / 2`, row width `W = h + 1`) in slots of `W + 1` bits. -/
def TB (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (slots (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

/-- Guard bit `W` of slot `a` is set iff the slot `m &&& row a` is zero. -/
def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a normalized tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one or two entries divisible by 7 has a lonely
time `s / (7p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 6 → ℕ, (∀ i : Fin 6, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ y i)).card →
    (Finset.univ.filter (fun i => 7 ∣ y i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (7 * p) ∧ s * y i % (7 * p) ≤ 6 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 6, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _
  refine ⟨7 * s, fun i => ?_⟩
  have h1 : 7 * s * y i % (7 * p) = 7 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts to level `7p` -/

/-- `1 ≤ v ≤ 5`. -/
def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 5

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 5 := by simp [okv, Nat.ble_eq]

/-- The time `(7α + pβ) / (7p)` is lonely for a runner `y` with `y ≡ t (mod p)` and `y ≡ c (mod 7)`
when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]`. -/
theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 7 = c % 7)
    (h : okv ((7 * (α * t % p) / p + β * c) % 7) = true) :
    p ≤ (7 * α + p * β) * y % (7 * p) ∧ (7 * α + p * β) * y % (7 * p) ≤ 6 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 7 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 7 * ρ % p := ⟨_, rfl⟩
  have h7ρ : 7 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 7 := ⟨_, rfl⟩
  have hβ : β * y % 7 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 7 = (j + m) % 7 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 7 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 7 := ⟨_, rfl⟩
  have hjmq : j + m = 7 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 7 * (β * y / 7) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (7 * α + p * β) * y = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by
    calc (7 * α + p * β) * y = 7 * (α * y) + p * (β * y) := by ring
      _ = 7 * (p * (α * y / p) + ρ) + p * (7 * (β * y / 7) + m) := by rw [← hA, ← hB]
      _ = 7 * p * (α * y / p) + 7 * ρ + 7 * p * (β * y / 7) + p * m := by ring
      _ = 7 * p * (α * y / p) + (p * j + f) + 7 * p * (β * y / 7) + p * m := by rw [h7ρ]
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (j + m) + f := by ring
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (7 * q + r) + f := by rw [hjmq]
      _ = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by ring
  have hr5 : p * r ≤ p * 5 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 7 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Masks `zm < 64` with one or two bits set. -/
def VMV : ℕ := 282673290876798

def zeroSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => zm.testBit i)
def freeSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => !zm.testBit i)

theorem mem_zeroSlots {zm i : ℕ} : i ∈ zeroSlots zm ↔ i < 6 ∧ zm.testBit i = true := by
  simp only [zeroSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem mem_freeSlots {zm i : ℕ} : i ∈ freeSlots zm ↔ i < 6 ∧ zm.testBit i = false := by
  simp only [freeSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true']
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem valid_of_card : ∀ zm < 64,
    1 ≤ (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card →
    (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card ≤ 2 → VMV.testBit zm = true := by
  decide +kernel

theorem free_len : ∀ zm < 64, VMV.testBit zm = true →
    1 ≤ (freeSlots zm).length ∧ (freeSlots zm).length ≤ 5 := by
  decide +kernel

/-- `⌊7 (α t_i mod p) / p⌋`, the seventh of the circle where runner `i` sits at time `α / p`. -/
def jv (p : ℕ) (t : List ℕ) (α i : ℕ) : ℕ := 7 * (α * t.getD i 0 % p) / p

theorem jv_lt {p : ℕ} (hp : 0 < p) (t : List ℕ) (α i : ℕ) : jv p t α i < 7 := by
  rw [jv, Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (α * t.getD i 0) hp
  omega

/-- Bit `c` (`c < 7`) is set iff `okv ((j + β c) mod 7)`. -/
def m7 (j β : ℕ) : ℕ := slots 1 (fun c => bif okv ((j + β * c) % 7) then 1 else 0) 7
def AT7 : ℕ := slots 7 (fun k => m7 (k / 7) (k % 7)) 49
def am7 (j β : ℕ) : ℕ := Nat.land (Nat.shiftRight AT7 (Nat.mul 7 (Nat.add (Nat.mul 7 j) β))) 127

theorem am7_spec : ∀ j < 7, ∀ β < 7, ∀ c < 7,
    (am7 j β).testBit c = okv ((j + β * c) % 7) := by
  decide +kernel

theorem am7_lt : ∀ j < 7, ∀ β < 7, am7 j β < 128 := by
  decide +kernel

/-- The bits of `m` spread to positions `0, B, ..., 7B`. -/
def sp8 (B m : ℕ) : ℕ := slots B (fun c => bif m.testBit c then 1 else 0) 8
def KK (B : ℕ) : ℕ := slots (B - 1) (fun _ => 1) 8
def MM (B : ℕ) : ℕ := slots B (fun _ => 1) 8
def K1 : ℕ := KK 8
def Q1 : ℕ := MM 8
def K2 : ℕ := KK 64
def Q2 : ℕ := MM 64
def K3 : ℕ := KK 512
def Q3 : ℕ := MM 512
def K4 : ℕ := KK 4096
def Q4 : ℕ := MM 4096
def K5 : ℕ := KK 32768
def Q5 : ℕ := MM 32768

/-- `sp8` by one multiplication, for seven-bit `m`. -/
theorem spf_eq : ∀ m < 128, Nat.land (Nat.mul m K1) Q1 = sp8 8 m ∧
    Nat.land (Nat.mul m K2) Q2 = sp8 64 m ∧ Nat.land (Nat.mul m K3) Q3 = sp8 512 m ∧
    Nat.land (Nat.mul m K4) Q4 = sp8 4096 m ∧ Nat.land (Nat.mul m K5) Q5 = sp8 32768 m := by
  decide +kernel

theorem mul_sp8 {B X m c r : ℕ} (hX : X < 2 ^ B) (hc : c < 8) (hr : r < B) :
    (X * sp8 B m).testBit (B * c + r) = (m.testBit c && X.testBit r) := by
  have hf : ∀ a < 8, X * (bif m.testBit a then 1 else 0) < 2 ^ B := by
    intro a _
    cases m.testBit a
    · simp
    · simpa using hX
  rw [sp8, slots_mul, testBit_slots hf hc hr]
  cases m.testBit c <;> simp

theorem mul_sp8_lt {B X m : ℕ} (hX : X < 2 ^ B) : X * sp8 B m < 2 ^ (B * 8) := by
  have hf : ∀ a < 8, X * (bif m.testBit a then 1 else 0) < 2 ^ B := by
    intro a _
    cases m.testBit a
    · simp
    · simpa using hX
  rw [sp8, slots_mul]
  exact slots_lt hf

/-- The box `∏ a_i` of the grid `[0, 8)^6` (base 8 digits), as a bitmask. -/
def P6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 * sp8 4096 a4 * sp8 32768 a5

theorem P6_spec {a0 a1 a2 a3 a4 a5 c0 c1 c2 c3 c4 c5 : ℕ} (h0 : a0 < 128)
    (hc0 : c0 < 8) (hc1 : c1 < 8) (hc2 : c2 < 8) (hc3 : c3 < 8) (hc4 : c4 < 8) (hc5 : c5 < 8) :
    (P6 a0 a1 a2 a3 a4 a5).testBit
      (32768 * c5 + (4096 * c4 + (512 * c3 + (64 * c2 + (8 * c1 + c0))))) =
    (a5.testBit c5 && (a4.testBit c4 && (a3.testBit c3 && (a2.testBit c2 &&
      (a1.testBit c1 && a0.testBit c0))))) := by
  have b1 : a0 < 2 ^ 8 := lt_trans h0 (by norm_num)
  have b2 : a0 * sp8 8 a1 < 2 ^ 64 := mul_sp8_lt b1
  have b3 : a0 * sp8 8 a1 * sp8 64 a2 < 2 ^ 512 := mul_sp8_lt b2
  have b4 : a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 < 2 ^ 4096 := mul_sp8_lt b3
  have b5 : a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 * sp8 4096 a4 < 2 ^ 32768 := mul_sp8_lt b4
  rw [P6, mul_sp8 b5 hc5 (by omega), mul_sp8 b4 hc4 (by omega), mul_sp8 b3 hc3 (by omega),
    mul_sp8 b2 hc2 (by omega), mul_sp8 b1 hc1 hc0]

/-- `P6` with the fast spreads. -/
def pr6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a0 (Nat.land (Nat.mul a1 K1) Q1))
    (Nat.land (Nat.mul a2 K2) Q2)) (Nat.land (Nat.mul a3 K3) Q3)) (Nat.land (Nat.mul a4 K4) Q4))
    (Nat.land (Nat.mul a5 K5) Q5)

theorem pr6_eq {a0 a1 a2 a3 a4 a5 : ℕ} (h1 : a1 < 128) (h2 : a2 < 128) (h3 : a3 < 128)
    (h4 : a4 < 128) (h5 : a5 < 128) : pr6 a0 a1 a2 a3 a4 a5 = P6 a0 a1 a2 a3 a4 a5 := by
  rw [pr6, P6, ← (spf_eq a1 h1).1, ← (spf_eq a2 h2).2.1, ← (spf_eq a3 h3).2.2.1,
    ← (spf_eq a4 h4).2.2.2.1, ← (spf_eq a5 h5).2.2.2.2]
  rfl

/-- The grid index of the residues `c i` mod 7. -/
def ix (c : ℕ → ℕ) : ℕ := 32768 * c 5 + (4096 * c 4 + (512 * c 3 + (64 * c 2 + (8 * c 1 + c 0))))

/-- The residue vectors lonely at time `(7α + pβ) / (7p)` when runner `i` sits in seventh `j_i`. -/
def bx (j0 j1 j2 j3 j4 j5 β : ℕ) : ℕ :=
  pr6 (am7 j0 β) (am7 j1 β) (am7 j2 β) (am7 j3 β) (am7 j4 β) (am7 j5 β)

theorem bx_sound (J c : ℕ → ℕ) (β : ℕ) (hJ : ∀ i, J i < 7) (hβ : β < 7) (hc : ∀ i < 6, c i < 7)
    (h : (bx (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) β).testBit (ix c) = true) :
    ∀ i < 6, okv ((J i + β * c i) % 7) = true := by
  have a := fun i => am7_lt (J i) (hJ i) β hβ
  have c8 : ∀ i < 6, c i < 8 := fun i hi => Nat.lt_succ_of_lt (hc i hi)
  rw [bx, pr6_eq (a 1) (a 2) (a 3) (a 4) (a 5), ix, P6_spec (a 0) (c8 0 (by norm_num))
    (c8 1 (by norm_num)) (c8 2 (by norm_num)) (c8 3 (by norm_num)) (c8 4 (by norm_num))
    (c8 5 (by norm_num))] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := h
  have key : ∀ k < 6, (am7 (J k) β).testBit (c k) = true → okv ((J k + β * c k) % 7) = true := by
    intro k hk hb
    rwa [am7_spec (J k) (hJ k) β hβ (c k) (hc k hk)] at hb
  intro i hi
  interval_cases i
  · exact key 0 (by norm_num) h0
  · exact key 1 (by norm_num) h1
  · exact key 2 (by norm_num) h2
  · exact key 3 (by norm_num) h3
  · exact key 4 (by norm_num) h4
  · exact key 5 (by norm_num) h5

/-- All boxes of `α`, `β = 1, ..., 6`. -/
def bxA (p : ℕ) (t : List ℕ) (α : ℕ) : ℕ :=
  force (jv p t α 0) fun j0 => force (jv p t α 1) fun j1 => force (jv p t α 2) fun j2 =>
  force (jv p t α 3) fun j3 => force (jv p t α 4) fun j4 => force (jv p t α 5) fun j5 =>
    bx j0 j1 j2 j3 j4 j5 1 ||| (bx j0 j1 j2 j3 j4 j5 2 ||| (bx j0 j1 j2 j3 j4 j5 3 |||
      (bx j0 j1 j2 j3 j4 j5 4 ||| (bx j0 j1 j2 j3 j4 j5 5 ||| bx j0 j1 j2 j3 j4 j5 6))))

theorem bxA_sound {p : ℕ} {t : List ℕ} {α x : ℕ} (h : (bxA p t α).testBit x = true) :
    ∃ β < 7, (bx (jv p t α 0) (jv p t α 1) (jv p t α 2) (jv p t α 3) (jv p t α 4)
      (jv p t α 5) β).testBit x = true := by
  simp only [bxA, force_eq, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩
  · exact ⟨3, by norm_num, h⟩
  · exact ⟨4, by norm_num, h⟩
  · exact ⟨5, by norm_num, h⟩
  · exact ⟨6, by norm_num, h⟩

/-- The union of `F α` over the base 64 digits `α` of `n`, read until `n = 0`. -/
def orA (F : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih n acc => bif Nat.beq n 0 then acc else
      force (acc ||| F (n % 64)) fun acc' => force (n / 64) fun n' => ih n' acc')

theorem orA_sound (F : ℕ → ℕ) (x : ℕ) : ∀ k n acc, (orA F k n acc).testBit x = true →
    acc.testBit x = true ∨ ∃ α, (F α).testBit x = true := by
  intro k
  induction k with
  | zero => intro n acc h; exact Or.inl h
  | succ k ih =>
    intro n acc h
    have e : orA F (k + 1) n acc = (bif Nat.beq n 0 then acc else
        force (acc ||| F (n % 64)) fun acc' => force (n / 64) fun n' => orA F k n' acc') := rfl
    rw [e] at h
    cases hb : Nat.beq n 0
    · rw [hb, cond_false] at h
      simp only [force_eq] at h
      rcases ih _ _ h with h1 | h1
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨_, h2⟩
      · exact Or.inr h1
    · rw [hb, cond_true] at h
      exact Or.inl h

/-- The residue vectors with zero pattern `zm`. -/
def wm (zm i : ℕ) : ℕ := bif zm.testBit i then 1 else 126
def wz (zm : ℕ) : ℕ := pr6 (wm zm 0) (wm zm 1) (wm zm 2) (wm zm 3) (wm zm 4) (wm zm 5)

/-- All residue vectors with one or two zeros. -/
def WALL : ℕ := (List.range 64).foldl (fun acc zm => bif VMV.testBit zm then acc ||| wz zm else acc) 0

theorem wall_spec : ∀ zm < 64, VMV.testBit zm = true → WALL &&& wz zm = wz zm := by
  decide +kernel

theorem wm_lt (zm i : ℕ) : wm zm i < 128 := by
  unfold wm
  cases zm.testBit i <;> simp

theorem bit126 : ∀ v < 7, 1 ≤ v → (126 : ℕ).testBit v = true := by decide

theorem wm_bit {zm i v : ℕ} (hz : zm.testBit i = true → v = 0)
    (hf : zm.testBit i = false → 1 ≤ v ∧ v ≤ 6) : (wm zm i).testBit v = true := by
  unfold wm
  cases h : zm.testBit i
  · obtain ⟨h1, h2⟩ := hf h
    exact bit126 v (by omega) h1
  · rw [hz h]
    rfl

theorem wz_bit (zm : ℕ) (c : ℕ → ℕ) (hz : ∀ i < 6, zm.testBit i = true → c i = 0)
    (hf : ∀ i < 6, zm.testBit i = false → 1 ≤ c i ∧ c i ≤ 6) (h8 : ∀ i < 6, c i < 8) :
    (wz zm).testBit (ix c) = true := by
  rw [wz, pr6_eq (wm_lt _ _) (wm_lt _ _) (wm_lt _ _) (wm_lt _ _) (wm_lt _ _), ix,
    P6_spec (wm_lt _ _) (h8 0 (by norm_num)) (h8 1 (by norm_num)) (h8 2 (by norm_num))
    (h8 3 (by norm_num)) (h8 4 (by norm_num)) (h8 5 (by norm_num))]
  simp only [Bool.and_eq_true]
  exact ⟨wm_bit (hz 5 (by norm_num)) (hf 5 (by norm_num)),
    wm_bit (hz 4 (by norm_num)) (hf 4 (by norm_num)),
    wm_bit (hz 3 (by norm_num)) (hf 3 (by norm_num)),
    wm_bit (hz 2 (by norm_num)) (hf 2 (by norm_num)),
    wm_bit (hz 1 (by norm_num)) (hf 1 (by norm_num)),
    wm_bit (hz 0 (by norm_num)) (hf 0 (by norm_num))⟩

/-- The boxes of the base 64 digits `α` of `c`, with `β = 1, ..., 6`, cover every residue vector
with one or two zeros. -/
def liftOK (p : ℕ) (t : List ℕ) (c : ℕ) : Bool := Nat.beq (orA (bxA p t) 30 c 0 &&& WALL) WALL

theorem lift_cover {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true)
    (zm : ℕ) (hzm : zm < 64) (hv : VMV.testBit zm = true) (cr : ℕ → ℕ)
    (hz : ∀ i < 6, zm.testBit i = true → cr i = 0)
    (hf : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6) :
    ∃ α β, β < 7 ∧ ∀ i < 6, okv ((jv p t α i + β * cr i) % 7) = true := by
  have h7 : ∀ i < 6, cr i < 7 := by
    intro i hi
    cases hb : zm.testBit i
    · have := hf i hi hb; omega
    · have := hz i hi hb; omega
  have hx := wz_bit zm cr hz hf (fun i hi => Nat.lt_succ_of_lt (h7 i hi))
  rw [← wall_spec zm hzm hv, Nat.testBit_and, Bool.and_eq_true] at hx
  have he := Nat.eq_of_beq_eq_true hl
  have hW := hx.1
  rw [← he, Nat.testBit_and, Bool.and_eq_true] at hW
  rcases orA_sound _ _ _ _ _ hW.1 with h0 | ⟨α, hα⟩
  · simp at h0
  obtain ⟨β, hβ, hb⟩ := bxA_sound hα
  exact ⟨α, β, hβ, bx_sound (fun i => jv p t α i) cr β (fun i => jv_lt hp t α i) hβ h7 hb⟩


theorem Q_of_lift {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true) : Q p t := by
  intro y hy hlo hhi
  -- the mask of the slots divisible by 7
  let zf : ℕ → ℕ := fun i => if h : i < 6 then (if 7 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hzf : ∀ a < 6, zf a < 2 ^ 1 := by
    intro a ha; simp only [zf, ha, dite_true]; split <;> norm_num
  obtain ⟨zm, hzm⟩ : ∃ zm, zm = slots 1 zf 6 := ⟨_, rfl⟩
  have hzm64 : zm < 64 := by rw [hzm]; simpa using slots_lt hzf
  have hbit : ∀ i : Fin 6, zm.testBit i = decide (7 ∣ y i) := by
    intro i
    have := testBit_slots hzf (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hzm, this]
    simp only [zf, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card =
      (Finset.univ.filter (fun i => 7 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hv : VMV.testBit zm = true := valid_of_card zm hzm64 (by omega) (by omega)
  -- residues mod 7
  let cr : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ % 7 else 0
  have hcr0 : ∀ i < 6, zm.testBit i = true → cr i = 0 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : 7 ∣ y ⟨i, hi⟩ := of_decide_eq_true h1.symm
    simp only [cr, hi, dite_true]
    exact Nat.mod_eq_zero_of_dvd h7
  have hcr1 : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : ¬ 7 ∣ y ⟨i, hi⟩ := of_decide_eq_false h1.symm
    simp only [cr, hi, dite_true]
    have h2 := Nat.mod_lt (y ⟨i, hi⟩) (show 0 < 7 by norm_num)
    have h3 : y ⟨i, hi⟩ % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨α, β, hβ7, hall⟩ := lift_cover hp hl zm hzm64 hv cr hcr0 hcr1
  refine ⟨7 * α + p * β, fun i => ?_⟩
  have hi := hall i i.isLt
  have hcri : cr i = y i % 7 := by simp [cr, i.isLt]
  apply key_mod p α β (y i) (t.getD i 0) (cr i) hp
  · rw [← hy i, Nat.mod_mod]
  · rw [hcri, Nat.mod_mod]
  · exact hi


/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftOK p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a5)`, `lo ≤ a1 < lo + n`, `a5 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  force (p / 2) fun h =>
  force (TB p) fun T => force (RR p) fun R => force (OO p) fun O => force (GG p) fun G =>
  force (2 ^ (h + 1) - 1) fun M =>
  force ((T >>> ((h + 1 + 1) * 1)) &&& M) fun m0 =>
  forUp (fun a1 s =>
    force (m0 &&& ((T >>> ((h + 1 + 1) * a1)) &&& M)) fun m1 =>
    forUp (fun a2 s =>
      force (m1 &&& ((T >>> ((h + 1 + 1) * a2)) &&& M)) fun m2 =>
      forUp (fun a3 s =>
        force (m2 &&& ((T >>> ((h + 1 + 1) * a3)) &&& M)) fun m3 =>
        forUp (fun a4 s =>
          force (m3 &&& ((T >>> ((h + 1 + 1) * a4)) &&& M)) fun m4 =>
          force (zeroBits T R O G m4 >>> ((h + 1 + 1) * a4)) fun K =>
          bif Nat.beq K 0 then some s else
          forUp (fun a5 s =>
            bif K.testBit ((h + 1 + 1) * (a5 - a4) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5] s
            else some s) (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a5)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (hp : 0 < p)
    (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
      a5 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5] := by
  simp only [mainCheck, force_eq] at h
  have hra : ∀ a ≤ p / 2,
      (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 hlo hhi h1 h12 h23 h34 h45 h5
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5]) ?_ n lo cs cs' h a1 hlo hhi h1
      a2 a3 a4 a5 h12 h23 h34 h45 h5
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 g12 g23 g34 g45 g5
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ p / 2 →
      Q p [1, b1, c2, c3, c4, c5]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega) b3 b4 b5 g23 g34 g45 g5
  intro c2 s2 s2' hs2 c3 c4 c5 k23 k34 k45 k5
  refine forUp_sound (P := fun d3 => ∀ d4 d5, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 k34 k45 k5
  intro d3 s3 s3' hs3 d4 d5 l34 l45 l5
  refine forUp_sound (P := fun e4 => ∀ e5, e4 ≤ e5 → e5 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 l45 l5
  intro e4 s4 s4' hs4 e5 m45 m5
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h] at hs4
  set m4 := row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) b1 &&& row p (p / 2 + 1) c2 &&&
    row p (p / 2 + 1) d3 &&& row p (p / 2 + 1) e4 with hm4
  have hm4lt : m4 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = decide (m4 &&& row p (p / 2 + 1) a5 = 0) := by
    intro a5 ha5 ha5'
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m4 a5 hm4lt ha5']
    congr 1
    have : (p / 2 + 1 + 1) * a5 = (p / 2 + 1 + 1) * e4 + (p / 2 + 1 + 1) * (a5 - e4) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha5]
    omega
  have hgood : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = false → Q p [1, b1, c2, d3, e4, a5] := by
    intro a5 ha5 ha5' hf
    rw [hK a5 ha5 ha5'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)) 0
  · rw [hk0, cond_false] at hs4
    refine forUp_sound (P := fun f5 => e4 ≤ f5 → f5 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5]) ?_ _ e4
      s4 s4' hs4 e5 m45 (by omega) m45 m5
    intro f5 s5 s5' hs5 hf5 hf5'
    cases hbit : (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (f5 - e4) + (p / 2 + 1))
    · exact hgood f5 hf5 hf5' hbit
    · rw [hbit, cond_true] at hs5
      unfold liftStep at hs5
      split at hs5
      · simp at hs5
      · rename_i c cs
        cases hl : liftOK p [1, b1, c2, d3, e4, f5] c
        · rw [hl] at hs5; simp at hs5
        · exact Q_of_lift hp hl
  · have hk : zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4) = 0 :=
      Nat.eq_of_beq_eq_true hk0
    exact hgood e5 m45 m5 (by rw [hk]; simp)

/-! ## Normalization: scale by a unit, fold signs, sort -/

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem solve_of_sorted (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hQ : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ p / 2 →
      Q p [1, a1, a2, a3, a4, a5]) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) → 1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hx hlo hhi
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 7 := (Nat.coprime_primes hP (by norm_num)).mpr (by omega)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu7 : u % 7 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 6 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 6, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hQt := hQ (f (Tuple.sort f 1)) (f (Tuple.sort f 2)) (f (Tuple.sort f 3))
    (f (Tuple.sort f 4)) (f (Tuple.sort f 5))
    (by have := hm 0 1 (by decide); omega) (hm 1 2 (by decide)) (hm 2 3 (by decide))
    (hm 3 4 (by decide)) (hm 4 5 (by decide)) (hf _).2
  have hget : ∀ i : Fin 6, [1, f (Tuple.sort f 1), f (Tuple.sort f 2), f (Tuple.sort f 3),
      f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 = f (Tuple.sort f i) := by
    intro i
    fin_cases i
    · simp [hg0]
    all_goals rfl
  let e : Fin 6 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 7 * p - 1
  let y : Fin 6 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (7 * p)
  have hy : ∀ i : Fin 6, y i % p = [1, f (Tuple.sort f 1), f (Tuple.sort f 2),
      f (Tuple.sort f 3), f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 := by
    intro i
    rw [hget i]
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 7 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (7 * p) p _ hp0 (Dvd.intro_left 7 rfl) (by omega) (hbne _)
  have h7y : ∀ i : Fin 6, 7 ∣ y i ↔ 7 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have he : e i % 7 = 1 ∨ e i % 7 = 6 := by
      simp only [e]
      split
      · left; rfl
      · right; omega
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu7, Nat.one_mul,
      Nat.mod_mod]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 7 by norm_num)
    generalize x (Tuple.sort f i) % 7 = r at hr ⊢
    rcases he with he | he <;> rw [he] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 7 ∣ y i)).card =
      (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h7y i))
  obtain ⟨s, hs⟩ := hQt y hy (by omega) (by omega)
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((7 * p - 1) * (u * x (Tuple.sort f i))) =
        (7 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (7 * p) = 0
    · exfalso
      have : (7 * p - 1) * (s * u * x (Tuple.sort f i)) % (7 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (7 * p) (7 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 7 * p by omega)
      omega


-- p = 37, a1 in [1, 2]: 2109 prefixes, 91 bad tuples
def c37_0 : PLift (mainCheck 37 1 2
    [0x81a6c6416, 0x91a245d616, 0x63cb202818, 0x65a3211605, 0x1a44911f88f, 0x296788602, 0x2c63d709d, 0x55759f85a, 0x5de546108, 0x31885421b, 0x89e09c34a, 0x15d353646, 0x1e243450606, 0x8860b19e,
     0x6cd75184f, 0xc5922ca895, 0x1f35e05c2e3, 0x11159f759, 0x58444a306, 0x44c5837c9, 0x2c64de221, 0xdc34a55e, 0x79170b146, 0x59c80a859, 0x85a3951d4, 0xa070834f, 0x4848863ce, 0x56061d587,
     0x70b09b758, 0xf21f7a4718, 0x1d80f4465d0, 0x3105c525d, 0x162c8444349, 0x50f4dd5e0, 0x587309745, 0x61d1dc154, 0x7149196908, 0x5946e01cc, 0xf8c6857718, 0x6950a05c6, 0x3c45576cc, 0x42946a2247,
     0x35e7502a2, 0x1e6d85e2095, 0x1a7625d9611, 0x42258e60a, 0x7c80d138c, 0x1059d11438a, 0x7506cb107, 0xc41284f68e, 0x85064b588, 0x6647de352, 0x64d189755, 0x136166605c3, 0x236c365d4d7, 0x5907205d3,
     0x1c44e8463c3, 0x15951d88f, 0x38d05de649, 0x89e45b85a, 0x2c435e414, 0x85c6de353, 0x5105d87c4, 0x420b6cd4cf, 0x207622293, 0x39e259194, 0x1935b896753, 0x7d0360859, 0x15d699112, 0x50c75c4c5,
     0x213105c768f, 0x10b614559, 0x56461f70a, 0x50341820b, 0x338a3cc690, 0x2140d52c7, 0x4605df54b, 0x3212d55cf, 0x3cc40b117, 0x1d5a178b54c, 0x21e18d4db, 0x28f48d447, 0x7ca85e652, 0x18d782215,
     0x78949f584, 0xf7436d2259, 0x3cb2121e1, 0x48555960b, 0xdf2d15e1, 0x119793697, 0x1a48331e546] = some []) := ⟨by decide +kernel⟩

-- p = 37, a1 in [3, 3]: 816 prefixes, 81 bad tuples
def c37_1 : PLift (mainCheck 37 3 1
    [0x237577d56a0, 0x13c90d25d0, 0x43538ce7d6, 0x74523dc61f, 0x6384615496, 0xd75a7ca8a3, 0x51b61e81c, 0x1135e89681f, 0x86371019e, 0x32114f491, 0x6971c48dd, 0x722218556, 0x35b41d3c2, 0x2903cb086,
     0x5d314c3e2, 0x1928963a1, 0x7a349a51d, 0x1f1e462389d, 0x27517d73c7, 0xf19e09d501, 0x80735f209, 0x217ce48278f, 0x1174d67d1, 0x49784640d, 0x592682351, 0x5065d0485, 0x7cd908807, 0x1a280f54e,
     0x3e049439a, 0x1a205578a, 0x752459721595, 0x816715654, 0x1251e196117, 0x5a085474e, 0x8ca18d847, 0x22345f69c, 0x84d7e349c, 0xe03d1219, 0x215415187dc, 0x25d81f4db, 0xb71d11304a, 0x29e882312,
     0x606247124, 0x6e33533c9, 0x209196098, 0x59b0e0259, 0x74f60511c, 0x6c34195d6, 0x1c829c0e4, 0x2029d78b913, 0x59a209153, 0x3926e274f, 0x23295258216, 0x6a2297495, 0x2439a45b4e3, 0x48b6c240e,
     0x5a00d874e, 0x1d0465d4821, 0x5248da490, 0x2079093db, 0x71b7cf201, 0x81d412071a, 0x51f14788e, 0x6203347442, 0x79c458088, 0x44848261f, 0x48f08c7d5, 0x55c844d1cf, 0x6233d3422, 0x5d66d509e,
     0xb79f103312, 0x13557c94c2, 0x2409d3d561c, 0x788598149, 0x394688085, 0x497c8799, 0x1b09a55d30f, 0x3d45c6743, 0x4557c7724, 0x1c7832993dd, 0x88754a61f] = some []) := ⟨by decide +kernel⟩

-- p = 37, a1 in [4, 4]: 680 prefixes, 81 bad tuples
def c37_2 : PLift (mainCheck 37 4 1
    [0x41a364f70b, 0x8996c63c5089, 0x11045d65c, 0x70d0903e2, 0x2d16457d7, 0x1089e7236cb, 0x1215a45b396, 0x79d4cb802, 0x641561458, 0x35c3c240c, 0x68f1d1602, 0x11538a3c9, 0x8465cd49b, 0x39c4df818,
     0x3420c93df, 0x683210657, 0x205d17554d8, 0x48328b5d5, 0xd386585849, 0xa1d532389a, 0x2ce54715b, 0x8929e2d5, 0x49619510d, 0x5d12cd7a4, 0x941f3cd0a2, 0x6d8096417, 0x189584098, 0x146535cf760,
     0x5a0cf399, 0x9069f391, 0x6c611640b, 0x201973553ca, 0x46468e7ca, 0x12255635b, 0x1a55e6d9102, 0x7c2790741, 0xb1918224d7, 0xe7888d680c, 0x3df911255, 0x2038c44f212, 0x1c30f5df6a2, 0x3d7304295,
     0x10f5db412, 0x6176c888f, 0x489855651, 0x84f31f89c, 0x24c0cd751, 0xf66339d605, 0xd84a0da795, 0x4827d9407, 0x7a35103d2, 0x8874d8846, 0x5c2549505, 0x108350582, 0xf241562617, 0x5a24177d3,
     0x1825209f456, 0x111d64d87e1, 0x7a321f3d7, 0xa61470b7a0, 0x8088c625e, 0x31b617093, 0x1704d8df74f, 0x2c7312384, 0x1725168f484, 0x207a434c2d2, 0x6a01994d8, 0x56150a71a, 0x125e17cd223,
     0xd2c6223704, 0xd14279f484, 0x90f15b5c6, 0x8161551499, 0x93184359, 0x36440a7c4, 0x4d4304355, 0xd42175b88c, 0x19a55d147, 0x1948634440f, 0x214c72952d9, 0x1f5de0512cf] = some []) := ⟨by decide +kernel⟩

-- p = 37, a1 in [5, 5]: 560 prefixes, 46 bad tuples
def c37_3 : PLift (mainCheck 37 5 1
    [0x1b9171191a3, 0x8cc3d741b, 0x7912503214c1, 0x1669951e8e1, 0x921d025a, 0x81d624254, 0x1341a84d5ca, 0xb2a30cc393, 0x1f5138ce15d, 0x278b84e453, 0x1551d28c341, 0x1b8d091c792, 0x44c595852,
     0x1564f241458, 0x2458261f49b, 0x152ce74324c, 0x125171468da, 0x40b5cd04c, 0x65f14a6a2, 0x1d190852814, 0xb706457620, 0x26180675b, 0x91149c546, 0x45936c354e, 0x746293095, 0x8196cd20b, 0x71885e551,
     0xd6d05d384f, 0x138cb8591c6, 0x88a487251, 0x2364a1d4892, 0x6cc8d149f, 0x7531da642, 0x1204770a0d0, 0x9e510483, 0x8e351486, 0x8df39d461, 0x6510ce495, 0x7a030b293, 0xa4431d54d8, 0x1e49960a695,
     0x8a4133d8, 0x61581b253, 0x144a03860cc, 0x651393205, 0x35308a188] = some []) := ⟨by decide +kernel⟩

-- p = 37, a1 in [6, 7]: 819 prefixes, 81 bad tuples
def c37_4 : PLift (mainCheck 37 6 2
    [0x50f9091a2, 0x134560857db, 0x164ce050703, 0x31e421c65b, 0x1a1cf601243, 0xde5cb524, 0x521809616, 0x86d2156357, 0x4cd81d5c9, 0x1644e49b220, 0x100e159b5d8, 0x1334339b456, 0x5991db05d, 0x5c804f55e,
     0x90f5db747, 0x245881d0297, 0x159167c44d1, 0x1b04f688247, 0x65d9264683, 0x28d71d050, 0x3cd89915d, 0x1a42db560, 0x56359839b, 0x122825d518b, 0x39341b0da, 0xa4068d350f, 0x85cb8cd3e4, 0x132825e4746,
     0x1c6486a0910, 0x174476e4110, 0xe6193db7c5, 0x21008a39f81a, 0x20f61a0c5, 0xf3994e484a, 0x20170f6c6, 0x190482565db, 0x3c261021a, 0x6cf6a4818, 0x206d851e10e, 0x91b2df8d5, 0x55289b8de, 0x445ca606,
     0xdb216657, 0x1f29530475a, 0x181ce15d3dc, 0x10d49b422, 0x2142c688e, 0x5172d091f, 0x176dd8d3247, 0x24c2c16c8, 0x3d785f2d4, 0x6a04d15df, 0x7014c86d7, 0x651252544, 0x485583ca, 0x22954da264,
     0x4824a7ce, 0x4cb45510f, 0xdd24c6a0, 0x5d6224559, 0x7e16cc04f39e, 0x2264870639b, 0x1230e402198, 0xe2c37148d9, 0xa608712187, 0x74a0573da, 0x69d79790f, 0x758e64d05d, 0x51879b0d2, 0x34b70a5a3,
     0x58e181211, 0x717201598, 0x445d68c4de, 0x5d8301508, 0x4d97d8907, 0x213561895d9, 0x1e274e6d8, 0x76409768d, 0x58529190e, 0x64121234e, 0x5c1106611] = some []) := ⟨by decide +kernel⟩

-- p = 37, a1 in [8, 18]: 1001 prefixes, 40 bad tuples
def c37_5 : PLift (mainCheck 37 8 11
    [0x13183617408, 0x128c640474d, 0x148c39b098, 0x193c1786398, 0x78d39b0d4, 0x4cf501098, 0x7d821455a381, 0x2185a430e, 0x22459938a, 0x1328265e5d5, 0x50d79321b, 0x838a7241da, 0x44a1a3747, 0x64b09875c,
     0x5565744b, 0x7c73a3710, 0x2d954a7d3, 0x2429c558593, 0x164a254c046, 0xd579974d, 0x4024df34e, 0x574e4cd189, 0x4503c9364, 0x750260793, 0x70f746818, 0x31854e092, 0x79754d49b, 0x236646cf347,
     0x15c7560ce, 0x1c4c239b75a, 0x665e4e0217, 0x52d141b7e3, 0x71849788c, 0x418944d907, 0x90e48765d, 0x88c48a563, 0x1858248a21f, 0x1f4488db792, 0x6482ce501, 0x51d61e662] = some []) := ⟨by decide +kernel⟩

theorem sorted37 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 37 / 2 → Q 37 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 18 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c37_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol37 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 37 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 37 ≤ s * x i % (7 * 37) ∧ s * x i % (7 * 37) ≤ 6 * 37 :=
  solve_of_sorted 37 (by norm_num) (by norm_num) sorted37

-- p = 41, a1 in [1, 20]: 8855 prefixes, 90 bad tuples
def c41_0 : PLift (mainCheck 41 1 20
    [0x718857282, 0x1a4867c5414, 0x8e071b2d5, 0x6212644e6, 0x7625444c3, 0x62259d90a, 0x2d82a74c6, 0x7e63e26d0, 0x1c5de9e421f, 0xa4047170cf, 0x1907e29e1, 0x1aa0715120c, 0x79119f09c, 0x1698528d8d1,
     0x1c7cf1598e7, 0x1154d114e, 0x240561684e, 0x1c5da4070a5, 0x5958849da, 0xf8129458dd, 0x2e52145e3, 0x14962719746, 0x22a20e381a, 0x995ca10e, 0x1528b49c0a1, 0x9c95487cc, 0x1177d5313, 0x1191b088286,
     0x23681293364, 0x126224e8645, 0xf31229c964, 0x45e765392, 0x9d07d5691, 0x69d5c135b, 0x14390a251dd, 0x1c94649351b, 0x26a1b20a89e, 0x1211e28d063, 0x170a2a0d790, 0xe09f60d855, 0x2308aa145da,
     0x124c65689d9, 0x1044e2a22e7, 0x288d3657695, 0x37d81de381, 0xc3508815a3, 0x963756414, 0x160976da415, 0x7536dc517, 0x581e51d404, 0x45b1e715d, 0x273c63a8749, 0x130d55dea0f, 0x1436d12e1,
     0x38a96065e, 0x90f64b51f, 0x247083657, 0x20e29149c, 0x1f08b5185c6, 0x260465563d2, 0x2329c651120, 0x1f81440690c, 0x11f59d3d5, 0x41b29e460, 0x256e364f29e, 0xb2909128dd, 0x70b7db243, 0x975c68205b,
     0x1624b54419b, 0xb366746687, 0x2870b95530e, 0x6d9686527, 0x58e227a12, 0xf44e94d65d, 0x657183562, 0x7c624b9e8, 0x221176a7648, 0x4888df6e7, 0x711e85a059, 0x34859761d, 0x4c14956e7, 0x6c18082ca,
     0x111d56654c9, 0x44606199b, 0x69cb501461, 0x6615a78cd, 0x39286890c, 0x17822903d3, 0x1c0991d4986, 0x59272831a] = some []) := ⟨by decide +kernel⟩

theorem sorted41 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 41 / 2 → Q 41 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 20 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c41_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol41 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 41 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 41 ≤ s * x i % (7 * 41) ∧ s * x i % (7 * 41) ≤ 6 * 41 :=
  solve_of_sorted 41 (by norm_num) (by norm_num) sorted41

-- p = 53, a1 in [1, 4]: 11101 prefixes, 86 bad tuples
def c53_0 : PLift (mainCheck 53 1 4
    [0x45fa2a5c3, 0x30819eb12, 0x205c56c1228, 0x9ec3ebd2a, 0x96c647827, 0xb339d55a8, 0x9e4313233, 0x5a68a8484, 0x3abbe6752, 0x4631e6720, 0xb5eaa814c, 0x114cfacc061, 0x8121199a2, 0x945a08760,
     0x2db18b964f2, 0x121889270a0, 0x393bc324a, 0xe45ae8cf, 0x76e1ab3a2, 0xae2386768, 0x6a4bdf40f, 0xb667ef2a5, 0x2ccee8ea657, 0x24fbd5123, 0xa19422025b, 0x1db5cbe51e4, 0x617a6322f, 0x56c5c120a,
     0xb4c5a3120, 0x422c5561c, 0x52e3093e5, 0x31ba271d2, 0xb17bc34dd, 0x68d46c704, 0x75aceb917, 0xc0625e955, 0x40a1d6698, 0x149c7089459, 0xe8c56652b3, 0x19c4f455213, 0xb9e76da16, 0x89215f72a,
     0x45e826bd8, 0x20641f5cd, 0x5d53490c2, 0xa8e0c86c7, 0xa1a2aa568c, 0x72a413bec, 0xca55e85a2, 0x249b034752c, 0x4333480ea, 0x460227165, 0x23561c5223, 0x1dccea6d4d5, 0x8521ec957, 0x6ab92e165,
     0x31ec937e4, 0x64762d3d6, 0x5e64b2b25, 0x7c92c2612, 0xa53ec756, 0x7eb89b86e, 0x55b40a7b3, 0x14f720cab, 0xb7d548560a, 0x9884d7be1, 0xc9074fab4, 0x8a0bda450, 0x8696c4963, 0xb4a9c78c9, 0x953b94a5f,
     0x68b9cab71, 0x8f4960ceb, 0x60ec5ab0a, 0x1cc5e522c, 0x18490aa50, 0x1963e4c65, 0x624beb4dc, 0x884817d4, 0x6d376b706, 0x495206702, 0x2d0647d54b3, 0x6e4120989, 0xc9211e32c, 0x41ab2d8f1, 0x427b227ae] = some []) := ⟨by decide +kernel⟩

-- p = 53, a1 in [5, 8]: 6665 prefixes, 84 bad tuples
def c53_1 : PLift (mainCheck 53 5 4
    [0xea4dce0b6e, 0x89d26b802, 0x391c437c8, 0x7e49f0831, 0xc12a0858b, 0x103e48d4571, 0xc9e3d668e, 0xa8f6901a3, 0x764299a5e, 0xbd25dc769, 0x69572a3f0, 0x6877604e4, 0x132eb5da206, 0x221090ed52b,
     0x7d09ae764, 0x587411ce6, 0x945328233, 0x6a0905b6e, 0x9925061dc, 0x1a3ad6572f2, 0xbd06d8324, 0xb0e1e2a42, 0x88b48e919, 0x25e673387, 0x7b4306650, 0xe610c7350a, 0xa492eead8, 0xc2a8a509a,
     0x2042da04cda, 0x5c356f42c, 0x146890a20de, 0x2b96d16a342, 0x9a7a4282b, 0x85693b5d, 0x95ca01626, 0xc6c955518, 0x64abec3d0, 0x15b45c2de, 0x643ad7268, 0xc8cc219da, 0xba17e54d1, 0x7631efaa0,
     0x2b24d6525, 0x2a6062b155c, 0x8de64d6f3, 0x39b56514c, 0xbdf81c628, 0x39a14c98b, 0xa0a2f341f, 0x206e68a1ac4, 0x9a95f19e, 0x275813dd72e, 0x312d2f39df, 0x35c1425db, 0x6ad402718, 0xacb70dcd6,
     0x39e5a89308, 0x4f449d859, 0x7550f17ad, 0x34e8a5b60, 0xb5b958cd9, 0x7c9823c4d, 0xb0439f8e9, 0x7c84f0c4c, 0x21aa09cd7, 0x4a2809c5b, 0xaeda04a61, 0xb24553982, 0x2b06d52e5, 0x6cbac1095,
     0x348db2c83c5, 0x4a56847e4, 0x1243d3b15, 0x6ab51e0c5, 0x3925c48aa, 0x94a6aace3, 0x14c890927, 0x806b62756, 0x4274630e9, 0xa2b6c23e9, 0xc6a522557, 0x10a8abf3455, 0x2714aa6e9, 0x8a99a3272] = some []) := ⟨by decide +kernel⟩

-- p = 53, a1 in [9, 26]: 5985 prefixes, 61 bad tuples
def c53_2 : PLift (mainCheck 53 9 18
    [0x8aaa1d047, 0x80d899903, 0x281c861a7c1, 0xb081d7a50, 0x278c5badcac, 0x1148f205361, 0x85925f0a1d, 0xac80c703, 0x1f2c770f973, 0x70fa2ace1, 0x51f98380b, 0x81c48f507, 0x907355aea, 0x71279f094,
     0xb2f5a2b9c, 0x3c9902a8e, 0x823d1d59a, 0x6c1496562, 0x6aea2b31c, 0xab430eb57, 0x8ed5d0a13, 0x4847dab0d, 0x7929a7cd4, 0x20fc8a5b4, 0x34351957295, 0x2de0a2b24, 0xbcd9a49c8, 0xb9d5e8819,
     0x849553ab3, 0x8d8817c6d, 0x3429821f8c9, 0xb1ab59196, 0x11c95762c, 0xc0e364aaa0, 0xd0c416467, 0x243ed6b3894, 0x4246f48e7, 0xacb8e4272, 0x3acf72a0ac, 0x31d45bcea, 0x48e30f06c, 0x329926117a7,
     0xbd35ea46c, 0x142293460ea, 0x6e22ecb9d, 0x3a8ac81d7, 0x8c299d90d, 0x80a4e692f, 0x6ae7452d22, 0x2a8875c419c, 0x45709a734, 0x13b2f90870e, 0x8db55241, 0x62d0a0428, 0x7e7c8dbed, 0x18b23ccb1d7,
     0x55c0da623, 0x1b1b441f814, 0x1207cd663, 0x71183435a, 0xb8daa58c3] = some []) := ⟨by decide +kernel⟩

theorem sorted53 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 53 / 2 → Q 53 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 26 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c53_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol53 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 53 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 53 ≤ s * x i % (7 * 53) ∧ s * x i % (7 * 53) ≤ 6 * 53 :=
  solve_of_sorted 53 (by norm_num) (by norm_num) sorted53

-- p = 73, a1 in [1, 3]: 23346 prefixes, 65 bad tuples
def c73_0 : PLift (mainCheck 73 1 3
    [0x8761aeebe, 0xb07c20335, 0xb0656e909, 0x510fa4d08, 0x1f5ca1afc, 0xc622b23ec, 0xcc51d98bb, 0xe5de84691, 0xe08ba3665, 0x6f6ca31f5, 0xd6ee2a057, 0xd4d1fa4b1, 0x6cdbca521, 0x302579ef2, 0x1cf516959,
     0x3a7c6d25f, 0x2f556aa4a, 0xdbd44ea83, 0x2a1f2c4a6, 0x10e5539e1, 0x9eb93d6c8, 0xfee763875, 0x9d4ebc560, 0x734e9ec4, 0x22c3516ff, 0x4ef386a6a, 0x89bd6c22a, 0x1e967ccf6, 0xf7f1ea8ec, 0x7f3edbe09,
     0x544377768, 0x3335c626a, 0x4452bbca8, 0x7bca52f43, 0x2f149a22b, 0x25970a6e2, 0xf6025e9da, 0x9b31fa336, 0x2bdbaa49c, 0x5f4f5422b, 0x146cfc495, 0xba92b87a1, 0xacaee88ba, 0xafbfed99d,
     0x254e67cdfed, 0x26b383d5d, 0x61f289ef8, 0xfece178fb, 0x447ee6c5f, 0x33f664190, 0xa29212665, 0xebf755967, 0xb771f9313, 0x76411804e, 0x12d4af79d, 0xb37a012e9, 0x9879e540b, 0xfe55e79b4,
     0x951a4ffd5, 0x914e065f6, 0x265ce6e35, 0xaef2682d9, 0xa384d25de, 0xaf119d5ce, 0x2074ef3ab] = some []) := ⟨by decide +kernel⟩

-- p = 73, a1 in [4, 5]: 12529 prefixes, 60 bad tuples
def c73_1 : PLift (mainCheck 73 4 2
    [0x29dab331e84, 0xcd3ec86e4, 0x5a83bf623, 0xfba774d9, 0xdc765ef60, 0x895aaefdc, 0xd483cc8b2, 0x8c7aa0430, 0x5b45c60e7, 0x8ab85a446, 0x6b2aab4bb, 0x98575e5af, 0xd9c688d2b, 0xe06fadfe4,
     0xe98d53685, 0xa5ae44f30, 0xdccc2c15a, 0x24aae1fa2, 0x268d70bdd, 0xa9dc7728b, 0x30f6fbdc8, 0xb488ecafb, 0x75c5d1788, 0xed2cc6a2, 0xc4a3e2c9b, 0x522fb21ae, 0x62d77247f, 0x978d532c, 0x3f5eeacb0,
     0xe3a2afaa0, 0xebe50e347, 0x2758731cd, 0x72bd09a98, 0x5b23a6689, 0x319dcf2b5, 0xf410ea8ce, 0xa7bcb4582, 0x69e5e8382, 0xe3079f605, 0x86e805e27, 0x3542c9613, 0x3b4fed92c, 0x82c984aff, 0x6beeab70,
     0x1324133e3ec, 0x370a612199, 0xcf9071b4, 0x2a9474c3099, 0x1d6fa999d, 0x307465ae0bd, 0x95447f7e0, 0x22cffb660ef, 0xa2a048656, 0xee5217cd5, 0xd21ea69e5, 0xc20083dcc, 0x3e350d5ff, 0x5cafa4bfc,
     0xdeaac52f1, 0x9b46e03ff] = some []) := ⟨by decide +kernel⟩

-- p = 73, a1 in [6, 10]: 22625 prefixes, 77 bad tuples
def c73_2 : PLift (mainCheck 73 6 5
    [0x5e44de82da, 0xa0f0f8cc7, 0x3063ffe63, 0x4d66f2443, 0xf7655d844, 0x14b9a229442, 0x4fd35e403, 0xfbda037b8, 0x3c64f2a2c, 0x72a8e1e86, 0xd05e32743, 0x1d5b16991, 0x554fd6ef2, 0x308821ddc,
     0xcf706bd9f, 0xe38567e9, 0x3a88be26b, 0xfcc787415, 0xc69ed921d, 0xcab4932b3, 0xcea8036d8, 0x83085856b, 0x4484b3b17, 0x7739db30a, 0xa4af7b4b4, 0x7065a457c, 0x5ada84872, 0x40f38918c, 0x808db79b3,
     0x14e69f8eb, 0x124310e94, 0x8330617d0, 0x12d62f660ba, 0xf3de4e137, 0x968773da9, 0x7da13aaf3, 0x5e1d39151, 0x444979bc5, 0x6e8d052f9, 0x6103881e0, 0x5231fb215, 0x1a0e73b6f, 0x3e1fbbb5e0a,
     0xf82176e90, 0x5533a6b59, 0x307d6d36c, 0x402e1ea1c, 0x250d96c23, 0x12a0b5f5a42, 0xded0f5ae0, 0x56d781260b, 0x4791145cd, 0x811f9e7fb, 0xf681168e4, 0x6cd090e9a, 0xd92370a47, 0x153ac65ea,
     0x13e59cc18, 0x65fa532ab, 0xa2e166ed, 0xcdac04638, 0x2e710583178, 0x87e71d682, 0xa14197067, 0x79f2bca65, 0xdb2de96e2, 0x27679d21c, 0x2e07e5492a, 0xf1c942613, 0xe46adcf98, 0xb3c8c940e,
     0xccaa513b6, 0xd9b6b89f, 0x5972719ca, 0xd4649d6a3, 0x6378d5fe8, 0x234abf4d072] = some []) := ⟨by decide +kernel⟩

-- p = 73, a1 in [11, 15]: 13125 prefixes, 96 bad tuples
def c73_3 : PLift (mainCheck 73 11 5
    [0x3ec098dd308, 0x1acd702d4b, 0x54b382a9d, 0x25d14703647, 0xcc2ae92fb, 0x85f060e22, 0xe4c6897c8, 0xbb2e84aa8, 0x15ad88c7fd7, 0x20ede0b10, 0xd41aab6f3, 0xfcc72ad3, 0x84973c75, 0x211c3d913,
     0x8a632520b, 0x320221d71, 0xe5c7aef04, 0xf434d766a, 0x9334a319d, 0xd358c2938, 0x3267f8383, 0xf95191e45, 0xf958853e5, 0xd0bd99425, 0xbe06f8d4d, 0x3022dbe998e, 0x2f12020f323, 0x57bd819ef,
     0x3b424496d, 0xa09f3b56e, 0x2eef01d63, 0xc51bce272, 0x96380989d, 0x22fe4eb1e, 0xf69383fb2, 0x1b4ea31dc, 0x73e5c9091, 0xcc9427853, 0x38b084656, 0x5a987c503, 0xf43264b4b, 0xbad80e543,
     0xd99409127e, 0x9cfbcdef2, 0xf6ca4a0af, 0xef1ba3a41, 0x9a1578c49, 0x77fee775, 0x109da8aef, 0x38381d7e1, 0x269d1d03370, 0x4a4f1c0af, 0x231769322, 0x5efc4d481, 0xbafb01735, 0x33f39eb8d,
     0x353a65e5e3c, 0x32587104d, 0x40b1fcc2e, 0xbbb4a05c1, 0x755fb5644, 0xbad91fc02, 0x21b7c7d56, 0x3d55b67c083, 0x867a5b1f7, 0x39655f33093, 0x45bac796c, 0x8312309bc, 0x598e50bc, 0x264f2d39b,
     0xfab06282d, 0x3067d947b, 0x30873c07a, 0x27d4ba4df, 0x60b89a0cc, 0x9a46730ab, 0x9e486b244, 0x9fdd8745a, 0x34498f48c, 0xc7590856c, 0x50dcc8ee5, 0xba05d83c8, 0x7816cf3b7, 0x1855f70882e,
     0x909626b82, 0x842bdc651, 0x386ac1855, 0x1468e183b, 0xb5e0e16ec, 0x45f0d6df1, 0xe4ce92443, 0xb0372e4ab, 0xefa67f9f, 0x863a62053, 0x929ee955, 0xba6c16ad5] = some []) := ⟨by decide +kernel⟩

-- p = 73, a1 in [16, 36]: 10626 prefixes, 44 bad tuples
def c73_4 : PLift (mainCheck 73 16 21
    [0x1ca4a12cd, 0x2a4253de64e, 0x176371f54, 0x7f6c01b5b, 0x409c0c47c, 0xf97427c42, 0x7a4f88513, 0xd7970447d3, 0x1f52a98f4, 0xf6c14388b, 0xb7af878ac, 0x16f737fb0, 0xda540549a, 0x1e78652a6,
     0xdb3910b86, 0xe3baac0d8, 0x163b550ba, 0x2c1d10eeb, 0x54596d4b3, 0xbdddcb1e1, 0xcacde8ecc2, 0xca5dadf8c1, 0x915c417e0, 0x1eba468cd, 0x8bac95a5b, 0xf2127bc33, 0xde2cd7ffe, 0xa9a14e2b1,
     0x30fb2fc55a5, 0x1ac8695ddab, 0x79405d4d9, 0xf8e1e5f5d, 0x2c34cf4b9, 0x3d68553443e, 0xc05dafd58, 0x3eb759e3913, 0x96b9fe1a6, 0xeae54d788, 0x3a4f97f216e, 0xc61c9015c, 0x32a407c89, 0x166f9bf72,
     0xb64a71357, 0xfcc25ea206] = some []) := ⟨by decide +kernel⟩

theorem sorted73 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 73 / 2 → Q 73 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 36 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c73_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol73 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 73 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 73 ≤ s * x i % (7 * 73) ∧ s * x i % (7 * 73) ≤ 6 * 73 :=
  solve_of_sorted 73 (by norm_num) (by norm_num) sorted73

-- p = 107, a1 in [1, 1]: 26235 prefixes, 0 bad tuples
def c107_0 : PLift (mainCheck 107 1 1
    [] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [2, 2]: 24804 prefixes, 4 bad tuples
def c107_1 : PLift (mainCheck 107 2 1
    [0x2507f166a, 0xbaf01e441c, 0xbdc80d4eb, 0x65a4bf945] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [3, 3]: 23426 prefixes, 5 bad tuples
def c107_2 : PLift (mainCheck 107 3 1
    [0x13ca482b35d, 0xf9ce6784a, 0x807e9c494, 0x5f13604c6, 0x295ebc10808] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [4, 4]: 22100 prefixes, 2 bad tuples
def c107_3 : PLift (mainCheck 107 4 1
    [0xa1c761507, 0x6cc85f5a7] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [5, 5]: 20825 prefixes, 3 bad tuples
def c107_4 : PLift (mainCheck 107 5 1
    [0x60d77b7e5, 0x34b8c0510fa, 0xf16cff444] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [6, 6]: 19600 prefixes, 5 bad tuples
def c107_5 : PLift (mainCheck 107 6 1
    [0x12b32ab31cf, 0xedf719152, 0x7f2303471, 0xd2a840362b, 0x37e78829257] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [7, 7]: 18424 prefixes, 2 bad tuples
def c107_6 : PLift (mainCheck 107 7 1
    [0x3322956d902, 0x1a171f4f9] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [8, 8]: 17296 prefixes, 2 bad tuples
def c107_7 : PLift (mainCheck 107 8 1
    [0x48374a4a95, 0x913c28220] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [9, 9]: 16215 prefixes, 3 bad tuples
def c107_8 : PLift (mainCheck 107 9 1
    [0x8ca4dc5667, 0x2d09b994fe2, 0x882ce64a1] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [10, 11]: 29370 prefixes, 1 bad tuples
def c107_9 : PLift (mainCheck 107 10 2
    [0x237d813b490] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [12, 13]: 25585 prefixes, 4 bad tuples
def c107_10 : PLift (mainCheck 107 12 2
    [0xdb0f2e290, 0x13196c4b0, 0x6123d57f7, 0xb690c06bd6] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [14, 15]: 22140 prefixes, 4 bad tuples
def c107_11 : PLift (mainCheck 107 14 2
    [0xbe7e11ac4, 0x3856824dca, 0x64d9aa17e2, 0x20d8b8a55ba] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [16, 18]: 27455 prefixes, 15 bad tuples
def c107_12 : PLift (mainCheck 107 16 3
    [0x8854de09c, 0x259d52ced, 0x95d47b192, 0x41629ad6a, 0xe6898b4a7, 0xf8f0d0b8b, 0x2d0db91c352, 0xf99ec5534, 0x2de59d45a16, 0x20879a8f75b, 0xf049e67d0, 0xb9006bdf6, 0x36a0a8671, 0x231559f9420,
     0x19cbb2fa622] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [19, 22]: 27439 prefixes, 6 bad tuples
def c107_13 : PLift (mainCheck 107 19 4
    [0x483bb1a2b, 0xa8c23579f, 0xe932f9864, 0x99aecda9d, 0x496f9f275, 0x1919b858490] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [23, 29]: 28826 prefixes, 8 bad tuples
def c107_14 : PLift (mainCheck 107 23 7
    [0x1086e6a8d8a, 0x227bd0528, 0x373d336e867, 0x1998da07f, 0x5958b1f06, 0x678a92c63, 0x491c612e9, 0xcd41eddead] = some []) := ⟨by decide +kernel⟩

-- p = 107, a1 in [30, 53]: 17550 prefixes, 2 bad tuples
def c107_15 : PLift (mainCheck 107 30 24
    [0x7ff5c64af, 0xc753b6591b] = some []) := ⟨by decide +kernel⟩

theorem sorted107 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 107 / 2 → Q 107 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 53 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 19 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 23 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_13.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 30 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_14.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c107_15.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol107 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 107 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 107 ≤ s * x i % (7 * 107) ∧ s * x i % (7 * 107) ≤ 6 * 107 :=
  solve_of_sorted 107 (by norm_num) (by norm_num) sorted107

-- p = 47, a1 in [1, 3]: 6095 prefixes, 64 bad tuples
def c47_0 : PLift (mainCheck 47 1 3
    [0x56344710a, 0x58d76ba90, 0x8589e26c5, 0xd444727290, 0x6cc2de1ed, 0x52aa5e64a, 0x44b7eca25, 0x22acca985a7, 0x40eb4c5a5, 0x8624183321, 0x785654498, 0x702750222, 0x491b4824a, 0x623ce9db,
     0x5494f2d0, 0x89a7d2167, 0x2e29d7db09c, 0x1111739f1ee, 0x1e5d322c165, 0x39a19779b, 0x5458df4c9, 0x3d5917113, 0x1db3ce886, 0x6a54dfb24, 0x9ca7984ec, 0xa8c9547a7, 0x23a2686c72b, 0x738a8ee583,
     0xa11a525da, 0x1a0756b54, 0x223760a5e, 0x41b655a8c, 0x60875c469, 0xb1a990524, 0xa53463a88, 0x5576ca0cf, 0x49980684b, 0x7972610c4, 0xb2134a5a6, 0x32dae855c, 0x9442583a3, 0xa5fad5628, 0x7553a3243,
     0x3422254c6, 0x222ceb4c0c8, 0xa4a2d93a0, 0x822ad4a8b, 0x209b645da, 0x28558c6a0, 0x916b5388f, 0x13811595347, 0x9e526162a, 0x30f7031cd, 0x40499ba8b, 0x6d38170c4, 0x526927b55, 0x13650a6362e,
     0x6de412893, 0x866525902, 0x74b1c57e6, 0x6631696c, 0x84470a760, 0xb5d560a23, 0x628dea25] = some []) := ⟨by decide +kernel⟩

-- p = 47, a1 in [4, 4]: 1540 prefixes, 66 bad tuples
def c47_1 : PLift (mainCheck 47 4 1
    [0x2515a85c20c, 0x10957083d9, 0x135622a0085, 0x18b9e09ac, 0x48eac5998, 0x3db419b5a, 0x281c8e2b0e, 0x35da573e1, 0xaa11e4990, 0x1121a1887, 0x7ccad650e, 0x1a37a0b09, 0x806642515, 0x3c260eb26,
     0x157ad6c8964, 0xb1e4e5307, 0x9e04ec307, 0x1a5811757, 0x621649a9c, 0xa0629c3e2, 0xa1609b5d5, 0x1a09484a3, 0xe880a464, 0x7c421331e, 0x521798305, 0x9c9b2419e, 0x85164f486, 0x9a9e341c, 0x6c63d289c,
     0x2ab8da428, 0x2163ad369, 0x6a7964089, 0x293261441, 0x61a4ec7d4, 0x44124e725, 0x3ad490ad6, 0x64c7de3ad, 0x5c226579a, 0x985ae3548, 0x293e8b93450, 0x71639552d, 0x39380c52b, 0x520ad885f,
     0x6e61e3408, 0x1a70a1dd5e9, 0x2151628e8, 0x6549a968a, 0x6ab8118d3, 0x70b402811, 0x49845019c, 0xa49947d2, 0x424a5175c, 0xacd7a6707, 0x144848920, 0x7c879c3ae, 0xa487033e8, 0xa5c1d97ed,
     0x7cbb47686, 0x54fa577a6, 0x9819d1b21, 0x1119a5597, 0xa576ce65f, 0x8e69c6ad1, 0x35719b85f, 0x29c4a706a, 0x9ab5de312] = some []) := ⟨by decide +kernel⟩

-- p = 47, a1 in [5, 6]: 2470 prefixes, 84 bad tuples
def c47_2 : PLift (mainCheck 47 5 2
    [0x71423da49e, 0x4cab68a91, 0x45420b102, 0x6c39c5acc, 0xa910a871a, 0x2a90e62668d, 0x3dc4423a4, 0x6c42e51e2, 0x60ea6a9a2, 0x2a5da20ea66, 0x4458a8b63, 0x60e51ea43, 0xb1a79d80c, 0x3a05ae6910,
     0x3de09c7cd, 0x6cd91076b, 0x6d7256688, 0x991190854, 0x5ad7d59e5, 0x8869d409a, 0xba75538d8, 0x7ee5cb560, 0xb638ae809, 0x38d783710, 0x242595357, 0x5d30da1d9, 0xb4b55905f, 0x2991d2904,
     0x15b2b7d2459, 0x8e836c94e, 0xb0834b4c2, 0x4445ae21a, 0x8a5309b59, 0x242648358, 0x50a38c151, 0x2c61a4d16d0, 0x7ac623282, 0xb0c698c5d1, 0x3597c6a92, 0x368559418, 0x36130796d, 0x5a28d3098,
     0x6238431a2, 0x369696258, 0x1a162794d, 0x426798b8e, 0x6c6261b58, 0x24184889067, 0x8c8585450, 0x2a44c5a73db, 0x6ea20c44f, 0x2c8483955, 0xe2849882c5, 0x2e7283363, 0x91520a19, 0x9467d72de,
     0xb6660e95d, 0x55e763b60, 0xb5f9a730a, 0x368a65113, 0x809721286, 0x487662046, 0x9a7b258c1, 0x5442e17db, 0x99768689, 0x94c304c107, 0x17928543b89, 0x9418c95d6, 0x2020cc516, 0x3d2acb297,
     0x15b2c7250, 0x292b07363, 0xbb48697591, 0x2a77893ce, 0x2896dadc7cc, 0x2948d9cb15f, 0x185aa368909, 0x1a8cb0d0506, 0x31e65fae5, 0x31f3d3adb, 0xa5d3886c4, 0xa5a8d02e5, 0x8e5a75e3, 0xc5103c66ad] = some []) := ⟨by decide +kernel⟩

-- p = 47, a1 in [7, 11]: 3480 prefixes, 96 bad tuples
def c47_3 : PLift (mainCheck 47 7 5
    [0x131917eaa04, 0x74b05c107, 0x4472ed0ca, 0x8435d1a25, 0x96c32009b, 0x233604446d0, 0x2789d05eb1b, 0x15c46d392, 0x42e4e9587, 0x4d21557cc, 0x56e8e7294, 0x4a484f066, 0x8938152c8, 0x5cf15920d,
     0x99d3a0601, 0x66895a5c2, 0x24f461544, 0x2cf96c9d5, 0x2251da0ac, 0xa086a562d, 0x595b43a17, 0x69d810781, 0x70fb94298, 0x79a350742, 0xc6891c5710, 0x7dd7056a4, 0x76d651557, 0x258167862,
     0x416251b88, 0x81c88eb92, 0x7020ca351, 0x278982a108c, 0x4c80265b, 0x9288872a, 0xb9734a4d2, 0x18a2504d45c, 0x65a45c4687, 0x2e2d49428cd, 0xf6a7b0e2ea, 0x183d98a87ed, 0x20f86c064, 0x491a3c2319,
     0x62749c060, 0x1c895b1a2, 0x54e925b98, 0x1cf6e99d5, 0x4342318383, 0x949464683, 0xb0ca712b99, 0x693b583ca, 0x2a987783413, 0x8ca743a11, 0x2e7b4c262, 0xa4ab1a7822, 0x750a5891b, 0x70db41220,
     0xa2c46e7e1, 0x1495021d7, 0x99631e96d, 0x855269598, 0x95191d52e, 0x4ed690611, 0x4a6a4b09b, 0x96c6111db, 0x2db793b26, 0x296518095dd, 0x6024841cb, 0x1756e95c589, 0x398aa2756, 0xb8f3941d5,
     0xd7d232c964, 0x22aa35c6a1d, 0x74a2014df, 0x82e8c7213, 0x9a7b695a4, 0xb50909519, 0x1b9e888aa9d, 0x6962de0d7, 0x58f0659d0, 0x9588e27a4, 0x5b21570b, 0x1cd0cc2d4, 0xa25c61e4, 0x891c2a28df,
     0x55e24660b, 0x64d2e1042, 0x4d8503827, 0x8aa974b4c3, 0x9488600cb, 0x4b7c994f, 0x491310b93, 0x7502ad343, 0x7da1ee953, 0x9643865c7, 0x958b900dc, 0x28904c919] = some []) := ⟨by decide +kernel⟩

-- p = 47, a1 in [12, 23]: 1365 prefixes, 8 bad tuples
def c47_4 : PLift (mainCheck 47 12 12
    [0x4e9942221, 0x3666ce047, 0x621287a64, 0x1ed58a744, 0xb9f45670b, 0x5cd0df096, 0x464388643, 0x8228ec265] = some []) := ⟨by decide +kernel⟩

theorem sorted47 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 47 / 2 → Q 47 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 23 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c47_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol47 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 47 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 47 ≤ s * x i % (7 * 47) ∧ s * x i % (7 * 47) ≤ 6 * 47 :=
  solve_of_sorted 47 (by norm_num) (by norm_num) sorted47

-- p = 67, a1 in [1, 4]: 22945 prefixes, 93 bad tuples
def c67_0 : PLift (mainCheck 67 1 4
    [0x4e7e14266, 0xa20ef9b27, 0x8c6a102aa, 0x31baa2349, 0xa2643a2d4, 0xcbb8ff14, 0x87e816daca, 0x4f482d2bf, 0x1d8703be0, 0x3146106722f, 0x37fcb9495, 0xcf1b07c0a, 0x36ab39381, 0x4d51f1867,
     0x4e7ce1d41, 0xf5ba6cfe6, 0xe05f5584c, 0x427d465e5, 0x28c39b09a, 0xf1778d611, 0x42f355e43, 0x6d213863b, 0x182d46cf684, 0x4657d5a77, 0xc2b3b8160, 0x2ce4dd5ff, 0x7d31b65a5, 0x81d0a4d9e,
     0x3ff786397d0, 0x944b9a8e2, 0x5a8c67f4d, 0x1ed7e075b, 0x7fb9a26da, 0x42e24fa59, 0xf52cd8b0a, 0x2fad4c690, 0xe8fc4aa16, 0xca56f5dea0, 0xdd707619e, 0xf787e6657, 0xff997132c, 0x3a16dc04a,
     0xaf35dde3e0, 0x9ae662e7c, 0x1e6390bbd66, 0x25593e75a, 0xa3e4b58a5, 0x2a9c98bbc, 0xf0ec556e6, 0xc2255a26c, 0xbc580e999, 0x2d87fb42a, 0xb0e61de43, 0x50b7839e1, 0x47a16ea25, 0x3d41fad7731,
     0x7fdf26891, 0xb6cd7a673, 0x4b52587d1, 0x58b64cfe1, 0x761731f2f, 0xbe7a105c6, 0x3d616379a, 0x7115bfe98, 0xf5fd5d288, 0x7b752ac18, 0x97d2f16df, 0x504cca375, 0x227dc3a4f, 0xb8b6bc520, 0x1f3c77e36,
     0xcf827758a, 0x2a5a87ca4, 0x9913291df, 0xd97926282, 0x73122f08c, 0x60b445b57, 0xf60edf970, 0x61925486c, 0x56ae3a5d0, 0x1882752d1, 0xd2beadb8a, 0x5ae7dbd06, 0xe52b7b61d, 0x6d6ea75df, 0xc092e1b0d,
     0xa0bad093a, 0xea20cba59, 0x74bf92793, 0xcd4db5b84, 0x7cf7bdc60, 0xd4f76f10b, 0xe6595353] = some []) := ⟨by decide +kernel⟩

-- p = 67, a1 in [5, 5]: 4495 prefixes, 64 bad tuples
def c67_1 : PLift (mainCheck 67 5 1
    [0x6c3758554, 0x196d79b00d0, 0xb8e764f32, 0xf31d972f3, 0x6822d8f71, 0xf733780b0, 0xcfe7362f1, 0x3b8c10dbd, 0x36f0cb9fb, 0xa25aa1094, 0xc768c8928, 0x11d665422, 0x4530b7508, 0x3a5c87e18,
     0xfd19aea4b, 0x60e18af87, 0xc422d1a0d, 0xa3eae255d, 0x1e53f8413, 0x22d6ebfe5, 0x67d890ba5, 0xc422efd1a, 0xadb8fbfde, 0xe290a5519, 0x6c3b0bc32, 0x2f081beff, 0xaf9486d20, 0x2bc1526d8, 0xe6c45b113,
     0x59b602150, 0x72f57aaf5, 0x26c2f068f8b, 0xb2f3baf92, 0x731c82110, 0x5a5d2687e, 0xd6399fbaf, 0x844c661a7, 0x18eb2bb5192, 0x9967c2719, 0x7e7493584, 0xc9296c08c, 0x6e1ea0ad5, 0x2ea21724d,
     0x2159d8902, 0x2f5d1eff9, 0x39f946e70, 0x4f1ab8588, 0x4eea2059f, 0xe1b8f12ab, 0xf48e6b959, 0x7e5daeb10, 0x7af3985bb, 0x4b20fe9b7, 0xe497c89ee, 0xf575e93f, 0x4d49d5e81, 0xbffb43ef6, 0x52ba61242,
     0x56266c79, 0x749cffd4a, 0xd9e802ceb, 0x31cfd7c10, 0x519c78e97, 0xd65d2d6e] = some []) := ⟨by decide +kernel⟩

-- p = 67, a1 in [6, 9]: 13915 prefixes, 86 bad tuples
def c67_2 : PLift (mainCheck 67 6 4
    [0x19953ee063d, 0xf1261b9a4, 0x1dbdd3678, 0x4c5e6ab807, 0x769ae07c3, 0x3722e50f0, 0xc3de17359, 0xfafb33327, 0x89f74564f, 0x918beab42, 0xbcc1e6710, 0x819f4f96f, 0xa886dce14, 0x6b42784d4,
     0x3fb0ae7a7, 0xb65158762, 0x37fb2f4fb, 0x3dbb883b0, 0x3b49b9229, 0x6f36834dd, 0xbbf1e6c73, 0x548896f0, 0x61c6acf6a, 0x4afa985ba, 0x51af60a9b, 0x4e9eb3e22, 0xa1cce643, 0x4f4f73daa, 0x88b0a86b3,
     0xa0369cde4, 0x343599e5d, 0x3fbb9b361, 0x5b6684dab4, 0x70c12a5ba, 0x5343912c7, 0xa0bd48c03, 0x180ffe60cdf, 0xc20d03537, 0xa596c74d5, 0x639c81569, 0x70c543c74, 0xa8640fe61, 0x19ba6236d,
     0x6b7d57441, 0xacf87fc03, 0x5e3933eb5, 0x8f90ec8a6, 0x3563817a8, 0xfa03dd2a1, 0x935d086e, 0x2559a8dd6, 0x6ee0d8772, 0x3a328b79bbf, 0xd6b8c1b52, 0xf244f46d1, 0x59f13588a, 0xd19c7fd8e,
     0xb85ce535f, 0x2feaeee46, 0xa15281d8c, 0xf394085856, 0x18cf88d1925, 0x4e28cc9966, 0x9c1512e44, 0x324a2605a, 0x275b2444a, 0x7bd2b7c73, 0x2b05fbcf24d, 0xf90681e1e, 0xcf65972f2, 0x49e5f2e5c,
     0x4563584c2, 0x72f077804, 0x69086a383, 0x88d50ec3a, 0x76349b273, 0xc2c8bdbca, 0x9c47a8674, 0x3157ab73674, 0x427b49695, 0xb8a07091a, 0x8af938416, 0xe025a2524, 0x24fce1f5f, 0xf57c697cc,
     0x4f1a1098c] = some []) := ⟨by decide +kernel⟩

-- p = 67, a1 in [10, 15]: 11565 prefixes, 100 bad tuples
def c67_3 : PLift (mainCheck 67 10 6
    [0xada943db, 0x2712e33105d, 0x66fba6b01, 0x32605f816, 0x73b6e0a8a, 0x81da9b21c, 0x815ca6481, 0x70994e42e, 0x2775b4475, 0x83afff2666, 0xc352dc57a, 0x769057678, 0x460668ecf, 0xb9d04fc1c,
     0xb9a3fac10, 0x543066a5c, 0x27b979857, 0xe2473053f, 0x70b389c22, 0xeb5979cee, 0xbe1057470, 0x214877f94f2, 0x8c19b8392, 0x73922e99, 0x783ca3d59, 0x36049d2c1, 0x931c9ee7d, 0x3a406a9b8,
     0xd3071923d, 0x769f82b63, 0xeaee54c24, 0xb5015185c, 0x3d3c6e909, 0x6d60c12eb, 0x67a5e1b5f, 0xfe94d875f, 0x83fa4c7f4, 0x3c124b7d2, 0x327f953d4b3, 0x14fddcb1320, 0xdd45f0108, 0xaafb0eee5,
     0x4e9b48d25, 0x10d21dc8f, 0x52586cc7f, 0x531221660, 0x3dfd70b28, 0xd4844fa3a, 0xe6095bc81, 0x7575fb55, 0x3f184c6c2, 0x4e41336e0, 0x50125758d, 0x9e387fba4, 0xa8d182a2, 0x25b59aae1, 0x2a9328accf5,
     0x32636e221, 0x7d056205d, 0x72d5782a, 0xe9cce5bef8, 0x3c8793863, 0x6cdc3119e, 0x7a28c230d, 0xaa8c9ac01, 0x11cbc36397, 0xdcdec2817, 0x2285da066, 0x29ad9d701, 0xcfcb28494, 0xd8cfa5c42,
     0x8b1f2c29b, 0x852dc2374, 0x68885de52, 0xd0b5ad77, 0x9f33200b9, 0xcce901a29, 0xab30ab7fa, 0xb986c2844, 0x10dcf070d96, 0xb064db2ce, 0x891b571b8, 0xaabb5d0cf, 0x8c78676e4, 0x4bdb22d5d,
     0x15745f1288, 0xce1cca59, 0x3afb436ced2, 0x8b8507a56, 0x9b8e8db33, 0x5de7fabf0, 0xe186ccb48, 0xa20e94aa1, 0xe46ca00d3, 0x2489c657f2d, 0x519257622, 0x392b2b72e, 0xa416fd5d1, 0xa41e51c67,
     0x3c2312edc] = some []) := ⟨by decide +kernel⟩

-- p = 67, a1 in [16, 33]: 5985 prefixes, 23 bad tuples
def c67_4 : PLift (mainCheck 67 16 18
    [0x4d6345835, 0x5d4771d23, 0x3beb605cd, 0x1f751825f, 0x8569205c9, 0x4a7d9617, 0x9cc336dc35, 0x84180c7c2, 0x2e7dc7560, 0x80172bc70, 0x372382de2, 0xa0bd1d0c8, 0x6b70f586a, 0x98e5ef94f1,
     0xd680730a5, 0x32f26dabc, 0x37b9b882cad, 0xeb964fdd0, 0x8650c2eb, 0x2baa92581, 0x8f8b9ed8, 0x3e216b72f, 0x331822073] = some []) := ⟨by decide +kernel⟩

theorem sorted67 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 67 / 2 → Q 67 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 33 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c67_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol67 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 67 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 67 ≤ s * x i % (7 * 67) ∧ s * x i % (7 * 67) ≤ 6 * 67 :=
  solve_of_sorted 67 (by norm_num) (by norm_num) sorted67

-- p = 79, a1 in [1, 3]: 29679 prefixes, 39 bad tuples
def c79_0 : PLift (mainCheck 79 1 3
    [0xb0c1bb750, 0xebe1b4303, 0x334e478ce, 0x7e61fb31c, 0x2032b50876e, 0xc2a60d2fb, 0xd089710cc, 0xffa5ccacb, 0xdc7a093e6, 0x16039de37, 0xde65f52d9, 0x844f53e4e, 0x1e7c9bc49, 0x68a527371,
     0xf6e05afa0, 0x4ee4a7256, 0x37078a2e8, 0x1a2aa2f93b8, 0xd643c9396, 0xac9a1f37a, 0x3a4dfb130, 0x937ee5404, 0x2583eeef9, 0x81ca85387, 0x6b08c4a55, 0x329b867f5, 0x7cba9990a, 0x337128650,
     0xe5aa8e34c, 0x2a2f9d4e0, 0xbec484d8d, 0x1833e70a23d, 0xfc6159f18, 0x29d3a69cf, 0x5f0e931d4, 0x15258ee3b, 0x4e0179d07, 0x44a6c7950, 0x29c633481e2] = some []) := ⟨by decide +kernel⟩

-- p = 79, a1 in [4, 5]: 16206 prefixes, 72 bad tuples
def c79_1 : PLift (mainCheck 79 4 2
    [0x2ff1112331d, 0x3283acc5350, 0xfcf0c5559, 0xb48a99c21, 0x82ca83727, 0x2e561e72f, 0xe265859522, 0x396af1899, 0xb83f2cd19, 0xd300ef196, 0x4302ceea4, 0x330de1e49, 0xd7d309ca3, 0x264d7eb5f,
     0xd0ab0e462, 0x4b58acc09, 0x8cbfb6bee, 0xfeb0d4b49, 0xbb5248fb2, 0x331d302e9, 0xd557845e2, 0xbf8cc4dd3, 0xe574aebc5, 0xf8ad3dd6b, 0x92c321641, 0x86a2b7c64, 0x3ed3a35c5, 0x9c3f06d0, 0x1daedb8ba,
     0x38d0dc8a6, 0xa32bb1b5b, 0x6e7bdc28d, 0x6c9febecf, 0x6b41f9773, 0x30675b597, 0x30df077ed, 0x2fbadd38d, 0x7c5d2c9f8, 0xcf424da3e, 0x31015570f, 0xce4305de3, 0xe27af7784, 0x16b77157274,
     0x8161624ce, 0x266d504c7, 0xe1b24aa30, 0x6790b36bc7, 0x9e312015c, 0xc43a62598, 0x24a47838322, 0xd0363b7ab, 0x2688892f5c4, 0x2b8a6a88f, 0xe9a151ee4, 0x2dff3411d, 0xe531173b0, 0xcd9c58502,
     0xd87c72590, 0xbccd92228, 0xbeba5517e, 0xdac5c16e6, 0xd0e9418f8, 0xe099a57db, 0x63ae5acc1, 0x982b24716, 0xaa11b5c94, 0x39788d258, 0xe785499ce, 0x3b9909769, 0xea068ae62, 0x92d59f271, 0x6961fbdbd] = some []) := ⟨by decide +kernel⟩

-- p = 79, a1 in [6, 9]: 25125 prefixes, 52 bad tuples
def c79_2 : PLift (mainCheck 79 6 4
    [0x13b43bcc1f9, 0xc0f1bfba6, 0x77deb4fc7, 0x2554e2fbf11, 0xf5f87bf8e, 0x3ae903454, 0xd4651c463, 0x1c8b7192808, 0x16092ec4e, 0xda4f02475, 0x69645d158, 0x2ef6288d4, 0xf489829e, 0xf8122e652,
     0xb0d07e12e, 0xb85f7a07b, 0xb96f4541b, 0x455ec780d, 0xee15b1d49, 0x2e7b1e6b8, 0xc759af2d5, 0xf974814d0, 0xec6832693, 0x11c4238143c, 0x12bbe61e5, 0xcbc6f1255, 0x30a6bfb70, 0x10bc4a55aa3,
     0x1a210b55321, 0xb7f2fafb5, 0x7ab8c34bf, 0x37454771e, 0x5271e6c98, 0xa8852774, 0xd4f9ab07d, 0x12a82da5c, 0xe9be7c34f7, 0x359c443e629, 0x3cdb70be5, 0x8c26fd19f, 0xf6b3a210f, 0x447df8abf,
     0x6b6874cca, 0x6cd9a8c8e, 0x3c35c421cbd, 0xfa2c29386, 0x36b120ce8b7, 0xc6bc423106, 0xcd2979f9, 0x9d4e2a2f4, 0xda1077431, 0x9b1bb23ab] = some []) := ⟨by decide +kernel⟩

-- p = 79, a1 in [10, 17]: 28270 prefixes, 89 bad tuples
def c79_3 : PLift (mainCheck 79 10 8
    [0xccc3e6d9ea, 0x2e3993dbb, 0xf10183973, 0x655f0adb8e, 0x77fa86716, 0xa909b8c44, 0x298b99167, 0x293d8d9f9, 0x1e04deb6adb, 0x7b5b61b05, 0x112ee2d3a, 0x972fe0704, 0x9b177b17d, 0x2fabf27c5,
     0x68282765d, 0x8a008dc5c, 0xd3edfa0c, 0x15b4dee099, 0x164d584a55, 0x6150ad67b, 0x38883edf05a, 0xb7b3e862, 0x4be3a23c4, 0x64313b73c, 0x37cd958a0d4, 0x9a7fcac56, 0x75e07953a, 0x153920c1fb1,
     0x595d8d12e, 0xf065b8b5f, 0x7f7b8be25, 0xeeb7842b, 0x21cb0d926, 0x24e9bf91b, 0x1936dcc8fb0, 0x28fd93365, 0x34fe42dbe, 0x118435f0f, 0xcc41f379, 0x3f18a066663, 0xcd48e4453f, 0x85f2333e7,
     0x681b6153c, 0xf4750bc505, 0x20cb17095, 0xd0269855c, 0x10dc78461, 0x6d3b97105, 0x7d11e44f7, 0xfcd5a4644, 0x350fdaf3463, 0xf607e464c, 0xf9f10d3d7, 0x79ae36484, 0x1e60f0e2d4e, 0x2e1443e866,
     0xcf55913c3, 0x38f506491, 0x42bb943b, 0x8d3b6f90, 0x1b68abe78, 0x39485f0ed, 0x1f504e87b, 0x30e96809c, 0x909d5517ae, 0xc8e1cda91, 0x7f20b1b3b, 0xf4963689f, 0xa467ed76c, 0x9e5fc37ae,
     0x189339a5e4b, 0xd468a04e9, 0x302ceb3f9, 0xa3525fcf9, 0xd513d6f28, 0xefd0b6465, 0xea5e2932, 0xe422fe52a, 0xc3f64908c, 0x7f3b0f4f, 0xad83e4cf, 0x34139b764, 0xf34a042d5, 0x52883c192, 0x5cae9f88b,
     0x3fcaad5529b, 0x316e56b2e41, 0x842775bf6, 0x89c05f75e] = some []) := ⟨by decide +kernel⟩

-- p = 79, a1 in [18, 39]: 12650 prefixes, 20 bad tuples
def c79_4 : PLift (mainCheck 79 18 22
    [0x3ab2d927c, 0xadeead15b, 0x2f6e9ad7167, 0x1d16f9abf, 0xdebbe498, 0x2d1a0c1cf27, 0xc6eafc19b, 0x30e54163999, 0xf9f0564d4, 0x6013d2a9f, 0x3405e7258a8, 0x929570d07, 0xc18e3c1cb6, 0x46474d04f,
     0x42b1bd9bb, 0xdf9762a123, 0xa0d449074, 0xe7a065151, 0x3623c46c115, 0x6cba68b31] = some []) := ⟨by decide +kernel⟩

theorem sorted79 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 79 / 2 → Q 79 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 39 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c79_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol79 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 79 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 79 ≤ s * x i % (7 * 79) ∧ s * x i % (7 * 79) ≤ 6 * 79 :=
  solve_of_sorted 79 (by norm_num) (by norm_num) sorted79

-- p = 103, a1 in [1, 1]: 23426 prefixes, 0 bad tuples
def c103_0 : PLift (mainCheck 103 1 1
    [] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [2, 2]: 22100 prefixes, 6 bad tuples
def c103_1 : PLift (mainCheck 103 2 1
    [0xb6c70e790, 0x1dff54dea47, 0x2da813b69, 0x7dbbd1156, 0xaa454afee, 0x80ba3a658] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [3, 3]: 20825 prefixes, 13 bad tuples
def c103_2 : PLift (mainCheck 103 3 1
    [0x12c637f535c, 0x32a99d928, 0xf0c959278, 0x239620a8c, 0x2aba74811, 0xd60c13b8e, 0x68e49e86f, 0xda03af968, 0xb305383a6, 0x3a6161e14, 0xe253aca11, 0xd523e2aca, 0x210e5f7b1] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [4, 4]: 19600 prefixes, 9 bad tuples
def c103_3 : PLift (mainCheck 103 4 1
    [0x9c43ea330, 0x82ab46651, 0xcc43a17fb, 0x19d56e9e1, 0x34876aa24, 0xa57b059de, 0x75e950a0d, 0x7212864ed, 0xe2a426941] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [5, 5]: 18424 prefixes, 14 bad tuples
def c103_4 : PLift (mainCheck 103 5 1
    [0x5c56e4fb20, 0x7cf2fab1c, 0xb3f41c645, 0xe9c7a0941, 0x379bd57c6, 0x8ff0d199d, 0xb8d9a0fb3, 0x9cb4b1bde, 0xe49e67d1, 0xad865f18f, 0xbf4dad07d, 0x6a7439292, 0xa98d4725d, 0x6e1789ab4] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [6, 6]: 17296 prefixes, 8 bad tuples
def c103_5 : PLift (mainCheck 103 6 1
    [0x6a11f1986d, 0x1e5a05f4144, 0x989f0f731, 0xf666c5427, 0x6eb804878, 0x6c7151e1c, 0x7af1fad14, 0xb47e125e7] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [7, 7]: 16215 prefixes, 1 bad tuples
def c103_6 : PLift (mainCheck 103 7 1
    [0x65870a62] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [8, 9]: 29370 prefixes, 7 bad tuples
def c103_7 : PLift (mainCheck 103 8 2
    [0xda82837d8, 0x9ad1f27de, 0x822181ed8, 0x129f605e8, 0x420c77d49, 0x47dfc6cd2, 0x7b5fd3c4a] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [10, 11]: 25585 prefixes, 8 bad tuples
def c103_8 : PLift (mainCheck 103 10 2
    [0x882e7acde, 0x9acaea207, 0x3119bede25f, 0x2498b85a837, 0x6da397b68, 0x918642ba0, 0xd16acd75e, 0x1d0f576d6] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [12, 13]: 22140 prefixes, 5 bad tuples
def c103_9 : PLift (mainCheck 103 12 2
    [0xdefc84a827, 0xa4159dc14, 0xb8d1e3815, 0x5d47a444d, 0x786bee7f4] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [14, 16]: 27455 prefixes, 18 bad tuples
def c103_10 : PLift (mainCheck 103 14 3
    [0x5b457c442, 0x4ffac87db, 0x743bab4cf, 0x4e35d20cf, 0x14586c583d2, 0x35f42f3c4, 0xa9dd73f05, 0x925a99073, 0x16d95ee7d, 0x8a50787a39, 0x29f3946039e, 0x64e27e4e, 0x363c36ee2a7, 0xc4c8b58db,
     0xa1c38591, 0xa9dc02cd0, 0xd1b42b74d, 0x3d41de3b648] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [17, 20]: 27439 prefixes, 15 bad tuples
def c103_11 : PLift (mainCheck 103 17 4
    [0x2389a58d4, 0x2204e8523, 0xfb84721d3, 0x417de11f2, 0x791d277b10, 0x873cb729b, 0x25008ff57, 0x24cdd197493, 0x603dc1d0, 0x45ac896f4, 0xc7e525162b, 0x4735de05a, 0x27af105a2, 0x8338f8211,
     0x3a58574ef] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [21, 27]: 28826 prefixes, 14 bad tuples
def c103_12 : PLift (mainCheck 103 21 7
    [0x36d35651307, 0xe12f046a7, 0x99f9d1d87, 0x3ec074203a7, 0x59456999d, 0x8dd7ad1d4, 0x6900677f6, 0x1d9ac1e60, 0x6a77ece1, 0x9f8362691, 0xbeab67a0d, 0x99acd1ac5, 0x54e5ff9da, 0x90b691d4d] = some []) := ⟨by decide +kernel⟩

-- p = 103, a1 in [28, 51]: 17550 prefixes, 2 bad tuples
def c103_13 : PLift (mainCheck 103 28 24
    [0xe5f3733d3, 0x3e1cae21889] = some []) := ⟨by decide +kernel⟩

theorem sorted103 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 103 / 2 → Q 103 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 51 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 17 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 28 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c103_13.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol103 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 103 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 103 ≤ s * x i % (7 * 103) ∧ s * x i % (7 * 103) ≤ 6 * 103 :=
  solve_of_sorted 103 (by norm_num) (by norm_num) sorted103

-- p = 13, a1 in [1, 6]: 126 prefixes, 1 bad tuples
def c13_0 : PLift (mainCheck 13 1 6
    [0x20b04a1c9] = some []) := ⟨by decide +kernel⟩

theorem sorted13 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 13 / 2 → Q 13 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 6 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c13_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 :=
  solve_of_sorted 13 (by norm_num) (by norm_num) sorted13

-- p = 31, a1 in [1, 2]: 1240 prefixes, 85 bad tuples
def c31_0 : PLift (mainCheck 31 1 2
    [0xf1d769d0cb, 0x1697506, 0x3444d4290, 0x315449710, 0x45d4144d6, 0x58f7954dd, 0x398644494, 0x42399250, 0x55b69638d, 0x78e302505, 0x2c508d587, 0x1c1415143, 0xc43cb691, 0x1420c6ca45c,
     0x28c5cd71a384, 0x41669d118, 0x84c975c3da, 0x81cb55a19d, 0x2d1698119, 0x20969c64c, 0x21a19d1cb, 0x3d10c858c, 0x114835170a, 0x1750769231e, 0x214f3072d1, 0x51768770f, 0x1159a758304, 0xd108587754,
     0xb41b15760c, 0x111565cb644, 0x61b75431a, 0x21e61b649, 0x192094d56c2, 0x74c5389184, 0x174dd59570e, 0x1c3cd30809a, 0x28b5d8190, 0x94c6341617, 0x448850264c, 0xf1c23466c9, 0x349710553,
     0x1e4da5496d0, 0x45664b5da, 0x1711644678d, 0x11328d141, 0x18511050c, 0xc7521d4281, 0x1471810c3d2, 0x3155ce35b, 0x6c739651a, 0x4113440cb, 0x25a5106d8, 0x1639c6012d7, 0x160c5054457, 0x717786696,
     0x34e5d52de, 0x11645598108, 0x4db54f789, 0x34a597711, 0x15620731c, 0x4c3296457, 0x1a2d0281658, 0x102472914c3, 0x41c5451db, 0x2c6048587, 0x871858f794, 0x61b64538b, 0x1460554424f, 0x5d938c549,
     0x107345241, 0x2d620161c, 0xa048707516, 0x31e216298, 0x5851dd311, 0xd6405047, 0x6d2388055, 0xd193502688, 0x654458f4d8, 0x1d11514e3c6, 0x4d1499110, 0x570f50458c, 0x647342550, 0x20f0d2399,
     0x4166156d9, 0x1cf1482ca643] = some []) := ⟨by decide +kernel⟩

-- p = 31, a1 in [3, 3]: 455 prefixes, 79 bad tuples
def c31_1 : PLift (mainCheck 31 3 1
    [0x75024864e, 0x3544425da, 0x30321a24f, 0x5825d9455, 0xb2820cd188, 0x2456dd3c6, 0x297442489, 0x2288143512, 0x1a2117494d8, 0x583287757, 0xe41d24b495, 0x415304259, 0x464f21214e, 0x6976512dd,
     0x4166d945a, 0x684382196, 0x539d58f106, 0xc0d729d, 0x1b3cd18528e, 0x14f516743, 0x184d5150746, 0x20350c3c5, 0x845d55850c, 0x338d2d864a, 0x2610499455, 0x30905464cd, 0x1725a2c20d9, 0x40d25c650e,
     0x384341197, 0xe34f559741, 0x48e5466cf, 0x656452088, 0x1b54830d446, 0x545c09558f, 0x6ca4564cf, 0x5980425d0, 0x1d5d16554d2, 0x8641e68d, 0x1161b18f709, 0x5ce0964d0, 0x173d271104b, 0x3da651581,
     0x974d13d6, 0x1a709606417, 0x2870d611a, 0x597782407, 0x1585d904a, 0x58a40231c, 0x19d69734e, 0x1074a1872c5, 0x1465744141d, 0x61641d446, 0x16798450682, 0x2836d6311, 0x8b447588, 0x166981835dd,
     0x141da1033ce, 0x3c60d4692, 0x38a48660f, 0x174d01d6445, 0x749939e415, 0x49661019b, 0xd19058270a, 0x49e0c6418, 0x1568721c182, 0x1a7411cf648, 0x9a2100cb, 0x54f2c4446, 0x67476cf289, 0x490503658,
     0x184484d979d, 0x59d6861cf, 0x6996d878e, 0x61075129c, 0x560119d28f, 0x2490258644, 0x4977091cf, 0x35928c3c2, 0x1009a25c195] = some []) := ⟨by decide +kernel⟩

-- p = 31, a1 in [4, 5]: 650 prefixes, 91 bad tuples
def c31_2 : PLift (mainCheck 31 4 2
    [0x61c10d54c, 0x1465125c3d2, 0x245215707191, 0x491515046, 0x1e2515cd6c5, 0x11784257185, 0x21e6da456, 0x49718145a, 0xf34910521c, 0xc649569e, 0xb213642549, 0x55599317, 0xa09131a2c9, 0x1120658b3c2,
     0x1190ca5c5089, 0x2166ce641, 0xf44449a649, 0x41910e255, 0x1339b29859d, 0xe5d20532dc, 0x16c864a493, 0x5d151265e, 0xd155097647, 0x1308340d587, 0x481246604, 0xe34b65031b, 0x4862c8118, 0x16cc60668d,
     0x1b18c34838a, 0x64b6026ca, 0x679b28d4d1, 0x6536c525e, 0x31008e2d7, 0x2cc08835a, 0x449746150, 0x290312502, 0x5c938c795, 0x51064d317, 0x139b64a318, 0x5174443d6, 0x709628f2dc, 0x1a559049314,
     0x64e40a10c, 0x6cf4d938d, 0x4183350087, 0x48c40418a, 0x1049a1c655b, 0xf2cd20e10c, 0x28609021b, 0x644518689, 0x2870cc792, 0x30640574a, 0xa4d02da35b, 0x1510138f194, 0x641b5494ce, 0x239a290258,
     0x1218250e21b, 0x17790489383, 0x143d5316783, 0x2531570c2, 0x14f64c05c, 0x65759e611, 0x1c36935c1, 0x127191ca59e, 0x55731c396, 0x1a6145c9381, 0x9e11718e698, 0x18240a389, 0x396757495, 0x168f207189,
     0xc5c359129e, 0x45e2c66c8, 0x10b31e691, 0x368f3966c6, 0x1014e5c1096, 0x1019815724e, 0x444d75660a, 0x21648238f, 0x66cd390789, 0xf60a4ce057, 0xd70e15d40c, 0x116059298, 0x1a24c292717, 0x5da4061cb,
     0x50561741d, 0xe298250786, 0x64d429e69d, 0x65e6d4405, 0x44909828f, 0x2d06d814e, 0xe1415463cb] = some []) := ⟨by decide +kernel⟩

-- p = 31, a1 in [6, 15]: 715 prefixes, 75 bad tuples
def c31_3 : PLift (mainCheck 31 6 10
    [0xd43d260c, 0x1e146616, 0xb20f1c349e, 0x3cd308382, 0x40d089446, 0x1e5d5494416, 0x9a78e309, 0x18b54e58c3c1, 0x2d3792091, 0x729e24b0d3, 0xd59c51d18f, 0x187782354, 0x4812cc388, 0x49769d291,
     0x10a64d44b, 0x1e2ca356448, 0x5107195824d7, 0x38f7494cd, 0xc5580d7796, 0x8340634c, 0x1e39019858a, 0x2550309, 0x609681444, 0x152ce21e486, 0x2841d6499, 0x19a047512, 0x38565e116, 0x18113192055,
     0x1d265b55e, 0x35b51e146, 0x1ce41b689, 0x64a79b4ce, 0xb21275e606, 0x1983546c1, 0xd40961b182, 0x2c635b413, 0xb38160d686, 0x549e1075d3, 0xb1d0357106, 0x5856de50e, 0x10698108656, 0x60364454e,
     0x3c860d2d9, 0x50c116785, 0xa242510311, 0x5db616291, 0x19105718582, 0x6d368150d, 0x1325c38654f, 0x65c10f498, 0x58329e188, 0x10103497291, 0x75a197058, 0x45d490595, 0x39d15355e, 0x574e79050c,
     0x105416164d7, 0xe4c9048, 0x1619760e05d, 0x1921c8581, 0x68a799257, 0xc68d41d515, 0xd61a053746, 0x19d28f598, 0x21e4cb405609, 0x1934b11c3da, 0x379949514f, 0x183c1553599, 0x11734751c, 0x5466d1789,
     0x1334e244403, 0x254f61715c, 0x40361e48a, 0x1b1d63d9055, 0x64138a58f] = some []) := ⟨by decide +kernel⟩

theorem sorted31 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 31 / 2 → Q 31 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 15 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c31_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 :=
  solve_of_sorted 31 (by norm_num) (by norm_num) sorted31

-- p = 59, a1 in [1, 3]: 12209 prefixes, 61 bad tuples
def c59_0 : PLift (mainCheck 59 1 3
    [0x649cd1421, 0x34e445c99, 0xa5c6f52d1, 0x6d8cf04eb, 0x93012c4a8, 0xac98876e9, 0x89c236595, 0x40e603c93, 0x8e555adce, 0xcb5a9894e, 0x5c6c485a0, 0x42748c10b, 0x2e7bb7a66, 0xa0644ca6c, 0x162b23710,
     0x506768ce2, 0xb4a89ba23, 0x96c8e777a, 0x46eb412e8, 0x54b3c234e, 0x971a6fe19, 0x19ab24422, 0xca77d0d26, 0x2ba4ded4b, 0xacb8d321b, 0x34e45227a, 0x174ce221150, 0xa213f0d37, 0x346248293c9,
     0x1d854879c, 0x46387574e, 0x6601d14dc, 0xa4a8c622c, 0xe1a2d1ac4, 0xb7549b8e1, 0x336d57cc1a1, 0xaf1543a2f, 0x66732dd88, 0x61e883855, 0x10ab2c0d120, 0xd195e7b9b, 0x91c29ae26, 0xa06d1b30d,
     0x48c2d9b1c, 0x1b3e9c4c0d4, 0x1b49e0b8c, 0x54c6853c9, 0x3b365dc25, 0xa5e29316e, 0xdda262b6a, 0xe129db697, 0x6d17f6857, 0x15c6d229e, 0x9cb25f7b1, 0x49bc99cdd, 0x9500d232c, 0x2a045d708,
     0x6500cb3ba, 0x8aa717d30, 0x14b98796d30, 0xc516dc777] = some []) := ⟨by decide +kernel⟩

-- p = 59, a1 in [4, 4]: 3276 prefixes, 64 bad tuples
def c59_1 : PLift (mainCheck 59 4 1
    [0x2c0e6c5c5da, 0x205426ac8c9, 0x577bd0a1a, 0x95b779d52, 0x3e1b4aa58, 0x59b7521c6, 0x7129b73b8, 0x549aef388, 0x6a6438bd2, 0x61e112461, 0xb1d119c2a, 0x6782dd0a0, 0x85530f10e, 0xa4912098b,
     0x69cc169b5, 0x9739d2c4f, 0x2c7257ae6, 0xa4892a4eb, 0x4c54aa764, 0xcea5e97e1, 0x225a9abf2, 0xce54f77ad, 0xa8f2a01335, 0xcb06abe2a, 0x21aa97771, 0x89158817, 0x915b2de19, 0x8efe564da, 0xd10908260,
     0xd627f1868, 0x2146ed6b7, 0x8dd12b696, 0xd8468b96, 0xd22a9d633, 0x7386306a6, 0xb745d6668, 0x4c28d52a2, 0xb531a5a72, 0x1e88ca88d, 0x48ca27d1c, 0x1ad4da927, 0xce64f44b, 0xa8e903c6c, 0x3d5a78de1,
     0x6a6099297, 0x2a4b14159, 0x696373892, 0x6cdaad674, 0x54168c10e, 0x5898e1e53, 0x4399b1c03, 0x3a270c4f6a3, 0x333964095e0, 0x5a4a01529, 0x88cea5383, 0x4f29e1087, 0xb52d51a23, 0x7488e57d9,
     0xd48b5499a, 0x20e927d48a6, 0xc641a399d, 0x34d62c9e505, 0x66435db51a, 0x3c559eb85c] = some []) := ⟨by decide +kernel⟩

-- p = 59, a1 in [5, 5]: 2925 prefixes, 58 bad tuples
def c59_2 : PLift (mainCheck 59 5 1
    [0x22571b5d1ab, 0x78c868da3, 0x4e180361e, 0x495610739, 0x3269071908d, 0x24348f6ef, 0x460a54d57, 0x16db18932, 0x48caa4a06, 0x216caa50c, 0x2dcb9bdca25, 0x21a24cb4a, 0x2ac873324, 0x7aabf496b,
     0x3a51a3761, 0x2da4b345d, 0x59a512b33, 0xc1136c202, 0x61e82255c, 0x35f59e090, 0x41d5462d8, 0xb36cd724e, 0x26402a5bc0f, 0x69355c31b, 0xcd35d42db, 0x98d50446f, 0x41da5f586, 0xb8a706479,
     0x1dc5e14de, 0x86678444d, 0x1e569dc28, 0x2b00a1b92, 0x5250ae721, 0xdd131e366, 0xe1b76e915, 0x8bd03b76d4, 0x6d72b361f, 0xd9154bd6b, 0xa1279c049, 0x45a108af0, 0x65d3217c2, 0xc69dee41f,
     0xe4e2dd9b1, 0x8ec4d0978, 0x75b3059e1, 0xb5e7da948, 0xa83496867, 0x9132843b3, 0xd5d16a4af, 0xa9d181a6f, 0x7207885cd, 0xced943a20, 0xccab96189, 0x2734686625b, 0x86e9c66fa, 0x8cec8ad78,
     0x160aaec9a, 0x8f551d64e] = some []) := ⟨by decide +kernel⟩

-- p = 59, a1 in [6, 7]: 4900 prefixes, 91 bad tuples
def c59_3 : PLift (mainCheck 59 6 2
    [0x23e167ca157, 0x2f91d2627, 0xc5a91572db, 0x62296ae1e, 0xeda9f8d5, 0x98e96212a, 0x9087e68e2, 0x7b53a260f, 0xd2296f2ed, 0xbc15f9b56, 0xc0e3561ab, 0x317ebb5a19e, 0xdcf7b042f, 0x23970abaf,
     0x182c63503de, 0x96174639b, 0x8a34c27c8, 0xd19511d8c, 0x7f699b975, 0xdb28d78b5, 0xc24e72650, 0xa135496a, 0x2252aaba3, 0x5b2468484, 0xbab701e16, 0x61f81e159, 0x5cf53631a, 0x56fdc566c,
     0x9493829a4, 0x64fcd8471, 0x9c5855bdb, 0x9cf8336b5, 0x15139e129, 0x4d0791637, 0xa552793da, 0x1c7b1425b0d, 0x405e1c75a, 0xdab28e88f, 0xa9fd93496, 0xa22cd6491, 0xba7a4766c, 0x685bd99e8,
     0x7068e280b, 0x46b782e20, 0xb4cae39b, 0x19a4af3a8, 0x9631cdb55, 0xcd14ec7a5, 0x11b9e708b74, 0x4ec2c6ad1, 0x8b67ec988, 0x7d9d9676c, 0x4b55aae93, 0x49adedba7, 0xb9ccde82b, 0x813963224,
     0xdda60ed9d, 0x3a6de9ae5, 0x145cc21ec10, 0xb634babac, 0x6883929a4, 0xda7a4dc50, 0x5f3baa75a, 0x6107b8df1, 0x6730488a2a, 0x1a165c4f839, 0xaae0e3949, 0x156166b9ccd, 0x5e09892f5, 0xa651eaee,
     0xaf7b8b59f, 0x2ae90f090, 0xc50b7ac23, 0x4d1cb694b, 0x7c640d214, 0x656913a78, 0x6f38ee7de, 0x76d6f27f8, 0xbb1cdf81e, 0x2cee1e7ea, 0x2ce68f511, 0x25f4dd21b, 0x796ceebc4, 0xb51094ba0, 0x94b7e7a79,
     0x59caae198, 0x45b08c5e2, 0x5dca83818, 0x7a82436ed, 0x2add82e44ee, 0x6668f77d7] = some []) := ⟨by decide +kernel⟩

-- p = 59, a1 in [8, 11]: 6665 prefixes, 99 bad tuples
def c59_4 : PLift (mainCheck 59 8 4
    [0x1c845ba64ba, 0xa4a7053cd, 0x8d3054438, 0x59216e4d1, 0xaba553c6e, 0x9c5aad488, 0x14a560970, 0x5da5422a0, 0xcac3438e5, 0x26c572f5309, 0x82b5433b1, 0x31fde096e, 0xe628e5937, 0x32df59e599e,
     0xdd5b580cd, 0xb2db90bf3, 0x6d3a5f0ba, 0x498661055, 0x709ce6de7, 0x23ce841d941, 0x84544da48, 0x1b921232898, 0x1c97d7b26, 0x2d9b6af7349, 0xd5d2b2afa, 0x68898c3c7, 0x2164b666e, 0x8edd96ad5,
     0x5562da285, 0x2015f2f2dd8, 0xb7811d472, 0xb174373af, 0xd57a6ac5c, 0x19bf6a09a43, 0xa6ccb566b, 0x1604960ebd2, 0x64a3f85b4, 0x65db1f1b6, 0x74c095254, 0x230295532, 0xce1476432, 0x21e282a2b,
     0xc648cf4c4, 0x9941712c9, 0x2a358181f, 0x4e61ed31a, 0x419e8cbb9, 0x542723b83, 0xe2291a71b, 0xcd24094df, 0xa610edae2, 0xa0329e382, 0x65b7268f3, 0x652b48572, 0x20da4f531, 0x1a0667ab7f2,
     0x841a03bc9, 0x8ad0f0d2b, 0x51632d6fa, 0x6ccc69221, 0x25d9a5483, 0x33aed195509, 0x21e9dac91, 0x9e6681718, 0x388971622, 0x24d09c44aec, 0xe3ab5e827, 0x790d24b8a, 0x1d6e1045c63, 0xe537b1043,
     0x2a43e04f3, 0x5b46869e4, 0x1cec38660, 0x7f8bb6c19, 0x5c96c1577, 0x4814254d4, 0x75fce0b92, 0x303c199319b, 0xbe012b20f, 0x1e354e784d2, 0xc93aa2383, 0x1138aaefb39, 0x52fc02b32, 0x23221a8294e,
     0xa1cb4c579, 0xe4e04dc4b, 0xde6cc7f9, 0x2d8d493df, 0xaad483813, 0x2eb067bee, 0x1e6c93b6697, 0x3046a754f, 0xadccbab99, 0xbcecda4c1, 0x8e5d24351, 0x82979c1d5, 0x846641a8e, 0xa2c5f780e, 0x93311b72d] = some []) := ⟨by decide +kernel⟩

-- p = 59, a1 in [12, 29]: 5985 prefixes, 59 bad tuples
def c59_5 : PLift (mainCheck 59 12 18
    [0x1f2b990c0d6, 0x39150b139f, 0x2e866f18e, 0x15a830bb57, 0xbfa40ee62, 0x5a303a59, 0xdb57d2766, 0x7b0491bc3, 0xe4eb01b98, 0xaa9a37e24, 0x301b6a3d7, 0x6238cb90, 0x2737925b1, 0x2d7cfac9077,
     0x7760a17db, 0x75b69905c, 0x15597ea1b62, 0x962d697f3, 0x5d286c211, 0xcdadd9bd6, 0x2657ccd9b, 0x7c46fa8d2, 0x343ca7dd5, 0x367a64eaf, 0x1f754d53b12, 0x6fa8d69d5, 0x58f0cdaf4, 0x5ae5381b0,
     0xad5689801, 0x4997e11ae, 0x14e42ac22, 0x393be50dc, 0x2dd20aca2, 0x14b3a5d81ae, 0x93379b7da, 0x9ac63dcc45, 0xb8278c29b, 0xa0061759, 0xba4b69805, 0x6de2adc38, 0xdf2901b13, 0x68d05039b,
     0x4c13cc92a, 0xe9475688ec, 0x19358dc27, 0x90f263194, 0x60255238a, 0xb784cd44a, 0x60a2e55d, 0x6aa08d9c9, 0x2ef98e4c1, 0x6936f3b78, 0x192a9cef250, 0xeaddca5a08, 0x102d4d7976a, 0x441c94dd7,
     0x7b20908a6, 0x27a4658946, 0xbd8aee2c4] = some []) := ⟨by decide +kernel⟩

theorem sorted59 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 59 / 2 → Q 59 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 29 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c59_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 :=
  solve_of_sorted 59 (by norm_num) (by norm_num) sorted59

-- p = 89, a1 in [1, 2]: 29370 prefixes, 6 bad tuples
def c89_0 : PLift (mainCheck 89 1 2
    [0x39ac59d0c, 0x1ee70e997, 0xc7fd4f1d6, 0x48e611fc1, 0xb4f476ecb, 0x6b736f2d5] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [3, 4]: 25585 prefixes, 13 bad tuples
def c89_1 : PLift (mainCheck 89 3 2
    [0xb91999e08, 0x388cfe644, 0x20465698e, 0x621a39408, 0x676e122b1, 0x41566c6352, 0x6d2315d3b, 0x19533b4b6, 0x3fb8931b9b6, 0x2f8a596e5, 0x9753ab1a0, 0x2bd8c8aaa1d, 0x84e296dc8] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [5, 6]: 22140 prefixes, 7 bad tuples
def c89_2 : PLift (mainCheck 89 5 2
    [0xeb893f387, 0x8b215cf3e, 0x131d1d02796, 0x272e3e723, 0x6786bd326, 0x1e4a31da551, 0x1584f11231b] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [7, 9]: 27455 prefixes, 5 bad tuples
def c89_3 : PLift (mainCheck 89 7 3
    [0x2d749d3f0a3, 0xf1e2fd9df, 0x9d6ca453d7, 0x3d544990911, 0x6cf84e297] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [10, 13]: 27439 prefixes, 19 bad tuples
def c89_4 : PLift (mainCheck 89 10 4
    [0x22c66d4d318, 0x9b569ae8, 0x1d10dda8fde, 0xf528fba0c, 0x357f6a7b686, 0x9ef6bc404, 0x6cdb84ff4, 0x8735c4f6, 0x78fd0e4b, 0x445ee94fa, 0xbf8928b81, 0x27a8d09d12e, 0xcd9537123, 0x35279bbe413,
     0xfa0d2314f, 0x44a35f630, 0x248c79c1e, 0xb5c0ae3fc, 0xaf850f0d0] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [14, 20]: 28826 prefixes, 24 bad tuples
def c89_5 : PLift (mainCheck 89 14 7
    [0x36370963a, 0xd8df79844, 0x8fec6e1a5, 0x8de43a28e, 0x1fef0b21388, 0x84a7dfebd3, 0x66eb4aa93, 0xa816e464e, 0xba9463228, 0x29348d5cf, 0x5419bdc0e, 0x1b60a750fc8, 0x3895a58423c, 0xebc318a51,
     0x4ee535c4c, 0x90cf6c753, 0x3149d0444, 0x2e3ced0b05f, 0x1decb48737d, 0xae19f60d1, 0x3ad5e923b, 0xac654bff9, 0xb992f34ac, 0xb5805188f] = some []) := ⟨by decide +kernel⟩

-- p = 89, a1 in [21, 44]: 17550 prefixes, 4 bad tuples
def c89_6 : PLift (mainCheck 89 21 24
    [0x9a5b42a3a, 0x3b03e276b, 0x38612475981, 0x38a7cd6f1] = some []) := ⟨by decide +kernel⟩

theorem sorted89 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 89 / 2 → Q 89 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 44 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c89_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 :=
  solve_of_sorted 89 (by norm_num) (by norm_num) sorted89

-- p = 101, a1 in [1, 1]: 22100 prefixes, 0 bad tuples
def c101_0 : PLift (mainCheck 101 1 1
    [] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [2, 2]: 20825 prefixes, 9 bad tuples
def c101_1 : PLift (mainCheck 101 2 1
    [0xe6b6cd3de, 0x7d1e0e67e, 0x9f054e79f, 0x42532866c, 0x3b185a4db, 0x4e4099aa7, 0x534724a8d, 0x433795389, 0xd5353c05b] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [3, 3]: 19600 prefixes, 15 bad tuples
def c101_2 : PLift (mainCheck 101 3 1
    [0x62f0573793, 0x7d39efe05, 0xf0755a91e, 0x3fc90ac68, 0x2e7e23c11, 0xdc639f5ad, 0xb46319525, 0xc5ef0b96c, 0x4bfa58382, 0x9d18d33b1, 0x113d61c176d, 0x43737e7b3, 0x377ad5bcc, 0xa3f58ea6f,
     0x4c62e8d17] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [4, 4]: 18424 prefixes, 13 bad tuples
def c101_3 : PLift (mainCheck 101 4 1
    [0x333b296a0, 0x49f6673b5, 0x12fa62b63, 0x61ab7e886, 0x5a6705827, 0x5c316eae0, 0xea770c120, 0xe713a27a9, 0x1154183ac, 0x829f6e173, 0x68ba345a, 0xa79342f8, 0xcdf75010f] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [5, 5]: 17296 prefixes, 13 bad tuples
def c101_4 : PLift (mainCheck 101 5 1
    [0x119f56d51ee, 0x72258c1e3, 0xc1df1b649, 0x1d41f3bc225, 0x97f690dc3, 0x7c96e354b, 0xa3485e3b6, 0x432b86e3b, 0x9062f7668, 0xd2255c9b7, 0x5db81638f, 0x8da74296c, 0x5f7b5439d] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [6, 6]: 16215 prefixes, 12 bad tuples
def c101_5 : PLift (mainCheck 101 6 1
    [0x2571f2e85e1, 0xa9fb1c09a, 0x66cbbd905, 0x37b6306e0, 0x10aaf08e0, 0xd2c2feb8a, 0xa01f1c699, 0x41a25847a, 0x6b24dc98c, 0x67b5eb907, 0x848a6feeb, 0x1f93522f4d0] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [7, 8]: 29370 prefixes, 6 bad tuples
def c101_6 : PLift (mainCheck 101 7 2
    [0x33a5f6699, 0x3cf7ab45a8d, 0x1eff91b2e, 0x207d5ad3c, 0x1d44f96c8, 0xbad11a676] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [9, 10]: 25585 prefixes, 6 bad tuples
def c101_7 : PLift (mainCheck 101 9 2
    [0xa6b9fa36, 0x49bae084e, 0x9d1a24701, 0x2996d8789, 0x7e8c41d76, 0xe5765f35c] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [11, 12]: 22140 prefixes, 10 bad tuples
def c101_8 : PLift (mainCheck 101 11 2
    [0x383bc885563, 0xa18160973, 0xe902966a0, 0x5ba3efd0c, 0x5d5d09b59, 0xc16b86a71, 0xb77d74172, 0xa77f6c197, 0x926d83829, 0x7819ca8a4] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [13, 15]: 27455 prefixes, 15 bad tuples
def c101_9 : PLift (mainCheck 101 13 3
    [0xf613c2f14, 0x4ccdb3d5a, 0xb685b51a0, 0xb90a6358d, 0x26445d6d51c, 0x510e04e7f, 0x2449dc6e9, 0x4d05456b0, 0x582ab86d7, 0xc1097e2fd, 0x1f0f124fdf3, 0x3df44af18, 0xa6ad9c0a0, 0x2397a795a,
     0x597945858] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [16, 19]: 27439 prefixes, 18 bad tuples
def c101_10 : PLift (mainCheck 101 16 4
    [0x68a7674db, 0x66e167530, 0xf5d069e7e, 0xbb684d6464, 0x5480bc525, 0xf9ec39a08, 0xe5288bd08, 0x2bf816554bf, 0x6f6b15ba6, 0x8bdc63947, 0x8b339046e, 0x3df866d43, 0xd33de0064, 0x223be2092,
     0x574fa4488, 0xa5dd43ed2, 0x74387f9812, 0xf17e06584] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [20, 26]: 28826 prefixes, 15 bad tuples
def c101_11 : PLift (mainCheck 101 20 7
    [0x21f171d942f, 0xcb33485e, 0x2f6e9ef12, 0x57281b60d, 0xcd9888461, 0x930325f11, 0x3dac34ee079, 0x76ad582421, 0xa4b9a017e, 0x9cbf79fce, 0x59444179b, 0x5097b6f9c, 0x6b79a82972, 0x831649627,
     0xc5d9c882a] = some []) := ⟨by decide +kernel⟩

-- p = 101, a1 in [27, 50]: 17550 prefixes, 0 bad tuples
def c101_12 : PLift (mainCheck 101 27 24
    [] = some []) := ⟨by decide +kernel⟩

theorem sorted101 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 101 / 2 → Q 101 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 50 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 27 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c101_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 :=
  solve_of_sorted 101 (by norm_num) (by norm_num) sorted101

-- p = 19, a1 in [1, 9]: 495 prefixes, 45 bad tuples
def c19_0 : PLift (mainCheck 19 1 9
    [0x4052cc484, 0x28f181148, 0x48b38744d, 0x38848d30f, 0xc44640128f, 0x283111306, 0xa11148e207, 0x4862cc105, 0x720d4490c4, 0x1ca3d22d0, 0x14a087483348, 0x1128f488383, 0xb10e192090, 0xc14f211290,
     0x1010cc2c5, 0xf2cc14308d, 0xc110e308, 0xd38f0431c8, 0x147089408, 0x10a348045, 0x110ce2cc18a, 0x20908d383, 0x80ce3cc04a, 0x1822d230e, 0x149210191, 0x48534f2c9, 0x344241405, 0x48314444c,
     0x11c614b242, 0xa21148f345, 0x38605024f, 0x142187048, 0xd14b40a042, 0xe4091911c8, 0xe210247344, 0x620338a044, 0x40838204d, 0x34e20308a, 0x383192111, 0xcf05114d, 0xcd445484, 0x44e1070d2,
     0x5030a204, 0x848610a090, 0x3ce04c40608a] = some []) := ⟨by decide +kernel⟩

theorem sorted19 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 19 / 2 → Q 19 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 9 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c19_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol19 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 19 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 19 ≤ s * x i % (7 * 19) ∧ s * x i % (7 * 19) ≤ 6 * 19 :=
  solve_of_sorted 19 (by norm_num) (by norm_num) sorted19

-- p = 61, a1 in [1, 7]: 25970 prefixes, 100 bad tuples
def c61_0 : PLift (mainCheck 61 1 7
    [0xe55aef973, 0x6ab5a1d50, 0x4ee0dad8a, 0x887158256, 0x3b86c99b0, 0x547c22318, 0x9f834855d, 0x894d0762d, 0x31c650f34, 0x1d4ce2458, 0x1525bdaf153, 0x37a252bea, 0x9d2cf00c8, 0x1d61be8d213,
     0x55ada012f, 0x750606734, 0xaded71710, 0x1dfc1c0d2, 0x754a068a3, 0x5a47127ba, 0x4c66ad7b5, 0x68db459db, 0x3b8953b09, 0xd0f9782f0, 0x82a4986a4, 0x95d3a8648, 0x7d2577ca0, 0x7a15438f2, 0x797dec716,
     0x62280e0b0, 0x25364e7359f, 0x97671f5eb, 0x3bd67723acb, 0x14e8ea217, 0x57416dbb0, 0x66dd89883, 0xd2e4a6888, 0xa9780569f, 0x5e0d22a88, 0x8f30e584f, 0xa0ab971cd, 0x9474e4850, 0x267b3215096,
     0xce4ab5dc2a, 0x4a553865d, 0xce5ad3220, 0x75b1f3e52, 0xb439b1d2e, 0x2d4eacad5, 0x5437cb8d7, 0x502d989cf, 0x8cfae66c8, 0x349a0b207, 0x2a5ac7426, 0xbcda9218c, 0x3091370e335, 0x893f259a1,
     0xd1aadb20d, 0x8aa20deeb, 0x363658357f3, 0x8e6bc96f5, 0x2096766cd, 0xd103ae1c6, 0x7d786dd76, 0x4e56ed8dc, 0x3ac2deaba, 0x6d526d597, 0x90fcc46e1, 0x7577eb708, 0x2990aa9d5, 0xbc32e6454,
     0x499024e1, 0x273891701, 0xcf208e9cf, 0xb5e3453d1, 0xa5e121c2b, 0x4b53161aa, 0xd9d558791, 0x442257a03, 0xdddb1c232, 0xe2f45ca090, 0x273c4f47a, 0xbe80eb7e0, 0x98e1b4d6, 0x3b31da339, 0x610ca2e95,
     0x90fc23538, 0x522ad1560, 0x1709947d8, 0xc24a8c8c8, 0x97a19a673, 0x1c55193e3, 0x75f64e1ae, 0x242766d8e, 0xf164520344, 0x4f362f19f, 0xaf2703656, 0x24a0aab20, 0xb1e53b11d, 0xe9158b30a] = some []) := ⟨by decide +kernel⟩

-- p = 61, a1 in [8, 30]: 14950 prefixes, 92 bad tuples
def c61_1 : PLift (mainCheck 61 8 23
    [0xa4c0954d7, 0x8f14796d6, 0x2aa3d0a79, 0x725650e71, 0x3639b28ab, 0x2029b7ee705, 0xe4e352d0f, 0x3cd89b104a4, 0xc6c90729a, 0xda42f4292, 0x396b68607b2, 0x6ac2c3961, 0xce5b0b1e2, 0x374651e58,
     0x8019b0c64, 0x41467cd03, 0x1edb89329, 0x3569287b6dd, 0xda843039d, 0x111f3697a9d, 0x4b6badd3a, 0xd4941f6dd, 0xa36852aa3, 0xada9e241, 0x1df89de56, 0x12d8a8664ef, 0x21b611829, 0xd59c74da7,
     0xbd6e3b663, 0x5cddb2aed, 0x1253a69f6, 0x3ce6e7a83, 0xaecbcaf0d, 0x3e14ac0da, 0xcf0d5d3db, 0x8ab6459e9, 0x1e707199a, 0x56ea90f11, 0x3ba898d1835, 0x574181b4f, 0x94a562ac1, 0x1d96fc0b548,
     0x7eb56f19d, 0x8c8af2614, 0x77b9b18f6, 0x495bf5418, 0xa20c93d4d, 0x14d8294c7, 0xeaa435376, 0x77c3b27e4, 0x3854a95c8, 0x5f3d8bc08, 0x8346eede5, 0xb36ca0333, 0x1a1a0c18c8f, 0x1cbac57cc57,
     0xc1c198eda, 0x6d7e48a50, 0xdea5207c2, 0xef1152d1, 0x7d89a347b, 0x41b0f7629, 0x366935c60, 0xde05e3847, 0x54eab0cb1, 0xbb6cec431, 0xa4bf066ce, 0x72c748e2, 0xde573492e, 0x6ecc0c1d6, 0xab6b3140d,
     0x6608b2334, 0x7af2d56b5, 0x1e832368645, 0x2f852e6e8, 0xe6f432e9f, 0x7426e3049, 0xb635f2e15, 0x222680906a7, 0x79c2b209a, 0x20e77b7e2, 0xc56bdc643, 0xb74572381, 0xac8755f17, 0xea63ed455,
     0x60ac9f168, 0x7d1f132f3, 0xb145d992, 0xb02ce3a1e, 0xb17636170, 0xc8ef224bb, 0xccb04ef27b] = some []) := ⟨by decide +kernel⟩

theorem sorted61 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 61 / 2 → Q 61 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 30 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c61_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c61_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol61 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 61 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 61 ≤ s * x i % (7 * 61) ∧ s * x i % (7 * 61) ≤ 6 * 61 :=
  solve_of_sorted 61 (by norm_num) (by norm_num) sorted61

-- p = 71, a1 in [1, 2]: 14910 prefixes, 39 bad tuples
def c71_0 : PLift (mainCheck 71 1 2
    [0xc1c3939c7, 0x744b4fcd6, 0xb5c520f79, 0x3711538b1b3, 0x1e3a6c316, 0xdd108952d, 0x90c7479ed, 0xfba7583a0, 0x2e94d6848, 0x5db8521f8, 0x6793e61eb, 0x203a5798b, 0xbb8a9413b, 0x1a0372d6a,
     0x138574b8c, 0xbbe594726, 0xcf1d5017b, 0xd0c3b6c8a, 0x337195b44, 0x29b7efea5, 0x8d84bcb20, 0xdb216d396, 0xffd921e8, 0xb877abde3, 0xaac7897cd, 0x3d4092370, 0xa53064d8f, 0xcd53a92c2, 0xdc9bc4978,
     0x79619c7a, 0x19271b968, 0x522c9aa4a, 0xdf40bb491, 0x76069e2fd, 0x378239071, 0xe54a85674, 0xa4bfd6de1, 0x135550651, 0x70961b425] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [3, 3]: 6545 prefixes, 81 bad tuples
def c71_1 : PLift (mainCheck 71 3 1
    [0x9b4f2e3c4, 0xd4b286edb, 0xd77b562c4, 0xec3231e13, 0x317ca363a48, 0x1963a0162, 0xf10332b84, 0x44ca48c62, 0x58e960158, 0xf55e53305, 0x9ff30468e, 0x8bac1fd67, 0xec628e456, 0x58a8ba9e6,
     0xcd5907c7a, 0xe4779a8f2, 0x2aea4c9d1, 0x7a5c3d7d5, 0x83acc81b1, 0x4b1f4386a, 0xf6d239ab5, 0x5ef79c84a, 0x4fa1f7558, 0xe06cee91f, 0x186d64067a4, 0x22a8d9e0c, 0x7f854549b, 0xa84a616ca,
     0x6c7b60ef4, 0x529499fe8, 0x7fd859a8d, 0x2ff89ba16, 0x3e921bbf5, 0x2ad9727f4, 0x2d78cca0d, 0xdfdee7b84, 0x29381fb8c, 0x36338ad30, 0x3a6a5afd5, 0x9c872ed9a, 0xf19a88a1e, 0x381aff761, 0xfea9e3b0e,
     0xbabdf519d, 0x199cc5ae0, 0x65d3fe337, 0xc3f39846a, 0x7169531aa, 0x12f312539, 0x1a9515927, 0x990e330fc, 0x5329aa216, 0x9d38d6e7f, 0x1624ba8d6, 0xa888d83c4, 0x324dfdc11, 0xa7d57bbd2, 0xb748ee9e,
     0xa7ab058df, 0xfd6ea9135, 0x85a113e25, 0x74c5c47e4, 0xdfc2ba762, 0xa3ac46a9, 0x806e6f7f5, 0xb35e371f6, 0x3d136cfd5, 0x46b98a3b2, 0xa2906d847, 0x60d49c156, 0x72519e6f1, 0x270f1dd5a, 0xbf91b8d94,
     0xc46479994, 0x7db847e4a, 0xd0ab6849d, 0x2452fb957, 0xe87c2b441, 0xa72f77ea4, 0x71e9ea56e, 0xdfa54f1b5] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [4, 4]: 5984 prefixes, 110 bad tuples
def c71_2 : PLift (mainCheck 71 4 1
    [0x2d0f5f20736, 0xcf9167bd9, 0xf6fee1703, 0x2c3deb561, 0xba0113763, 0x35acbcf94, 0xde0f6a97f, 0x35d0f0293, 0x25e9af9c3, 0x39d662194, 0x303f9dd95, 0xff829771, 0x47ba7f386, 0xd7ea3132b, 0xea5b6a20,
     0x19dd5fc18, 0xdad0eff0, 0x5798319be, 0x8fd55d6c6, 0xfe74a9e9f, 0x1b57c4f0e, 0x114d607fa, 0x19dd4c0dc, 0xe86cb5fa1, 0xbfd56da2c, 0xfa7d57eb2, 0xd28bdc270, 0x55e9885a7, 0x5e00992da, 0x13cb57e12,
     0x6a41d4c4d, 0x15aefddb9, 0xdb132af43, 0x3f165a889, 0x12d815733, 0x8c5684779, 0x1c671eed2, 0xf46d51a5, 0x67ed43d9d, 0x4b270a2fb, 0x83578ab9d, 0x7aa9d21b0, 0x5d11a9826, 0xfd173ee16, 0x791bbf9dc,
     0xe5b87ee87, 0xe31d092a7, 0x6f70f2797, 0x3c88ad2c6, 0x238bf65fc, 0x810e6e2ef, 0xbb7208a9, 0x6c8a6655a, 0x59a51c255, 0xb6cd591dc, 0xc42beb7a0, 0x7084af67c, 0xf0a3be8da, 0x70c857f5b, 0x31f44de67,
     0xd778e177, 0x2e626c3ca, 0xe75f53ef, 0x5e5a019c8, 0x93dca29fa, 0x6f028d713, 0xa9a9cfb08, 0x9abcfaaaf, 0x9e6a85bf9, 0x8490f7a72, 0x8291936c8, 0x7fe88b843, 0xa67613162, 0x37f3897a2, 0x5fed1dde7,
     0xb7c9eefc1, 0x9f8483a3f, 0x5d6892115, 0xd97f1a2b8, 0xf602233af, 0x742b57b3f, 0x498ec6a5d, 0x898272b1a, 0x621a71770, 0x7ac5473a5, 0x2fa697ee5, 0xc6f12e064, 0xcef1f1f19, 0xc0b662849, 0x5a16fb90,
     0x7a195f25, 0xb82ca8b69, 0x245c6d632, 0x6f74fad6, 0x31aa3fbfc, 0x3aaec15e4, 0xbf7f2b148, 0xb08995e23, 0x737f1516e, 0x9b63d912d, 0x57aacc50b, 0x2e767ecce, 0x25d6d47bb, 0xf2c1b562d, 0xba3ffbbe7,
     0x960c7f4fa, 0xadee9d2a6, 0x230ad88fb, 0x88d4c20386, 0x4aebff783] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [5, 5]: 5456 prefixes, 92 bad tuples
def c71_3 : PLift (mainCheck 71 5 1
    [0x6c77e5a56, 0x7e1e395905, 0x28c5a1739, 0x4b282fa48, 0x9496efe66, 0xdd67b11a, 0x1b977459f, 0x446bdd0f9, 0x5c7725255, 0xab8b71a05, 0xf6798f757, 0x298560e26, 0xc8b0e858, 0x68b103e60,
     0x37c2b68bcc8, 0x296566730, 0xb16ef22a9, 0x4bd3375e8, 0x754134158, 0xc0c295789, 0x1cd45c7ec19, 0xae7092968, 0x6bfd84eb2, 0x8ca7dcca9, 0x573a7717b, 0x7c69a9092, 0xd576d5c4a, 0x964a3f81b,
     0xd682b9976, 0x8772a59ec, 0xb724a7f1d, 0x99574bb3f, 0x4207d71a3, 0x47a0ffbd0, 0xa834a7dbb, 0xc2473da9a, 0x96db1f0cc, 0x9318425d3, 0x7e36e5b85, 0x4c59504a6, 0xc036d5d19, 0xa6f2f712d, 0xd2a8ef172,
     0xa2fd05d8e, 0x3778cac76, 0xa210bb916, 0xedb2a4a70, 0x54ca62504, 0xf835eb9e2, 0x9e4ebfdf1, 0xcb0231a92, 0x26e2d4578, 0xc4370eb97, 0xe0835a2e4, 0x569f71234, 0x40aca2c13, 0xe988db165, 0x501caf8a4,
     0x281814f38, 0x15c5173fd, 0x6e59f563f, 0xd1c29eca8, 0x215e81892, 0x68a430cbe, 0xd96b9e3af, 0xf70977fb4, 0xc3226505b, 0x6a5637a13, 0x95d8170e8, 0x822417f1f, 0x3afd3e9f6, 0xf81bdf6b2, 0xb45b82d67,
     0xd21941570, 0x9a3dc495d, 0x62a5aefbf, 0xb32fc25b0, 0x40346552b, 0x353d87294, 0xb3f2a29d8, 0x5e018959d, 0xd361b9a3d, 0xd7f6f89d3, 0xbf206149a, 0xb59621f45, 0x2a0961392, 0x41fe3d906, 0x8ef7a2287,
     0xf1d88aee4, 0x2518efa9e, 0x630b5229e, 0x96f799403] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [6, 6]: 4960 prefixes, 100 bad tuples
def c71_4 : PLift (mainCheck 71 6 1
    [0x11cc632b3a0, 0xab59ee37d, 0x9d0a0e462, 0xc830a33ab, 0xa1266bf60, 0xf60da1765, 0x19331a390, 0x20c994e91, 0xd9e802eb5, 0x386d65d542, 0x843f5ab9d, 0x8c185f9c4, 0x939d0677a, 0x77596d83f,
     0x9074275e9, 0xe63b1d10c, 0x1daa977d0, 0xc9c21a48c, 0x15fd6d6ef, 0x378356b6241, 0x69c4065ea, 0x4a281ffa6, 0xbe8e1215b, 0x6e2685628, 0xc2175ae62, 0x96ad5e1a1, 0xa0d126d53, 0xd9c15e352,
     0xc5d2fc9e, 0xf19d388f, 0x2f9e150e0, 0x77bcc2d47, 0xfc6f1d45e, 0x50595e3da, 0x29d66dda9, 0xd4146769f, 0x6d015c68b, 0x5d8f724e9, 0x59f4c4069, 0xa23d7fd8a, 0x2b67b8c48, 0xdd4e7b11a, 0x642b5daf4,
     0x277d04be4e2, 0xf8a7e966c, 0x5c34e71da, 0xb5faf41a2, 0xbd3c8e267, 0xae59d52ca, 0x261f77abc, 0x4b9769946, 0xede0d2d37, 0x4ffa22af5, 0x4affe2273, 0x512eb4746, 0x1e9883ca1, 0xe0475a822,
     0xd6650224d, 0x6a29a0a42, 0xd7f7cf776, 0xcb1907a84, 0x6d91d7d42, 0x197772112, 0x342ad24ca, 0x4a08a8d04, 0x7703db632, 0xc0439b8ea, 0x484453759, 0x4cf06adde, 0xd2adf01f8, 0x527507d1, 0x95dd46dd4,
     0xd8474da5c, 0x9f870391b, 0xdf5e9b709, 0x87194f1b5, 0xbbed88de0, 0xb04622f9a, 0x6938492fb, 0xb248427f8, 0x7489781f2, 0xa4686da8c, 0x650c130f9, 0xc596c2d1c, 0xe58075d11, 0x17553cadd, 0x71b4dff70,
     0xcbf978816, 0x9f9ec5fb3, 0xd8e11d496, 0x48f7e0fd6, 0xf32162fe0, 0x11975061b, 0x155dc2be7a5, 0x902e25434, 0x1798147d8, 0x51e9f1c83, 0x58dcb3250, 0x2d98c9c51db, 0x1d594aa56] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [7, 9]: 12209 prefixes, 71 bad tuples
def c71_5 : PLift (mainCheck 71 7 3
    [0x68a4af27af, 0x1c1102e41e7, 0xb17129e6b, 0x4ccb02cd7, 0x7aec43bf6, 0x46a0998ef, 0x93e6e48f, 0xb3b0b04dc, 0x7b58051d1, 0x6e10a368b, 0xecb0abcf0, 0x6c269eaf9, 0x34fcc5450, 0x881856ddd,
     0xd670e28df, 0xffb81495b, 0xa269489e4, 0x3b6ce3e3f, 0x13773b872, 0xcfb0b29ba, 0x781b90851, 0x5b63c2ca7, 0x3dbdc23aa, 0x9ac579abf, 0x411f301ba, 0x2d21a6c65, 0x85ec0c12a, 0x3c5fb1956c4,
     0xe60ba309a, 0x79cc2d646, 0x65e25ced6, 0xf31519a8d0, 0x72e1e84ed, 0x6f77f008e, 0xe77266a65, 0x76bf677d9, 0x4bae6730f, 0xc57093719, 0x879701672, 0x831c03191, 0xb28171aa0, 0x3aa838c4a,
     0x71fc01756, 0x80f5818bb, 0xaabe02b28, 0x1c876bd7174, 0x1cd913725, 0xe4f177ccd, 0x41359d686, 0x3d593da0168, 0x5dfa8df6d, 0xe90f05b16, 0x3007a1a28df, 0xa4aa16b85, 0x2a45a0f0ba7, 0x9952a5c03,
     0xa7126bce2, 0xa9a49c0f7, 0x4704eb16a, 0x2a089e25a, 0x4723b3402, 0x5465974de, 0x82d0a56f1, 0x7467d2c42, 0xac33d2973, 0x5320e3053, 0xb4c141f15, 0x3ed0a2f2a, 0x1ab6d7a1e, 0xa73ec1383, 0xb9cd25348] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [10, 11]: 6201 prefixes, 74 bad tuples
def c71_6 : PLift (mainCheck 71 10 2
    [0x3e2b2e7585f, 0xce0b3ea8a, 0x519e44da2, 0xf786b710b, 0x4b9b7d7a, 0x342ac52c1, 0x2ad250762, 0x5cb3c4d59, 0x7d278a76e, 0x10c6d66f17b, 0x94163c4bb, 0x9e3604952, 0x6c242f6dc5, 0x52ea7f892,
     0x40496d92f, 0x121c4a475, 0xe90903753, 0xb378f0684, 0x474f587e9, 0x49bc24f9a, 0x5c28ad1a4, 0x88a3e0366, 0xe3b267605, 0x981f3542e, 0x17c534ee4, 0x192bdaab0, 0x4d8ebee42, 0x501b2f2ee, 0xb7be43491,
     0xfa4b69b06, 0xb2e8fa120, 0x2e4c62112de, 0xcc9abf6a, 0x444a999d8, 0x91a2d8fa2, 0x341a90f1138, 0x3a1ff2352, 0x3783bf8e2aa, 0xb09e11cd5, 0x8d7bfc72, 0xbb5fecfb9, 0x41d895e81, 0x43d4c3daa,
     0xe62ca3407, 0x88476d436, 0x4e7cbd7f5, 0x930f956ac, 0x3c45eb4d1, 0x54f2262b6, 0xe26468ffd, 0x984a913f9, 0x601da07f8, 0x55de846ab, 0xca09b0d7d, 0x9fdc827b8, 0x59a9c4064, 0x8c17f6816, 0x161b3c5b7,
     0xb5ffc1bce, 0x4024fc3f2, 0xf7486f979, 0x43d6e65ef, 0xab05026d5, 0xa4a92c614, 0x3e5cbc05a, 0x2b6a5cb41, 0xbd4f6c11e, 0xb9f9afdbd, 0xaafb41782, 0xddbb57d41, 0xe4ae23d9d, 0x29cb29a8d, 0xba9ef1ff9,
     0xabf94d926] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [12, 13]: 4900 prefixes, 92 bad tuples
def c71_7 : PLift (mainCheck 71 12 2
    [0x3037c41dc, 0x7835d2e41f, 0x6e89220a0, 0x95ddc7b7e, 0x6ffc9a88b, 0x9c4508318, 0x38d8c1719, 0x1e321c360, 0xef7b7ad43, 0x6cf5564fe, 0x1c54aa8f179, 0x8c19a577e, 0x80e25d3c4, 0x618e5cef,
     0xa4360e9cd, 0xb96caa5fe, 0x2dbdf374545, 0x8ef38065, 0xb98342c65, 0xfceafc828, 0x4a0d475521, 0x6bc1ccae2, 0xa225e06d3, 0x7f51a683e, 0x5709cc6c2, 0x90945c8a6, 0x5b7651241, 0x7c75bbae1,
     0x20d622f95, 0x9a57eac84, 0xd8987ac90, 0x5a055aee5, 0x5baba3d47, 0xd9d414103, 0x777c0424f, 0x1fa44fcdd, 0x7786be83d, 0x44271a9b5, 0xc81b3565c, 0x17f95aacb42, 0x3d7581554, 0xac29b5a50,
     0x801e6f2ae, 0xa81e371d7, 0x3d754e52c, 0xe4ae32ec2, 0x56908db16, 0x71b2a27d7, 0x3c5569694, 0x401af1765, 0x652127c61, 0x8e2de1a89, 0x3e4f55a280a, 0xc521b2968, 0x35ce0d84390, 0x23c44f8d7f2,
     0x73c355dc7, 0xf1d083b78, 0x526d6f443, 0xe90ca221d, 0x1b0dda947, 0x3d2fceccb, 0xb0e423942, 0xc4b5fa683, 0xedb0e8d07, 0x2c326d327, 0xc10964d82, 0xb41d7047a, 0x475581a99, 0x1c4c15d60, 0xcdd489d9b,
     0xa2e703301, 0xc01b7e45d, 0x4da91b0a5, 0x608f23d19, 0xec406f824, 0x6750b6374, 0x4b9b03a38, 0xc4e999d7, 0x504922e56, 0x1ffe610f922, 0x5a7055d49, 0xb5d05cbf2, 0x2f8342890, 0x7a66f823, 0xd25623982,
     0x2fdee4abe, 0x3527e6665, 0x7701013e6, 0x65f6caa62, 0x7e669811b, 0x853e94e04] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [14, 19]: 8774 prefixes, 100 bad tuples
def c71_8 : PLift (mainCheck 71 14 6
    [0xf026206e1, 0x5271d972, 0x782db04af, 0x4e583c263, 0x313d8bc81, 0x1ac815497, 0xa88865c63, 0xf46d4352, 0xfc1a51493, 0x6649ddc03, 0x9d2febb8c, 0x137a76ab052, 0x80b983123, 0xaa84ad04c, 0x5996b377,
     0x652368a81, 0xf2abbe78e, 0x7c6496265, 0x7258feb53, 0xeb62f8ec5, 0x5a5c8782b, 0xb75df0079, 0xbc3741c6d, 0x217931bc2, 0x157da5f3f, 0x70cdbf660, 0x42a5336b, 0xb92df9111, 0xb0b05e450,
     0x2fd92c41b30, 0xd278b771, 0x1bef33bcc43, 0x154eb9040bb, 0xddbe93a0a, 0x9c78767ac, 0x954679b57, 0x8b8182bf5, 0x5db19b50, 0x361504a4c, 0xed70a0dec, 0xdcf07964d, 0x308caa580f6, 0x1ea690d30,
     0x34e7e60bca4, 0xba7f07d79, 0x38af118a8, 0x33005294e, 0xf75bb3407, 0x5c1958c50, 0x4d5bc53aa, 0x1913f4ab8f6, 0x43604cd5d, 0x7cd4acfb1, 0x4fb675381, 0xd2bd42051, 0x7bd56e7f1, 0xd8227ad2b,
     0x78a85a9dd, 0xbf946dd4a, 0x85b4a9903, 0x2479f1b186d, 0x7abcb5e05, 0xaed799091, 0xc46f227f5, 0x5c7f2a6a3, 0x7b8044692, 0x6d28af05d, 0x7598f573, 0xd39efa14f, 0x3e59f6a05, 0xd24f651b0,
     0x25fbfad39, 0xe3607d592, 0xea3d01386, 0xa3e8fae74, 0xc7d9d8c81, 0x6ba9c5d81, 0x88aeacd24, 0x3e591b04d, 0x2c5caf4ab, 0x6fdcfd5b, 0xc7de828a8, 0xe6ff5a053, 0x464c6a38a, 0x77a1eb6d8, 0x7987ee28b,
     0x261e917a3, 0xd01aae10e, 0x44d1b2401, 0xe1ddd904e, 0xf3515c836, 0x191b481854e, 0x97fe6ab75, 0xbc638348f, 0xa0bb2794a, 0xd8c696d47, 0xd92bab3c3, 0x85c1b0655, 0xc6e7de946, 0xbfb33210d6] = some []) := ⟨by decide +kernel⟩

-- p = 71, a1 in [20, 35]: 3876 prefixes, 15 bad tuples
def c71_9 : PLift (mainCheck 71 20 16
    [0xb3b09a928, 0x1b0963fc510, 0x45d504c1f, 0x7ae066b17, 0x2e445ab8786, 0xc547fcd86, 0xa59ff4771, 0xcf21685fa8, 0x20ebdd05e, 0x67c729053, 0x8f4c1116c, 0x137458704ba, 0xe98b81f56, 0x7f41a61ed,
     0x3e45654c2] = some []) := ⟨by decide +kernel⟩

theorem sorted71 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 71 / 2 → Q 71 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 35 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c71_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol71 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 71 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 71 ≤ s * x i % (7 * 71) ∧ s * x i % (7 * 71) ≤ 6 * 71 :=
  solve_of_sorted 71 (by norm_num) (by norm_num) sorted71

-- p = 83, a1 in [1, 2]: 23821 prefixes, 5 bad tuples
def c83_0 : PLift (mainCheck 83 1 2
    [0x6642b0316, 0x55f3d0225, 0x66d69184a, 0x2b3a9bd52, 0x56f7cb379] = some []) := ⟨by decide +kernel⟩

-- p = 83, a1 in [3, 5]: 29679 prefixes, 16 bad tuples
def c83_1 : PLift (mainCheck 83 3 3
    [0x8581e8826, 0x1c4425e7d, 0xf4624ec5d, 0xb4e2be84c, 0x3f29c13d40c, 0x179f60906, 0xfb3a14e2, 0xc6da08be, 0xa09da6394, 0x190925ad937, 0x2dbc2628362, 0x84d3fbcc, 0x1d151948c, 0x30d9cbdf2,
     0x22c731ad8, 0x6dcb9ee41] = some []) := ⟨by decide +kernel⟩

-- p = 83, a1 in [6, 9]: 29891 prefixes, 8 bad tuples
def c83_2 : PLift (mainCheck 83 6 4
    [0x2a0fdeb64d7, 0x77d4c98a7, 0x1050407ed13, 0x74e645d7b, 0xee32a01e74, 0x6b2211c53, 0x68a633843, 0x991cc53c7] = some []) := ⟨by decide +kernel⟩

-- p = 83, a1 in [10, 15]: 28609 prefixes, 22 bad tuples
def c83_3 : PLift (mainCheck 83 10 6
    [0x110b474cd4d, 0x19d3b292e, 0x161eaba8785, 0x305b914cc66, 0x37c8435dbc1, 0xa4bbbe4fa, 0x31077b08d, 0x48a08f87e, 0xecdcf0a461, 0x3348d218738, 0x1897137c2d0, 0x2ab874c56, 0x34c583dd0,
     0x32b9425f0aa, 0x3e1f8ae5d, 0xfdda3268a, 0x8bcc85996, 0xfa91fd620, 0x3eb43c081, 0x717113e7b, 0x29b5e265c4b, 0x4c1d5c225] = some []) := ⟨by decide +kernel⟩

-- p = 83, a1 in [16, 41]: 23751 prefixes, 15 bad tuples
def c83_4 : PLift (mainCheck 83 16 26
    [0x6e31765a, 0x21093b6de, 0x585671311, 0x29c3712ccce, 0x3a304054dd, 0xecaff78e4, 0x2fb9a90cd, 0x3f6e80e1457, 0x47ab45cd6, 0x63f585fad, 0x8ad19c391, 0x36cf49c39, 0x263311f33, 0x223981122a5,
     0x1fc0918e9] = some []) := ⟨by decide +kernel⟩

theorem sorted83 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 83 / 2 → Q 83 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 41 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c83_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol83 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 83 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 83 ≤ s * x i % (7 * 83) ∧ s * x i % (7 * 83) ≤ 6 * 83 :=
  solve_of_sorted 83 (by norm_num) (by norm_num) sorted83

-- p = 97, a1 in [1, 1]: 19600 prefixes, 0 bad tuples
def c97_0 : PLift (mainCheck 97 1 1
    [] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [2, 2]: 18424 prefixes, 3 bad tuples
def c97_1 : PLift (mainCheck 97 2 1
    [0x69e3763b9, 0xb584672dc, 0x5888fc634] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [3, 3]: 17296 prefixes, 3 bad tuples
def c97_2 : PLift (mainCheck 97 3 1
    [0x6927bc1ad, 0xa9f6dc485, 0x1c33c4715a1] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [4, 4]: 16215 prefixes, 3 bad tuples
def c97_3 : PLift (mainCheck 97 4 1
    [0x5507cda04, 0xdda33dac4, 0x7386cbe9e] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [5, 6]: 29370 prefixes, 10 bad tuples
def c97_4 : PLift (mainCheck 97 5 2
    [0xfa8deeecab, 0xfa6ddb61, 0x331f4997b0f, 0xab9a731ac, 0x1b3b3e5f8, 0x5f32e0e1b, 0x688b8b415, 0xe1b2ae1a, 0x1280db0ea1b, 0x3ae660ef809] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [7, 8]: 25585 prefixes, 1 bad tuples
def c97_5 : PLift (mainCheck 97 7 2
    [0xf134881dd] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [9, 10]: 22140 prefixes, 2 bad tuples
def c97_6 : PLift (mainCheck 97 9 2
    [0x4c98d0d9ba, 0xf4bb0eca1] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [11, 13]: 27455 prefixes, 1 bad tuples
def c97_7 : PLift (mainCheck 97 11 3
    [0x60c551d0a] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [14, 17]: 27439 prefixes, 10 bad tuples
def c97_8 : PLift (mainCheck 97 14 4
    [0x8d014a61d, 0x79ef5ae4, 0x366bf26c350, 0x58e06a434, 0x1fa52d660, 0xb887876fe, 0x72a34fe1a, 0xae28cdebb, 0x36d4ffda102, 0x2c060f8eb5a] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [18, 24]: 28826 prefixes, 8 bad tuples
def c97_9 : PLift (mainCheck 97 18 7
    [0xe44592a43, 0x71fb1e2d8, 0x7603c89be, 0x77fd3859, 0xe5f4dc0d6, 0x1bcc1516f, 0x6d5789767, 0x3cecc5960] = some []) := ⟨by decide +kernel⟩

-- p = 97, a1 in [25, 48]: 17550 prefixes, 3 bad tuples
def c97_10 : PLift (mainCheck 97 25 24
    [0x6c247333fb, 0x830418848, 0xbf965f313] = some []) := ⟨by decide +kernel⟩

theorem sorted97 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 97 / 2 → Q 97 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 48 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 25 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c97_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol97 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 97 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 97 ≤ s * x i % (7 * 97) ∧ s * x i % (7 * 97) ≤ 6 * 97 :=
  solve_of_sorted 97 (by norm_num) (by norm_num) sorted97

end LR7

theorem d1_proof : RB.H1 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol37, LR7.sol41, LR7.sol53, LR7.sol73, LR7.sol107]

theorem d2_proof : RB.H2 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [LR7.sol47, LR7.sol67, LR7.sol79, LR7.sol103]

theorem d3_proof : RB.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol13, LR7.sol31, LR7.sol59, LR7.sol89, LR7.sol101]

theorem d4_proof : RB.H4 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol19, LR7.sol61, LR7.sol71, LR7.sol83, LR7.sol97]

end LRA

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.H2 := by
  intro w hpos hmono _ _ _ _ _ _ _
  exact LRA.RA.le6 LRA.h1_proof
    (LRA.RB.main LRA.d1_proof LRA.d2_proof LRA.d3_proof LRA.d4_proof) 6 (by norm_num) le_rfl w hpos hmono
