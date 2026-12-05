import FormalConjectures.ErdosProblems.«633»

/-! Shorter proof that every triangle is `n`-simili-cuttable for all `n ∉ {0, 2, 3, 5}` via barycentric homothety strips. -/

namespace Erdos633Short

open Affine
open scoped EuclideanGeometry Similar NNReal

private noncomputable def homothety (s : ℝ) (c : ℝ²) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun x := s • x + c
  linear := s • LinearMap.id
  map_vadd' p v := by change s • (v + p) + c = s • v + (s • p + c); rw [smul_add, add_assoc]

private lemma homothety_inj {s : ℝ} (hs : s ≠ 0) (c : ℝ²) : Function.Injective (homothety s c) :=
  fun _ _ h => smul_right_injective ℝ² hs (add_right_cancel h)

private noncomputable def subTri (T : Triangle ℝ ℝ²) (s : ℝ) (hs : s ≠ 0) (a : Fin 3 → ℝ) :
    Triangle ℝ ℝ² :=
  T.map (homothety s (∑ i, a i • T.points i)) (homothety_inj hs _)

private lemma subTri_sim (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) (a : Fin 3 → ℝ) :
    (subTri T s hs a).points ∼ T.points := by
  refine ⟨⟨|s|, abs_nonneg s⟩, fun h => hs (abs_eq_zero.mp (congrArg NNReal.toReal h)), fun i j => ?_⟩
  simp only [subTri, Simplex.map_points, Function.comp_apply, homothety, AffineMap.coe_mk]
  rw [edist_dist, edist_dist, dist_add_right, dist_smul₀, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg s), ENNReal.ofReal_eq_coe_nnreal (abs_nonneg s)]
  rfl

private lemma subTri_comb (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a u : Fin 3 → ℝ}
    (ha : ∑ i, a i = 1 - s) (hu : ∑ i, u i = 1) :
    Finset.univ.affineCombination ℝ (subTri T s hs a).points u =
      Finset.univ.affineCombination ℝ T.points (fun i => a i + s * u i) := by
  have hw : ∑ i : Fin 3, (a i + s * u i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [subTri, Simplex.map_points, Function.comp_apply, homothety, AffineMap.coe_mk,
    smul_add, add_smul, Finset.sum_add_distrib, ← Finset.sum_smul, hu, one_smul, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private lemma subTri_sub (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a : Fin 3 → ℝ}
    (ha : ∑ i, a i = 1 - s) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, 0 ≤ a i + s) :
    (subTri T s hs a).closedInterior ⊆ T.closedInterior ∧
      (subTri T s hs a).interior ⊆ T.interior := by
  have hsum : ∀ {u : Fin 3 → ℝ}, ∑ i, u i = 1 → ∑ i, (a i + s * u i) = 1 := fun hu => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring
  have hconv : ∀ (i : Fin 3) (t : ℝ), a i + s * t = (1 - t) * a i + t * (a i + s) := fun _ _ => by ring
  constructor
  · rintro _ ⟨u, hu, huI, rfl⟩
    refine ⟨fun i => a i + s * u i, hsum hu, fun i => ?_, (subTri_comb T hs ha hu).symm⟩
    have hnn : ∀ j, 0 ≤ a j + s * u j := fun j => by
      rw [hconv]; exact add_nonneg (mul_nonneg (sub_nonneg.2 (huI j).2) (h0 j)) (mul_nonneg (huI j).1 (h1 j))
    have hs1 := hsum hu; rw [Fin.sum_univ_three] at hs1
    refine ⟨hnn i, ?_⟩
    match i with
    | 0 => linarith [hnn 1, hnn 2]
    | 1 => linarith [hnn 0, hnn 2]
    | 2 => linarith [hnn 0, hnn 1]
  · rintro _ ⟨u, hu, huI, rfl⟩
    refine ⟨fun i => a i + s * u i, hsum hu, fun i => ?_, (subTri_comb T hs ha hu).symm⟩
    have hpos : ∀ j, 0 < a j + s * u j := fun j => by
      rw [hconv]
      have hne : a j ≠ 0 ∨ a j + s ≠ 0 := by by_contra h; push Not at h; exact hs (by linarith)
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (huI j).2) (lt_of_le_of_ne (h0 j) h.symm))
          (mul_nonneg (huI j).1.le (h1 j))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (huI j).2.le) (h0 j))
          (mul_pos (huI j).1 (lt_of_le_of_ne (h1 j) h.symm))
    have hs1 := hsum hu; rw [Fin.sum_univ_three] at hs1
    refine ⟨hpos i, ?_⟩
    match i with
    | 0 => linarith [hpos 1, hpos 2]
    | 1 => linarith [hpos 0, hpos 2]
    | 2 => linarith [hpos 0, hpos 1]

private lemma mem_subTri_cl (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a w : Fin 3 → ℝ}
    (ha : ∑ i, a i = 1 - s) (hw : ∑ i, w i = 1) (h : ∀ i, 0 ≤ (w i - a i) / s) :
    Finset.univ.affineCombination ℝ T.points w ∈ (subTri T s hs a).closedInterior := by
  let u : Fin 3 → ℝ := fun i => (w i - a i) / s
  have hu : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, Finset.sum_sub_distrib, hw, ha, sub_sub_cancel, div_self hs]
  refine ⟨u, hu, fun i => ⟨h i, ?_⟩, ?_⟩
  · have hu' := hu; rw [Fin.sum_univ_three] at hu'
    match i with
    | 0 => linarith [h 1, h 2]
    | 1 => linarith [h 0, h 2]
    | 2 => linarith [h 0, h 1]
  · rw [subTri_comb T hs ha hu]; congr 1; funext i; simp only [u]; field_simp [hs]; ring

private lemma subTri_int_coords (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a : Fin 3 → ℝ}
    (ha : ∑ i, a i = 1 - s) {x : ℝ²} (hx : x ∈ (subTri T s hs a).interior) :
    ∃ w : Fin 3 → ℝ, ∑ i, w i = 1 ∧ (∀ i, 0 < (w i - a i) / s) ∧
      Finset.univ.affineCombination ℝ T.points w = x := by
  obtain ⟨u, hu, huI, rfl⟩ := hx
  refine ⟨fun i => a i + s * u i, by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring,
    fun i => by have : (a i + s * u i - a i) / s = u i := by field_simp [hs]; ring
                rw [this]; exact (huI i).1,
    (subTri_comb T hs ha hu).symm⟩

private lemma affine_inj (T : Triangle ℝ ℝ²) {w₁ w₂ : Fin 3 → ℝ} (h₁ : ∑ i, w₁ i = 1)
    (h₂ : ∑ i, w₂ i = 1) (he : Finset.univ.affineCombination ℝ T.points w₁ =
      Finset.univ.affineCombination ℝ T.points w₂) : w₁ = w₂ := by
  simpa using T.independent.indicator_eq_of_affineCombination_eq Finset.univ Finset.univ w₁ w₂ h₁ h₂ he

private def StrongCut (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i, (Ts i).points ∼ T.points) ∧
    (∀ i, (Ts i).interior ⊆ T.interior) ∧
    Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior) ∧
    ⋃ i, (Ts i).closedInterior = T.closedInterior

private lemma strongCut_two_mul (m : ℕ) (hm : 2 ≤ m) (T : Triangle ℝ ℝ²) :
    StrongCut (2 * m) T := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmpos : (0 : ℝ) < m := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hspos_t : 0 < ((m : ℝ) - 1) / m := div_pos (by linarith) hmpos
  have hspos_u : 0 < (1 : ℝ) / m := div_pos one_pos hmpos
  have hsneg_i : -(1 : ℝ) / m < 0 := div_neg_of_neg_of_pos (by norm_num) hmpos
  have hst : ((m : ℝ) - 1) / m ≠ 0 := hspos_t.ne'
  have hsu : (1 : ℝ) / m ≠ 0 := hspos_u.ne'
  have hsi : -(1 : ℝ) / m ≠ 0 := hsneg_i.ne
  let v3 (x y z : ℝ) : Fin 3 → ℝ := fun i => match i with | 0 => x | 1 => y | 2 => z
  let aTop : Fin 3 → ℝ := v3 (1 / (m : ℝ)) 0 0
  let aUp (j : ℕ) : Fin 3 → ℝ := v3 0 ((j : ℝ) / m) (((m : ℝ) - 1 - j) / m)
  let aInv (j : ℕ) : Fin 3 → ℝ := v3 (1 / (m : ℝ)) (((j : ℝ) + 1) / m) (((m : ℝ) - 1 - j) / m)
  have haTop : ∑ i, aTop i = 1 - ((m : ℝ) - 1) / m := by
    rw [Fin.sum_univ_three]; dsimp [aTop, v3]; field_simp [hm0]; ring
  have haUp (j : ℕ) : ∑ i, aUp j i = 1 - 1 / (m : ℝ) := by
    rw [Fin.sum_univ_three]; dsimp [aUp, v3]; field_simp [hm0]; ring
  have haInv (j : ℕ) : ∑ i, aInv j i = 1 - -(1 : ℝ) / m := by
    rw [Fin.sum_univ_three]; dsimp [aInv, v3]; field_simp [hm0]; ring
  let tile (i : Fin (2 * m)) : Triangle ℝ ℝ² :=
    if i.1 = 0 then subTri T (((m : ℝ) - 1) / m) hst aTop
    else if i.1 ≤ m then subTri T (1 / m) hsu (aUp (i.1 - 1))
    else subTri T (-1 / m) hsi (aInv (i.1 - m - 1))
  have hsub : ∀ i, (tile i).closedInterior ⊆ T.closedInterior ∧ (tile i).interior ⊆ T.interior := fun i => by
    have hs1 : 0 ≤ ((m : ℝ) - 1) / m := hspos_t.le
    dsimp only [tile]; split_ifs with h0 h1
    · refine subTri_sub T hst haTop (fun k => ?_) (fun k => ?_) <;>
        (fin_cases k <;> dsimp [aTop, v3] <;> positivity)
    · have hj : ((i.1 - 1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (show i.1 - 1 + 1 ≤ m by omega)
      refine subTri_sub T hsu (haUp _) (fun k => ?_) (fun k => ?_) <;>
        (fin_cases k <;> dsimp [aUp, v3] <;>
          first | positivity | exact div_nonneg (by linarith) hmpos.le | rw [← add_div]; exact div_nonneg (by linarith) hmpos.le)
    · have hj : ((i.1 - m - 1 : ℕ) : ℝ) + 2 ≤ m := by exact_mod_cast (show i.1 - m - 1 + 2 ≤ m by omega)
      refine subTri_sub T hsi (haInv _) (fun k => ?_) (fun k => ?_) <;>
        (fin_cases k <;> dsimp [aInv, v3] <;>
          first | positivity | exact div_nonneg (by linarith) hmpos.le | rw [← add_div]; exact div_nonneg (by linarith) hmpos.le)
  refine ⟨tile, fun i => by dsimp only [tile]; split_ifs <;> exact subTri_sim T _ _,
    fun i => (hsub i).2, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]; intro x hxi hxj
    have coord (k : Fin (2 * m)) (hx : x ∈ (tile k).interior) :
        ∃ w : Fin 3 → ℝ, ∑ r, w r = 1 ∧ Finset.univ.affineCombination ℝ T.points w = x ∧
          ((k.1 = 0 ∧ 1 / (m : ℝ) < w 0) ∨
           (0 < k.1 ∧ k.1 ≤ m ∧ 0 < w 0 ∧ ((k.1 - 1 : ℕ) : ℝ) / m < w 1 ∧
              ((m : ℝ) - 1 - (k.1 - 1 : ℕ)) / m < w 2) ∨
           (m < k.1 ∧ w 0 < 1 / (m : ℝ) ∧ w 1 < (((k.1 - m - 1 : ℕ) : ℝ) + 1) / m ∧
              w 2 < ((m : ℝ) - 1 - (k.1 - m - 1 : ℕ)) / m)) := by
      dsimp only [tile] at hx; split_ifs at hx with hk0 hk1
      · obtain ⟨w, hw, hpos, hax⟩ := subTri_int_coords T hst haTop hx
        have h0 := sub_pos.1 ((div_pos_iff_of_pos_right hspos_t).1 (hpos 0))
        exact ⟨w, hw, hax, Or.inl ⟨hk0, by simpa [aTop, v3] using h0⟩⟩
      · obtain ⟨w, hw, hpos, hax⟩ := subTri_int_coords T hsu (haUp _) hx
        refine ⟨w, hw, hax, Or.inr (Or.inl ⟨by omega, hk1, ?_, ?_, ?_⟩)⟩
        · simpa [aUp, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hspos_u).1 (hpos 0))
        · simpa [aUp, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hspos_u).1 (hpos 1))
        · simpa [aUp, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hspos_u).1 (hpos 2))
      · obtain ⟨w, hw, hpos, hax⟩ := subTri_int_coords T hsi (haInv _) hx
        have hlt : ∀ r, w r < aInv (k.1 - m - 1) r := fun r => by
          have h := mul_neg_of_pos_of_neg (hpos r) hsneg_i
          rw [div_mul_cancel₀ _ hsi] at h; linarith
        exact ⟨w, hw, hax, Or.inr (Or.inr ⟨by omega, hlt 0, hlt 1, hlt 2⟩)⟩
    obtain ⟨w, hw, hax, ci⟩ := coord i hxi
    obtain ⟨w', hw', hax', cj⟩ := coord j hxj
    obtain rfl := affine_inj T hw hw' (hax.trans hax'.symm)
    rw [Fin.sum_univ_three] at hw
    have hm1 : ∀ a b : ℝ, a / (m : ℝ) < b ↔ a < (m : ℝ) * b := fun a b => div_lt_iff₀' hmpos
    have hm2 : ∀ a b : ℝ, b < a / (m : ℝ) ↔ (m : ℝ) * b < a := fun a b => lt_div_iff₀' hmpos
    rcases ci with ⟨hi0, hw0⟩ | ⟨hi0, hi1, hw0, hw1, hw2⟩ | ⟨hi1, hw0, hw1, hw2⟩ <;>
    rcases cj with ⟨hj0, hw0'⟩ | ⟨hj0, hj1, hw0', hw1', hw2'⟩ | ⟨hj1, hw0', hw1', hw2'⟩
    · exact hij (Fin.ext (by omega))
    · rw [hm1] at hw0 hw1' hw2'; nlinarith
    · linarith
    · rw [hm1] at hw0' hw1 hw2; nlinarith
    · rw [hm1] at hw1 hw2 hw1' hw2'
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => hij (Fin.ext h)) with hlt | hlt
      · have : ((i.1 - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - 1 + 1 ≤ j.1 - 1 by omega)
        nlinarith
      · have : ((j.1 - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - 1 + 1 ≤ i.1 - 1 by omega)
        nlinarith
    · rw [hm1] at hw1 hw2; rw [hm2] at hw1' hw2'
      by_cases hcmp : i.1 - 1 ≤ j.1 - m - 1
      · have : ((i.1 - 1 : ℕ) : ℝ) ≤ ((j.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast hcmp
        linarith
      · have : ((j.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - m - 1 + 1 ≤ i.1 - 1 by omega)
        linarith
    · linarith
    · rw [hm1] at hw1' hw2'; rw [hm2] at hw1 hw2
      by_cases hcmp : j.1 - 1 ≤ i.1 - m - 1
      · have : ((j.1 - 1 : ℕ) : ℝ) ≤ ((i.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast hcmp
        linarith
      · have : ((i.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - m - 1 + 1 ≤ j.1 - 1 by omega)
        linarith
    · rw [hm2] at hw0 hw1 hw2 hw1' hw2'
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => hij (Fin.ext h)) with hlt | hlt
      · have : ((i.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - m - 1 + 1 ≤ j.1 - m - 1 by omega)
        nlinarith
      · have : ((j.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - m - 1 + 1 ≤ i.1 - m - 1 by omega)
        nlinarith
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i => (hsub i).1) ?_
    rintro _ ⟨w, hw, hwI, rfl⟩
    by_cases htop : 1 / (m : ℝ) ≤ w 0
    · refine Set.mem_iUnion.2 ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [tile]; simp only [↓reduceIte]
      refine mem_subTri_cl T hst haTop hw fun k => div_nonneg ?_ hspos_t.le
      fin_cases k <;> dsimp [aTop, v3] <;> linarith [(hwI 0).1, (hwI 1).1, (hwI 2).1]
    · push Not at htop
      let j : ℕ := min (m - 1) ⌊(m : ℝ) * w 1⌋₊
      have hj_lt : j < m := by omega
      have hj_le : (j : ℝ) ≤ (m : ℝ) * w 1 := by
        by_cases hmin : m - 1 ≤ ⌊(m : ℝ) * w 1⌋₊
        · have : j = m - 1 := by omega
          rw [this]; exact (Nat.cast_le.2 hmin).trans (Nat.floor_le (mul_nonneg hmpos.le (hwI 1).1))
        · have : j = ⌊(m : ℝ) * w 1⌋₊ := by omega
          rw [this]; exact Nat.floor_le (mul_nonneg hmpos.le (hwI 1).1)
      by_cases hup : ((m : ℝ) - 1 - j) / m ≤ w 2
      · refine Set.mem_iUnion.2 ⟨⟨j + 1, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, show j + 1 ≤ m by omega, Nat.add_sub_cancel]
        refine mem_subTri_cl T hsu (haUp j) hw fun k => div_nonneg ?_ hspos_u.le
        fin_cases k <;> dsimp [aUp, v3]
        · linarith [(hwI 0).1]
        · rw [sub_nonneg, div_le_iff₀' hmpos]; exact hj_le
        · linarith
      · push Not at hup
        have hj_lt' : j < m - 1 := by
          by_contra hge
          have hjeq : j = m - 1 := by omega
          have hjr : (j : ℝ) = m - 1 := by rw [hjeq, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hjr] at hup; have : ((m : ℝ) - 1 - ((m : ℝ) - 1)) / m = 0 := by ring
          linarith [(hwI 2).1]
        have hj_eq : j = ⌊(m : ℝ) * w 1⌋₊ := by omega
        have hj_gt : (m : ℝ) * w 1 < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one _
        refine Set.mem_iUnion.2 ⟨⟨j + m + 1, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show j + m + 1 ≠ 0 by omega, show ¬ j + m + 1 ≤ m by omega, ↓reduceIte,
          show j + m + 1 - m - 1 = j by omega]
        refine mem_subTri_cl T hsi (haInv j) hw fun k => div_nonneg_of_nonpos ?_ hsneg_i.le
        fin_cases k <;> dsimp [aInv, v3]
        · linarith
        · rw [sub_nonpos, le_div_iff₀' hmpos]; linarith
        · linarith

private lemma strongCut_add_three {n : ℕ} (hn : 1 ≤ n) {T : Triangle ℝ ℝ²} (h : StrongCut n T) :
    StrongCut (n + 3) T := by
  obtain ⟨Ts, hsim, hint, hdisj, hunion⟩ := h
  obtain ⟨Us, hUsim, hUint, hUdisj, hUunion⟩ := strongCut_two_mul 2 le_rfl (Ts ⟨0, by omega⟩)
  let tile (i : Fin (n + 3)) : Triangle ℝ ℝ² :=
    if hi : i.1 < 4 then Us ⟨i.1, hi⟩ else Ts ⟨i.1 - 3, by omega⟩
  refine ⟨tile, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · dsimp only [tile]; split_ifs with hi
    · exact (hUsim _).trans (hsim _)
    · exact hsim _
  · dsimp only [tile]; split_ifs with hi
    · exact (hUint _).trans (hint _)
    · exact hint _
  · intro i j hij
    dsimp only [tile]; split_ifs with hi hj
    · exact hUdisj fun e => hij (Fin.ext (congrArg (Fin.val (n := 4)) e))
    · exact (hdisj (show (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 - 3, by omega⟩ by intro e; have := congrArg Fin.val e; dsimp at this; omega)).mono_left (hUint _)
    · exact (hdisj (show (⟨i.1 - 3, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by intro e; have := congrArg Fin.val e; dsimp at this; omega)).mono_right (hUint _)
    · exact hdisj fun e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega))
  · rw [← hunion]; ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨i, hx⟩; dsimp only [tile] at hx; split_ifs at hx with hi
      · refine ⟨⟨0, by omega⟩, ?_⟩; rw [← hUunion]; exact Set.mem_iUnion.2 ⟨⟨i.1, hi⟩, hx⟩
      · exact ⟨⟨i.1 - 3, by omega⟩, hx⟩
    · rintro ⟨j, hx⟩
      by_cases hj : j.1 = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [this, ← hUunion] at hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        exact ⟨⟨k.1, by omega⟩, by dsimp only [tile]; simp only [k.2, ↓reduceDIte]; exact hk⟩
      · refine ⟨⟨j.1 + 3, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show ¬ j.1 + 3 < 4 by omega, ↓reduceDIte]
        have : (⟨j.1 + 3 - 3, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rwa [this]

end Erdos633Short

theorem OMA.solution : type_of% @Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five := by
  open Erdos633Short in
  intro n T hn₀ hn₂ hn₃ hn₅
  have toSim : ∀ {m}, StrongCut m T → Erdos633.IsSimiliCuttable m T := fun ⟨Ts, hs, _, hd, hu⟩ =>
    ⟨Ts, fun i j => (hs i).trans (hs j).symm, hd, hu⟩
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨fun _ => T, fun _ _ => .refl _, fun i j h => (h (Subsingleton.elim i j)).elim, Set.iUnion_const _⟩
  · by_cases hev : n % 2 = 0
    · rw [show n = 2 * (n / 2) by omega]
      exact toSim (strongCut_two_mul (n / 2) (by omega) T)
    · rw [show n = 2 * ((n - 3) / 2) + 3 by omega]
      exact toSim (strongCut_add_three (by omega) (strongCut_two_mul ((n - 3) / 2) (by omega) T))
