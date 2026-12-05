import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib.Analysis.Convex.StrictConvexBetween

-- Credit: @meteorite6

/-!
On any balanced restriction of the endpoint sets, at most one middle point
can support a perfect matching. This gives a deficit for every choice of centers.
Only the order with the third color between the first two remains to analyze.
Transposing colors also permutes the sides, inverting the triangle gain.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1

open EuclideanGeometry
open scoped Classical

/-- Every nonempty balanced pair of endpoint classes misses at least one
incidence per middle point, with at most one exception. -/
def H1 : Prop :=
  ∀ (X Y Z : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    X.Nonempty → X.card = Y.card → Disjoint X Z → Disjoint Y Z →
    (∀ L ∈ A, ∀ p ∈ L, ∀ q ∈ L, p ≠ q → line[ℝ, p, q] = L) →
    (∀ L ∈ A, (X.filter (fun p => p ∈ L)).card = 1) →
    (∀ L ∈ A, (Y.filter (fun p => p ∈ L)).card = 1) →
    (∀ L ∈ A, (Z.filter (fun p => p ∈ L)).card = 1) →
    (∀ L ∈ A, ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z,
      x ∈ L → y ∈ L → z ∈ L → Wbtw ℝ x z y) →
    A.card + Z.card ≤ X.card * Z.card + 1

/-- Concentration in the interior order for a family satisfying the balanced
deficit on every restriction, including all two-center restrictions. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 16 * ρ ≤ 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ X Y Z D : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → D ⊆ S →
      Disjoint X Y → Disjoint X Z → Disjoint X D →
      Disjoint Y Z → Disjoint Y D → Disjoint Z D →
      ρ * S.card ≤ X.card → ρ * S.card ≤ Y.card →
      ρ * S.card ≤ Z.card → ρ * S.card ≤ D.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1 ∧
          (Z.filter (fun p => p ∈ L)).card = 1 ∧ (D.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ X ∪ Y ∪ Z ∪ D, ρ * S.card ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ A, ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x ∈ L → y ∈ L → z ∈ L → Wbtw ℝ x z y) →
        (∀ U ⊆ X, ∀ V ⊆ Y, ∀ C ⊆ Z, U.Nonempty → U.card = V.card →
          (A.filter (fun L => (∃ x ∈ U, x ∈ L) ∧ (∃ y ∈ V, y ∈ L) ∧ (∃ z ∈ C, z ∈ L))).card +
            C.card ≤ U.card * C.card + 1) →
        ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B, L1 ≠ L2 → L1 ≠ L3 → L2 ≠ L3 →
            ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ w1 ∈ Z, ∀ w2 ∈ Y, ∀ w3 ∈ X,
              w1 ≠ z → w2 ≠ y → w3 ≠ x →
              x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
              w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
              ∀ a b c : ℝ, w1 = (1 - a) • x + a • y →
                z = (1 - b) • x + b • w2 → z = (1 - c) • w3 + c • y →
                Real.log ((1 - b) * (a / (1 - a)) / c) ∈ K

lemma recover_left {x y z : ℝ²} {t : ℝ} (ht : t ≠ 1)
    (hz : z = (1 - t) • x + t • y) :
    x = (1 - t / (t - 1)) • z + (t / (t - 1)) • y := by
  rw [← AffineMap.lineMap_apply_module] at hz ⊢
  rw [hz, AffineMap.lineMap_lineMap_left]
  have h : 1 - (1 - t / (t - 1)) * (1 - t) = 0 := by
    field_simp [sub_ne_zero.mpr ht]
    ring
  simp [h]

lemma recover_right {x y z : ℝ²} {t : ℝ} (ht : t ≠ 0)
    (hz : z = (1 - t) • x + t • y) : y = (1 - 1 / t) • x + (1 / t) • z := by
  rw [← AffineMap.lineMap_apply_module] at hz ⊢
  rw [hz, AffineMap.lineMap_lineMap_right]
  simp [ht]

lemma swap_left_gain (a b c : ℝ) (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    (1 - b / (b - 1)) * ((c / (c - 1)) / (1 - c / (c - 1))) / (a / (a - 1))
      = ((1 - b) * (a / (1 - a)) / c)⁻¹ := by
  have comp (t : ℝ) (ht : t < 0) : 1 - t / (t - 1) = -1 / (t - 1) := by
    field_simp [show t - 1 ≠ 0 by linarith]
    ring
  rw [comp b hb, comp c hc]
  field_simp [ha.ne, hc.ne, show b - 1 ≠ 0 by linarith, show 1 - b ≠ 0 by linarith,
    show c - 1 ≠ 0 by linarith]
  ring

lemma swap_right_gain (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (1 - 1 / a) * ((1 / b) / (1 - 1 / b)) / (1 / c) =
      ((1 - b) * (a / (1 - a)) / c)⁻¹ := by
  have comp (t : ℝ) (ht : 1 < t) : 1 - 1 / t = (t - 1) / t := by
    field_simp [show t ≠ 0 by linarith]
  rw [comp a ha, comp b hb]
  field_simp [show a ≠ 0 by linarith, show b ≠ 0 by linarith, show c ≠ 0 by linarith,
    sub_ne_zero.mpr hb.ne', sub_ne_zero.mpr hb.ne]
  ring

lemma log_mem_neg_image {q : ℝ} {K : Finset ℝ} (h : Real.log q⁻¹ ∈ K) :
    Real.log q ∈ K.image (fun r => -r) := by
  exact Finset.mem_image.mpr ⟨_, h, by simp⟩

lemma order_to_between {x y z : ℝ²} {t : ℝ} (h : z = (1 - t) • x + t • y) :
    (t < 0 → Wbtw ℝ z x y) ∧ (0 < t ∧ t < 1 → Wbtw ℝ x z y) ∧
      (1 < t → Wbtw ℝ x y z) := by
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · have e := recover_left (show t ≠ 1 by linarith) h
    rw [← AffineMap.lineMap_apply_module] at e
    rw [e]
    apply wbtw_lineMap_iff.mpr (Or.inr ⟨_, _⟩)
    · exact (div_pos_of_neg_of_neg ht (by linarith)).le
    · exact ((div_lt_one_of_neg (by linarith : t - 1 < 0)).mpr (by linarith)).le
  · rw [← AffineMap.lineMap_apply_module] at h
    rw [h]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨ht.1.le, ht.2.le⟩)
  · have e := recover_right (show t ≠ 0 by linarith) h
    rw [← AffineMap.lineMap_apply_module] at e
    rw [e]
    apply wbtw_lineMap_iff.mpr (Or.inr ⟨_, _⟩)
    · exact (one_div_pos.mpr (by linarith)).le
    · exact ((div_lt_one (by linarith : 0 < t)).mpr ht).le

lemma line_from_pair {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hl : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {x y : ℝ²}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : line[ℝ, x, y] = L := by
  obtain ⟨⟨p, -, q, -, _, rfl⟩, -⟩ := hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne

lemma restricted_mark {U X : Finset ℝ²} (hUX : U ⊆ X) (L : AffineSubspace ℝ ℝ²)
    (h : (X.filter (fun p => p ∈ L)).card = 1) (hu : ∃ x ∈ U, x ∈ L) :
    (U.filter (fun p => p ∈ L)).card = 1 := by
  have le := Finset.card_le_card (Finset.filter_subset_filter (fun p => p ∈ L) hUX)
  obtain ⟨x, hx, hxL⟩ := hu
  have pos := Finset.card_pos.mpr (show (U.filter (fun p => p ∈ L)).Nonempty from
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxL⟩⟩)
  omega

lemma all_restrictions (cap : H1) {X Y Z S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (mark : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1 ∧
      (Z.filter (fun p => p ∈ L)).card = 1)
    (bet : ∀ L ∈ A, ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x ∈ L → y ∈ L → z ∈ L → Wbtw ℝ x z y)
    (U : Finset ℝ²) (hU : U ⊆ X) (V : Finset ℝ²) (hV : V ⊆ Y)
    (C : Finset ℝ²) (hC : C ⊆ Z) (hne : U.Nonempty) (hbal : U.card = V.card) :
    (A.filter (fun L => (∃ x ∈ U, x ∈ L) ∧ (∃ y ∈ V, y ∈ L) ∧ (∃ z ∈ C, z ∈ L))).card +
      C.card ≤ U.card * C.card + 1 := by
  apply cap U V C _ hne hbal (dx.mono hU hC) (dy.mono hV hC)
  · intro L hL p hp q hq hpq
    exact line_from_pair (mark L (Finset.mem_filter.mp hL).1).1 hp hq hpq
  · intro L hL
    obtain ⟨hA, hu, -⟩ := Finset.mem_filter.mp hL
    exact restricted_mark hU L (mark L hA).2.1 hu
  · intro L hL
    obtain ⟨hA, -, hv, -⟩ := Finset.mem_filter.mp hL
    exact restricted_mark hV L (mark L hA).2.2.1 hv
  · intro L hL
    obtain ⟨hA, -, -, hc⟩ := Finset.mem_filter.mp hL
    exact restricted_mark hC L (mark L hA).2.2.2 hc
  · intro L hL x hx y hy z hz
    exact bet L (Finset.mem_filter.mp hL).1 x (hU hx) y (hV hy) z (hC hz)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H4 := by
  intro cap middle ρ hρ hcap s
  obtain ⟨k, η, hη, N, extract⟩ := middle ρ hρ hcap
  refine ⟨k, η, hη, N, ?_⟩
  intro S hS h5 X Y Z D hXS hYS hZS hDS dXY dXZ dXD dYZ dYD dZD
    cX cY cZ cD A hA mark deg ord
  have select (P Q R : Finset ℝ²) (pS : P ⊆ S) (qS : Q ⊆ S) (rS : R ⊆ S)
      (pq : Disjoint P Q) (pr : Disjoint P R) (pd : Disjoint P D)
      (qr : Disjoint Q R) (qd : Disjoint Q D) (rd : Disjoint R D)
      (cp : ρ * S.card ≤ P.card) (cq : ρ * S.card ≤ Q.card) (cr : ρ * S.card ≤ R.card)
      (unionEq : P ∪ Q ∪ R ∪ D = X ∪ Y ∪ Z ∪ D)
      (marks : ∀ L ∈ A, (P.filter (fun p => p ∈ L)).card = 1 ∧
        (Q.filter (fun p => p ∈ L)).card = 1 ∧ (R.filter (fun p => p ∈ L)).card = 1)
      (bet : ∀ L ∈ A, ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, p ∈ L → q ∈ L → r ∈ L → Wbtw ℝ p r q) :=
    extract S hS h5 P Q R D pS qS rS hDS pq pr pd qr qd rd cp cq cr cD A hA
      (fun L h => ⟨(mark L h).1, (marks L h).1, (marks L h).2.1, (marks L h).2.2, (mark L h).2.2.2.2⟩)
      (fun p hp => deg p (unionEq ▸ hp)) bet
      (all_restrictions cap pr qr (fun L h => ⟨(mark L h).1, marks L h⟩) bet)
  have betweenOn (L) (hL : L ∈ A) (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (z) (hz : z ∈ Z)
      (hxL : x ∈ L) (hyL : y ∈ L) (hzL : z ∈ L) :
      (s = 0 → Wbtw ℝ z x y) ∧ (s = 1 → Wbtw ℝ x z y) ∧ (s = 2 → Wbtw ℝ x y z) := by
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp dXY hx (h ▸ hy)
    have hline := line_from_pair (mark L hL).1 hxL hyL hxy
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hline.symm ▸ hzL)
    have hcomb : z = (1 - t) • x + t • y := ht.symm.trans (AffineMap.lineMap_apply_module x y t)
    have hs := ord L hL x hx y hy z hz hxL hyL hzL t hcomb
    obtain ⟨bl, bm, br⟩ := order_to_between hcomb
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨fun _ => bl h, fun e => ((by decide : (0 : Fin 3) ≠ 1) e).elim,
        fun e => ((by decide : (0 : Fin 3) ≠ 2) e).elim⟩
    · exact ⟨fun e => ((by decide : (1 : Fin 3) ≠ 0) e).elim, fun _ => bm h,
        fun e => ((by decide : (1 : Fin 3) ≠ 2) e).elim⟩
    · exact ⟨fun e => ((by decide : (2 : Fin 3) ≠ 0) e).elim,
        fun e => ((by decide : (2 : Fin 3) ≠ 1) e).elim, fun _ => br h⟩
  fin_cases s
  · obtain ⟨B, hBA, hB, K, hk, gain⟩ :=
      select Z Y X hZS hYS hXS dYZ.symm dXZ.symm dZD dXY.symm dYD dXD cZ cY cX
        (by ac_rfl)
        (fun L h => ⟨(mark L h).2.2.2.1, (mark L h).2.2.1, (mark L h).2.1⟩)
        (fun L h z hz y hy x hx hzL hyL hxL => (betweenOn L h x hx y hy z hz hxL hyL hzL).1 rfl)
    refine ⟨B, hBA, hB, K.image (fun r => -r), Finset.card_image_le.trans hk, ?_⟩
    intro L1 h1 L2 h2 L3 h3 e12 e13 e23 x hx y hy z hz u hu v hv w hw
      eu ev ew hx1 hy1 hu1 hx2 hv2 hz2 hw3 hy3 hz3 a b c ha hb hc
    have sa : a < 0 := by simpa using ord L1 (hBA h1) x hx y hy u hu hx1 hy1 hu1 a ha
    have sb : b < 0 := by simpa using ord L2 (hBA h2) x hx v hv z hz hx2 hv2 hz2 b hb
    have sc : c < 0 := by simpa using ord L3 (hBA h3) w hw y hy z hz hw3 hy3 hz3 c hc
    apply log_mem_neg_image
    rw [← swap_left_gain a b c sa sb sc]
    exact gain L3 h3 L2 h2 L1 h1 e23.symm e13.symm e12.symm z hz y hy x hx w hw v hv u hu
      ew ev eu hz3 hy3 hw3 hz2 hv2 hx2 hu1 hy1 hx1 _ _ _
      (recover_left (by linarith) hc) (recover_left (by linarith) hb) (recover_left (by linarith) ha)
  · exact select X Y Z hXS hYS hZS dXY dXZ dXD dYZ dYD dZD cX cY cZ rfl
      (fun L h => ⟨(mark L h).2.1, (mark L h).2.2.1, (mark L h).2.2.2.1⟩)
      (fun L h x hx y hy z hz hxL hyL hzL => (betweenOn L h x hx y hy z hz hxL hyL hzL).2.1 rfl)
  · obtain ⟨B, hBA, hB, K, hk, gain⟩ :=
      select X Z Y hXS hZS hYS dXZ dXY dXD dYZ.symm dZD dYD cX cZ cY
        (by ac_rfl)
        (fun L h => ⟨(mark L h).2.1, (mark L h).2.2.2.1, (mark L h).2.2.1⟩)
        (fun L h x hx z hz y hy hxL hzL hyL => (betweenOn L h x hx y hy z hz hxL hyL hzL).2.2 rfl)
    refine ⟨B, hBA, hB, K.image (fun r => -r), Finset.card_image_le.trans hk, ?_⟩
    intro L1 h1 L2 h2 L3 h3 e12 e13 e23 x hx y hy z hz u hu v hv w hw
      eu ev ew hx1 hy1 hu1 hx2 hv2 hz2 hw3 hy3 hz3 a b c ha hb hc
    have sa : 1 < a := by simpa using ord L1 (hBA h1) x hx y hy u hu hx1 hy1 hu1 a ha
    have sb : 1 < b := by simpa using ord L2 (hBA h2) x hx v hv z hz hx2 hv2 hz2 b hb
    have sc : 1 < c := by simpa using ord L3 (hBA h3) w hw y hy z hz hw3 hy3 hz3 c hc
    apply log_mem_neg_image
    rw [← swap_right_gain a b c sa sb sc]
    exact gain L2 h2 L1 h1 L3 h3 e12.symm e23 e13 x hx z hz y hy v hv u hu w hw
      ev eu ew hx2 hz2 hv2 hx1 hu1 hy1 hw3 hz3 hy3 _ _ _
      (recover_right (by linarith) hb) (recover_right (by linarith) ha) (recover_right (by linarith) hc)

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1
