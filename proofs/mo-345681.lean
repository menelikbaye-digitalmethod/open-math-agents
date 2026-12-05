import OMAStatements.S_mo_345681
import Mathlib

-- Disproof: the unit square lies in T = (0,0), (2,0), (0,2) with half its area, and every
-- triangle containing the square has area at least 2, so T is minimal while 1 < 2 pi / (3 sqrt 3).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_345681
open OMA.S_mo_345681

lemma low (p q r s nA nB nC : ℝ)
    (hB1 : 0 ≤ nB) (hB2 : 0 ≤ nB + p) (hB3 : 0 ≤ nB + q) (hB4 : 0 ≤ nB + p + q)
    (hC1 : 0 ≤ nC) (hC2 : 0 ≤ nC + r) (hC3 : 0 ≤ nC + s) (hC4 : 0 ≤ nC + r + s)
    (hA1 : 0 ≤ nA) (hA2 : 0 ≤ nA - (p + r)) (hA3 : 0 ≤ nA - (q + s))
    (hA4 : 0 ≤ nA - (p + r) - (q + s)) (hsum : nA + nB + nC = p * s - q * r) :
    (|p| + |r| + |p + r|) + (|q| + |s| + |q + s|) ≤ 2 * (p * s - q * r) := by
  have eB : |p| - p + (|q| - q) ≤ 2 * nB := by
    rcases abs_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases q with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  have eC : |r| - r + (|s| - s) ≤ 2 * nC := by
    rcases abs_cases r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  have eA : |p + r| + (p + r) + (|q + s| + (q + s)) ≤ 2 * nA := by
    rcases abs_cases (p + r) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (q + s) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  linarith

lemma aux (a1 b1 a2 b2 V : ℝ) (h1 : 2 * |b1| ≤ V) (h2 : 2 * |b2| ≤ V) :
    2 * (a1 * b1 - a2 * b2) ≤ (|a1| + |a2|) * V := by
  have e1 : a1 * b1 ≤ |a1| * |b1| := by rw [← abs_mul]; exact le_abs_self _
  have e2 : -(a2 * b2) ≤ |a2| * |b2| := by rw [← abs_mul]; exact neg_le_abs _
  have f1 : |a1| * (2 * |b1|) ≤ |a1| * V := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have f2 : |a2| * (2 * |b2|) ≤ |a2| * V := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  nlinarith

lemma three (x y : ℝ) : 2 * |x| ≤ |x| + |y| + |x + y| ∧ 2 * |y| ≤ |x| + |y| + |x + y| ∧
    2 * |x + y| ≤ |x| + |y| + |x + y| := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (x + y) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

lemma box (p q r s : ℝ) :
    4 * (p * s - q * r) ≤ (|p| + |r| + |p + r|) * (|q| + |s| + |q + s|) := by
  obtain ⟨hq, hs, hqs⟩ := three q s
  set V := |q| + |s| + |q + s|
  have B1 := aux p s r q V hs hq
  have B2 := aux p (q + s) (p + r) q V hqs hq
  have B3 := aux (p + r) s r (q + s) V hs hqs
  rcases abs_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases r with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (p + r) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    simp only [h1, h3, h5] at B1 B2 B3 ⊢ <;> nlinarith

lemma core (p q r s nA nB nC : ℝ)
    (hB1 : 0 ≤ nB) (hB2 : 0 ≤ nB + p) (hB3 : 0 ≤ nB + q) (hB4 : 0 ≤ nB + p + q)
    (hC1 : 0 ≤ nC) (hC2 : 0 ≤ nC + r) (hC3 : 0 ≤ nC + s) (hC4 : 0 ≤ nC + r + s)
    (hA1 : 0 ≤ nA) (hA2 : 0 ≤ nA - (p + r)) (hA3 : 0 ≤ nA - (q + s))
    (hA4 : 0 ≤ nA - (p + r) - (q + s)) (hsum : nA + nB + nC = p * s - q * r)
    (hD : 0 < p * s - q * r) : 4 ≤ p * s - q * r := by
  have h1 := low p q r s nA nB nC hB1 hB2 hB3 hB4 hC1 hC2 hC3 hC4 hA1 hA2 hA3 hA4 hsum
  have h2 := box p q r s
  set U := |p| + |r| + |p + r|
  set V := |q| + |s| + |q + s|
  set D := p * s - q * r
  have hU : 0 ≤ U := by positivity
  have hV : 0 ≤ V := by positivity
  have h3 : 0 ≤ (2 * D - (U + V)) * (2 * D + (U + V)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (U - V)]

lemma bary (a b c : ℝ × ℝ) (x0 y0 u v w : ℝ) (hs : u + v + w = 1)
    (hx : x0 = u * a.1 + v * b.1 + w * c.1) (hy : y0 = u * a.2 + v * b.2 + w * c.2) :
    (b.1 - x0) * (c.2 - y0) - (c.1 - x0) * (b.2 - y0) =
        u * ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) ∧
      (c.1 - x0) * (a.2 - y0) - (a.1 - x0) * (c.2 - y0) =
        v * ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) ∧
      (a.1 - x0) * (b.2 - y0) - (b.1 - x0) * (a.2 - y0) =
        w * ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) := by
  have hw : w = 1 - u - v := by linarith
  subst hx hy hw
  refine ⟨by ring, by ring, by ring⟩

lemma coords {a b c x : ℝ × ℝ} (h : x ∈ tri a b c) : ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    u + v + w = 1 ∧ x.1 = u * a.1 + v * b.1 + w * c.1 ∧ x.2 = u * a.2 + v * b.2 + w * c.2 := by
  obtain ⟨u, v, w, hu, hv, hw, hs, he⟩ := h
  refine ⟨u, v, w, hu, hv, hw, hs, ?_, ?_⟩
  · rw [he]; simp [smul_eq_mul]
  · rw [he]; simp [smul_eq_mul]

lemma tri_swap {a b c x : ℝ × ℝ} (h : x ∈ tri a b c) : x ∈ tri a c b := by
  obtain ⟨u, v, w, hu, hv, hw, hs, he⟩ := h
  exact ⟨u, w, v, hu, hw, hv, by linarith, by rw [he]; abel⟩

lemma pos_case (a b c : ℝ × ℝ) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ tri a b c)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ tri a b c) (h01 : ((0 : ℝ), (1 : ℝ)) ∈ tri a b c)
    (h11 : ((1 : ℝ), (1 : ℝ)) ∈ tri a b c)
    (hD : 0 < (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) :
    4 ≤ (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2) := by
  set D := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2) with hDdef
  obtain ⟨u1, v1, w1, hu1, hv1, hw1, hs1, hx1, hy1⟩ := coords h00
  obtain ⟨u2, v2, w2, hu2, hv2, hw2, hs2, hx2, hy2⟩ := coords h10
  obtain ⟨u3, v3, w3, hu3, hv3, hw3, hs3, hx3, hy3⟩ := coords h01
  obtain ⟨u4, v4, w4, hu4, hv4, hw4, hs4, hx4, hy4⟩ := coords h11
  obtain ⟨eA1, eB1, eC1⟩ := bary a b c _ _ u1 v1 w1 hs1 hx1 hy1
  obtain ⟨eA2, eB2, eC2⟩ := bary a b c _ _ u2 v2 w2 hs2 hx2 hy2
  obtain ⟨eA3, eB3, eC3⟩ := bary a b c _ _ u3 v3 w3 hs3 hx3 hy3
  obtain ⟨eA4, eB4, eC4⟩ := bary a b c _ _ u4 v4 w4 hs4 hx4 hy4
  simp only at eA1 eB1 eC1 eA2 eB2 eC2 eA3 eB3 eC3 eA4 eB4 eC4
  have k1 := mul_nonneg hu1 hD.le
  have k2 := mul_nonneg hv1 hD.le
  have k3 := mul_nonneg hw1 hD.le
  have k4 := mul_nonneg hu2 hD.le
  have k5 := mul_nonneg hv2 hD.le
  have k6 := mul_nonneg hw2 hD.le
  have k7 := mul_nonneg hu3 hD.le
  have k8 := mul_nonneg hv3 hD.le
  have k9 := mul_nonneg hw3 hD.le
  have k10 := mul_nonneg hu4 hD.le
  have k11 := mul_nonneg hv4 hD.le
  have k12 := mul_nonneg hw4 hD.le
  have key := core (c.2 - a.2) (a.1 - c.1) (a.2 - b.2) (b.1 - a.1)
    (b.1 * c.2 - c.1 * b.2) (c.1 * a.2 - a.1 * c.2) (a.1 * b.2 - b.1 * a.2)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by ring) (by rw [hDdef] at hD; linarith)
  linarith

lemma area_ge (a b c : ℝ × ℝ) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ tri a b c)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ tri a b c) (h01 : ((0 : ℝ), (1 : ℝ)) ∈ tri a b c)
    (h11 : ((1 : ℝ), (1 : ℝ)) ∈ tri a b c) : 2 ≤ triArea a b c := by
  unfold triArea
  rcases lt_trichotomy ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) 0 with hn | hz | hp
  · have hp' : 0 < (c.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (c.2 - a.2) := by linarith
    have := pos_case a c b (tri_swap h00) (tri_swap h10) (tri_swap h01) (tri_swap h11) hp'
    rw [abs_of_neg hn]; linarith
  · exfalso
    obtain ⟨u1, v1, w1, hu1, hv1, hw1, hs1, hx1, hy1⟩ := coords h00
    obtain ⟨u2, v2, w2, hu2, hv2, hw2, hs2, hx2, hy2⟩ := coords h10
    obtain ⟨u3, v3, w3, hu3, hv3, hw3, hs3, hx3, hy3⟩ := coords h01
    obtain ⟨eA1, eB1, eC1⟩ := bary a b c _ _ u1 v1 w1 hs1 hx1 hy1
    obtain ⟨eA2, eB2, eC2⟩ := bary a b c _ _ u2 v2 w2 hs2 hx2 hy2
    obtain ⟨eA3, eB3, eC3⟩ := bary a b c _ _ u3 v3 w3 hs3 hx3 hy3
    rw [hz, mul_zero] at eA1 eB1 eC1 eA2 eB2 eC2 eA3 eB3 eC3
    simp only at eA1 eB1 eC1 eA2 eB2 eC2 eA3 eB3 eC3 hx1 hx2
    have hb : b.1 = a.1 := by linarith
    have hc : c.1 = a.1 := by linarith
    rw [hb, hc] at hx1 hx2
    have e1 : (u1 + v1 + w1) * a.1 = 0 := by linarith
    have e2 : (u2 + v2 + w2) * a.1 = 1 := by linarith
    rw [hs1, one_mul] at e1
    rw [hs2, one_mul] at e2
    linarith
  · have := pos_case a b c h00 h10 h01 h11 hp
    rw [abs_of_pos hp]; linarith

theorem solution : ¬ (∀ a b c : ℝ × ℝ, 0 < triArea a b c →
    ∀ C : Set (ℝ × ℝ), Convex ℝ C → IsCompact C → (interior C).Nonempty →
      IsMinTriangle C a b c →
      Real.pi / (3 * Real.sqrt 3) * triArea a b c ≤ (MeasureTheory.volume C).toReal) := by
  intro h
  have hT : triArea (0, 0) (2, 0) (0, 2) = 2 := by
    unfold triArea; norm_num
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ tri (0, 0) (2, 0) (0, 2) := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    refine ⟨1 - x / 2 - y / 2, x / 2, y / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
    ext <;> simp
  have hmin : IsMinTriangle (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (0, 0) (2, 0) (0, 2) := by
    refine ⟨hsub, fun a' b' c' hc => ?_⟩
    rw [hT]
    apply area_ge
    · exact hc ⟨⟨le_refl _, zero_le_one⟩, ⟨le_refl _, zero_le_one⟩⟩
    · exact hc ⟨⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩
    · exact hc ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩⟩
    · exact hc ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩⟩
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hcpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hint : (interior (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).Nonempty := by
    refine ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), ?_⟩
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hvol : (MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).toReal = 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    norm_num
  have key := h (0, 0) (2, 0) (0, 2) (by rw [hT]; norm_num) _ hconv hcpt hint hmin
  rw [hT, hvol] at key
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi := Real.pi_gt_three
  rw [div_mul_eq_mul_div, div_le_one (by positivity)] at key
  nlinarith

end OMA.P_mo_345681

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345681.main) := OMA.P_mo_345681.solution
