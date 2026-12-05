import OMAStatements.S_mo_190946

open OMA.S_mo_190946

namespace TCB190

noncomputable section

def trap (a b lo hi : ℝ) : Polygon := [(a, lo), (b, hi), (-b, hi), (-a, lo)]

lemma area3 (p q r : Point) : area [p, q, r] = (cross p q + cross q r + cross r p) / 2 := by
  simp [area, vertex, Finset.sum_range_succ]

lemma area4 (p q r s : Point) :
    area [p, q, r, s] = (cross p q + cross q r + cross r s + cross s p) / 2 := by
  simp [area, vertex, Finset.sum_range_succ]

lemma area5 (p q r s t : Point) :
    area [p, q, r, s, t] = (cross p q + cross q r + cross r s + cross s t + cross t p) / 2 := by
  simp [area, vertex, Finset.sum_range_succ]

lemma area2 (p q : Point) : area [p, q] = 0 := by
  simp [area, vertex, Finset.sum_range_succ, cross]
  ring

lemma area_trap (a b lo hi : ℝ) : area (trap a b lo hi) = (a + b) * (hi - lo) := by
  rw [show trap a b lo hi = [(a, lo), (b, hi), (-b, hi), (-a, lo)] from rfl, area4]
  simp only [cross]
  ring

section
variable {a b lo hi c x y : ℝ}

lemma edge0 (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) :
    edge (trap a b lo hi) 0 = c := by
  show Real.sqrt ((b - a) ^ 2 + (hi - lo) ^ 2) = c
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hc]
  linear_combination hc2

lemma edge1 (hb : 0 < b) : edge (trap a b lo hi) 1 = 2 * b := by
  show Real.sqrt ((-b - b) ^ 2 + (hi - hi) ^ 2) = 2 * b
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
  ring

lemma edge2 (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) :
    edge (trap a b lo hi) 2 = c := by
  show Real.sqrt ((-a - -b) ^ 2 + (lo - hi) ^ 2) = c
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hc]
  linear_combination hc2

lemma edge3 (ha : 0 < a) : edge (trap a b lo hi) 3 = 2 * a := by
  have h4 : vertex (trap a b lo hi) (3 + 1) = (a, lo) := by simp [vertex, trap]
  have h3 : vertex (trap a b lo hi) 3 = (-a, lo) := rfl
  rw [edge, h4, h3]
  show Real.sqrt ((a - -a) ^ 2 + (lo - lo) ^ 2) = 2 * a
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
  ring

lemma perim (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) :
    perimeter (trap a b lo hi) = 2 * c + 2 * b + 2 * a := by
  rw [perimeter, show (trap a b lo hi).length = 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, edge0 hc hc2, edge1 hb, edge2 hc hc2,
    edge3 ha]
  ring

lemma arc0 (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2)
    (x : ℝ) : arclength (trap a b lo hi) (0, x) = x * c := by
  simp only [arclength, Finset.sum_range_zero, edge0 hc hc2]
  ring

lemma arc1 (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2)
    (x : ℝ) : arclength (trap a b lo hi) (1, x) = c + x * (2 * b) := by
  simp only [arclength, Finset.sum_range_succ, Finset.sum_range_zero, edge0 hc hc2, edge1 hb]
  ring

lemma arc2 (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2)
    (x : ℝ) : arclength (trap a b lo hi) (2, x) = c + 2 * b + x * c := by
  simp only [arclength, Finset.sum_range_succ, Finset.sum_range_zero, edge0 hc hc2, edge1 hb,
    edge2 hc hc2]
  ring

lemma arc3 (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2)
    (x : ℝ) : arclength (trap a b lo hi) (3, x) = c + 2 * b + c + x * (2 * a) := by
  simp only [arclength, Finset.sum_range_succ, Finset.sum_range_zero, edge0 hc hc2, edge1 hb,
    edge2 hc hc2, edge3 ha]
  ring

lemma piece02 (hy : y ≠ 0) : piece (trap a b lo hi) (0, x) (2, y) =
    [interpolate (a, lo) (b, hi) x, (b, hi), (-b, hi), interpolate (-b, hi) (-a, lo) y] := by
  simp [piece, endpoint, vertex, trap, hy, List.range_succ]

lemma A02 (hy : y ≠ 0) : area (piece (trap a b lo hi) (0, x) (2, y)) =
    (hi - lo) * (b * (1 - x + y) + (a - b) * (1 - x) * y) := by
  rw [piece02 hy, area4]
  simp only [cross, interpolate]
  ring

lemma A20 : area (piece (trap a b lo hi) (2, x) (0, y)) =
    (hi - lo) * (a + b) - (hi - lo) * (b * (x + 1 - y) + (a - b) * x * (1 - y)) := by
  by_cases hy : y = 0
  · subst hy
    have e : piece (trap a b lo hi) (2, x) (0, 0) =
        [interpolate (-b, hi) (-a, lo) x, (-a, lo), interpolate (a, lo) (b, hi) 0] := by
      simp [piece, endpoint, vertex, trap, List.range_succ]
    rw [e, area3]
    simp only [cross, interpolate]
    ring
  · have e : piece (trap a b lo hi) (2, x) (0, y) =
        [interpolate (-b, hi) (-a, lo) x, (-a, lo), (a, lo), interpolate (a, lo) (b, hi) y] := by
      simp [piece, endpoint, vertex, trap, hy, List.range_succ]
    rw [e, area4]
    simp only [cross, interpolate]
    ring

lemma A13 (hy : y ≠ 0) : area (piece (trap a b lo hi) (1, x) (3, y)) =
    (hi - lo) * (b - b * x + a * y) := by
  have e : piece (trap a b lo hi) (1, x) (3, y) =
      [interpolate (b, hi) (-b, hi) x, (-b, hi), (-a, lo), interpolate (-a, lo) (a, lo) y] := by
    simp [piece, endpoint, vertex, trap, hy, List.range_succ]
  rw [e, area4]
  simp only [cross, interpolate]
  ring

lemma A31 : area (piece (trap a b lo hi) (3, x) (1, y)) = (hi - lo) * (a - a * x + b * y) := by
  by_cases hy : y = 0
  · subst hy
    have e : piece (trap a b lo hi) (3, x) (1, 0) =
        [interpolate (-a, lo) (a, lo) x, (a, lo), interpolate (b, hi) (-b, hi) 0] := by
      simp [piece, endpoint, vertex, trap, List.range_succ]
    rw [e, area3]
    simp only [cross, interpolate]
    ring
  · have e : piece (trap a b lo hi) (3, x) (1, y) =
        [interpolate (-a, lo) (a, lo) x, (a, lo), (b, hi), interpolate (b, hi) (-b, hi) y] := by
      simp [piece, endpoint, vertex, trap, hy, List.range_succ]
    rw [e, area4]
    simp only [cross, interpolate]
    ring

lemma A30 (hy : y ≠ 0) : area (piece (trap a b lo hi) (3, x) (0, y)) =
    (hi - lo) * a * y * (1 - x) := by
  have e : piece (trap a b lo hi) (3, x) (0, y) =
      [interpolate (-a, lo) (a, lo) x, (a, lo), interpolate (a, lo) (b, hi) y] := by
    simp [piece, endpoint, vertex, trap, hy, List.range_succ]
  rw [e, area3]
  simp only [cross, interpolate]
  ring

lemma A03 : area (piece (trap a b lo hi) (0, x) (3, y)) =
    (hi - lo) * (a + b) - (hi - lo) * a * x * (1 - y) := by
  by_cases hy : y = 0
  · subst hy
    have e : piece (trap a b lo hi) (0, x) (3, 0) =
        [interpolate (a, lo) (b, hi) x, (b, hi), (-b, hi), interpolate (-a, lo) (a, lo) 0] := by
      simp [piece, endpoint, vertex, trap, List.range_succ]
    rw [e, area4]
    simp only [cross, interpolate]
    ring
  · have e : piece (trap a b lo hi) (0, x) (3, y) =
        [interpolate (a, lo) (b, hi) x, (b, hi), (-b, hi), (-a, lo),
          interpolate (-a, lo) (a, lo) y] := by
      simp [piece, endpoint, vertex, trap, hy, List.range_succ]
    rw [e, area5]
    simp only [cross, interpolate]
    ring

lemma A23 (hy : y ≠ 0) : area (piece (trap a b lo hi) (2, x) (3, y)) =
    (hi - lo) * a * y * (1 - x) := by
  have e : piece (trap a b lo hi) (2, x) (3, y) =
      [interpolate (-b, hi) (-a, lo) x, (-a, lo), interpolate (-a, lo) (a, lo) y] := by
    simp [piece, endpoint, vertex, trap, hy, List.range_succ]
  rw [e, area3]
  simp only [cross, interpolate]
  ring

lemma A32 : area (piece (trap a b lo hi) (3, x) (2, y)) =
    (hi - lo) * (a + b) - (hi - lo) * a * x * (1 - y) := by
  by_cases hy : y = 0
  · subst hy
    have e : piece (trap a b lo hi) (3, x) (2, 0) =
        [interpolate (-a, lo) (a, lo) x, (a, lo), (b, hi), interpolate (-b, hi) (-a, lo) 0] := by
      simp [piece, endpoint, vertex, trap, List.range_succ]
    rw [e, area4]
    simp only [cross, interpolate]
    ring
  · have e : piece (trap a b lo hi) (3, x) (2, y) =
        [interpolate (-a, lo) (a, lo) x, (a, lo), (b, hi), (-b, hi),
          interpolate (-b, hi) (-a, lo) y] := by
      simp [piece, endpoint, vertex, trap, hy, List.range_succ]
    rw [e, area5]
    simp only [cross, interpolate]
    ring

lemma Asame (i : ℕ) (hi4 : i < 4) : area (piece (trap a b lo hi) (i, x) (i, y)) = 0 := by
  interval_cases i <;> simp [piece, trap, area2]

lemma F1 (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) {t : ℝ} (ht : 2 * c * t = c + (a - b)) :
    (hi - lo) * (a + b) / 2 < (hi - lo) * t * (2 * b + (a - b) * t) := by
  have hH : 0 < hi - lo := by linarith
  have ha' : a = b + c * (2 * t - 1) := by linarith
  have k1 : 0 < 2 * t - 1 := by nlinarith
  have k2 : 0 < b + c * t ^ 2 - c / 2 := by nlinarith [mul_nonneg hc.le (sq_nonneg (t - 1 / 2))]
  have key : (hi - lo) * t * (2 * b + (a - b) * t) - (hi - lo) * (a + b) / 2 =
      (hi - lo) * (2 * t - 1) * (b + c * t ^ 2 - c / 2) := by
    rw [ha']; ring
  nlinarith [mul_pos hH (mul_pos k1 k2)]

lemma F2 (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) {t : ℝ} (ht : 2 * c * t = c + (a - b)) :
    (hi - lo) * (c * b + a * (a - b)) < c * ((hi - lo) * t * (2 * b + (a - b) * t)) := by
  have hH : 0 < hi - lo := by linarith
  have hδ : 0 < a - b := by linarith
  have hδc : a - b < c := by nlinarith [mul_pos hH hH]
  have ha' : a = b + c * (2 * t - 1) := by linarith
  have k1 : 0 < 2 * t - 1 := by nlinarith
  have k3 : t < 1 := by nlinarith
  have key : c * ((hi - lo) * t * (2 * b + (a - b) * t)) - (hi - lo) * (c * b + a * (a - b)) =
      (hi - lo) * c ^ 2 * (2 * t - 1) * (1 - t) ^ 2 := by
    rw [ha']; ring
  nlinarith [mul_pos (mul_pos (mul_pos hH (pow_pos hc 2)) k1) (pow_pos (sub_pos.2 k3) 2)]

abbrev Cap (a b lo hi t : ℝ) : Polygon := trap (b + (a - b) * t) b (hi - (hi - lo) * t) hi
abbrev Ast (a b lo hi t : ℝ) : ℝ := (hi - lo) * t * (2 * b + (a - b) * t)

lemma c02 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (ht : 2 * c * t = c + (a - b)) (hx0 : 0 ≤ x) (hy1 : y < 1)
    (hD : c * y - c * x = a - b) :
    area (piece (trap a b lo hi) (0, x) (2, y)) < Ast a b lo hi t ∨
      piece (trap a b lo hi) (0, x) (2, y) = Cap a b lo hi t := by
  have hδ : 0 < a - b := by linarith
  have hH : 0 < hi - lo := by linarith
  have cx0 : 0 ≤ c * x := mul_nonneg hc.le hx0
  by_cases hy : y = 0
  · exfalso; subst hy; linarith
  have h0 : c * (2 * t - (1 - x + y)) = 0 := by linarith
  have htxy : t = (1 - x + y) / 2 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  subst htxy
  rw [A02 hy]
  by_cases hxy : 1 - x - y = 0
  · right
    have hy' : y = 1 - x := by linarith
    subst hy'
    rw [piece02 hy]
    have e1 : interpolate (a, lo) (b, hi) x =
        (b + (a - b) * ((1 - x + (1 - x)) / 2), hi - (hi - lo) * ((1 - x + (1 - x)) / 2)) := by
      simp only [interpolate, Prod.mk.injEq]; constructor <;> ring
    have e2 : interpolate (-b, hi) (-a, lo) (1 - x) =
        (-(b + (a - b) * ((1 - x + (1 - x)) / 2)), hi - (hi - lo) * ((1 - x + (1 - x)) / 2)) := by
      simp only [interpolate, Prod.mk.injEq]; constructor <;> ring
    rw [e1, e2]; rfl
  · left
    have hsq : 0 < (1 - x - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hxy))
    have := mul_pos (mul_pos hH hδ) hsq
    simp only [Ast]
    linarith

lemma c20 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) (ht : 2 * c * t = c + (a - b)) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hD : c * x - c * y = a - b) :
    area (piece (trap a b lo hi) (2, x) (0, y)) < Ast a b lo hi t := by
  have hδ : 0 < a - b := by linarith
  have hH : 0 < hi - lo := by linarith
  have h0 : c * (2 * t - (1 + x - y)) = 0 := by linarith
  have htxy : t = (1 + x - y) / 2 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  subst htxy
  rw [A20]
  have hxy : 0 ≤ x - y := by
    by_contra hn
    push Not at hn
    have := mul_neg_of_pos_of_neg hc hn
    linarith
  have k1 : c * (x - y) ≤ (a + b) * (x - y) := mul_le_mul_of_nonneg_right hwide hxy
  have k2 : 0 ≤ (a - b) * (y * (1 - x)) := mul_nonneg hδ.le (mul_nonneg hy0 (by linarith))
  have k3 : 0 < (a - b) * ((1 + x - y) / 2) ^ 2 := mul_pos hδ (pow_pos (by linarith) 2)
  have hin : 0 < (a + b) * (x - y) - (a - b) + (a - b) * (y * (1 - x)) +
      (a - b) * ((1 + x - y) / 2) ^ 2 := by linarith
  have := mul_pos hH hin
  simp only [Ast]
  linarith

lemma c13 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) (ht : 2 * c * t = c + (a - b)) (hy : y ≠ 0)
    (hD : 2 * a * y - 2 * b * x = a - b) :
    area (piece (trap a b lo hi) (1, x) (3, y)) < Ast a b lo hi t := by
  rw [A13 hy]
  have e : (hi - lo) * (b - b * x + a * y) = (hi - lo) * (a + b) / 2 := by
    linear_combination ((hi - lo) / 2) * hD
  rw [e]; exact F1 hb hab hh hc hwide ht

lemma c31 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) (ht : 2 * c * t = c + (a - b))
    (hD : 2 * a * x - 2 * b * y = a - b) :
    area (piece (trap a b lo hi) (3, x) (1, y)) < Ast a b lo hi t := by
  rw [A31]
  have e : (hi - lo) * (a - a * x + b * y) = (hi - lo) * (a + b) / 2 := by
    linear_combination (-(hi - lo) / 2) * hD
  rw [e]; exact F1 hb hab hh hc hwide ht

lemma c30 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) (ht : 2 * c * t = c + (a - b)) (hy1 : y < 1) (hy : y ≠ 0)
    (hD : c * y - 2 * a * x = c + b - a) :
    area (piece (trap a b lo hi) (3, x) (0, y)) < Ast a b lo hi t := by
  rw [A30 hy]
  have hF1 := F1 hb hab hh hc hwide ht
  have cy1 : c * y < c := mul_lt_of_lt_one_right hc hy1
  have e : (hi - lo) * (a + b) / 2 - (hi - lo) * a * y * (1 - x) =
      ((hi - lo) / 2) * (1 - y) * (a + b - c * y) := by
    linear_combination (-(hi - lo) / 2 * y) * hD
  have : 0 ≤ ((hi - lo) / 2) * (1 - y) * (a + b - c * y) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)); linarith
  simp only [Ast]
  linarith

lemma c23 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hwide : c ≤ a + b) (ht : 2 * c * t = c + (a - b)) (hx0 : 0 ≤ x) (hy : y ≠ 0)
    (hD : 2 * a * y - c * x = a + b) :
    area (piece (trap a b lo hi) (2, x) (3, y)) < Ast a b lo hi t := by
  rw [A23 hy]
  have hF1 := F1 hb hab hh hc hwide ht
  have cx0 : 0 ≤ c * x := mul_nonneg hc.le hx0
  have e : (hi - lo) * (a + b) / 2 - (hi - lo) * a * y * (1 - x) =
      ((hi - lo) / 2) * x * (a + b - c + c * x) := by
    linear_combination (-(hi - lo) / 2 * (1 - x)) * hD
  have : 0 ≤ ((hi - lo) / 2) * x * (a + b - c + c * x) := by
    apply mul_nonneg (mul_nonneg (by linarith) hx0); linarith
  simp only [Ast]
  linarith

lemma c03 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) (hwide : c ≤ a + b)
    (ht : 2 * c * t = c + (a - b)) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hD : c * x - 2 * a * y = c + b - a) :
    area (piece (trap a b lo hi) (0, x) (3, y)) < Ast a b lo hi t := by
  rw [A03]
  have hF2 := F2 hb hab hh hc hc2 ht
  have ha : 0 < a := by linarith
  have cx1 : c * x < c := mul_lt_of_lt_one_right hc hx1
  have ay0 : 0 ≤ a * y := mul_nonneg ha.le hy0
  have e : c * ((hi - lo) * a * x * (1 - y)) - (hi - lo) * a * (c - (a - b)) =
      ((hi - lo) / 2) * (c * x - c + (a - b)) * (2 * a - c * x) := by
    linear_combination ((hi - lo) * c * x / 2) * hD
  have k : 0 ≤ ((hi - lo) / 2) * (c * x - c + (a - b)) * (2 * a - c * x) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)); linarith
  have : c * ((hi - lo) * (a + b) - (hi - lo) * a * x * (1 - y)) <
      c * ((hi - lo) * t * (2 * b + (a - b) * t)) := by linarith
  exact lt_of_mul_lt_mul_left this hc.le

lemma c32 {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) (hwide : c ≤ a + b)
    (ht : 2 * c * t = c + (a - b)) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hD : 2 * a * x - c * y = a + b) :
    area (piece (trap a b lo hi) (3, x) (2, y)) < Ast a b lo hi t := by
  rw [A32]
  have hF2 := F2 hb hab hh hc hc2 ht
  have ha : 0 < a := by linarith
  have ax1 : a * x < a := mul_lt_of_lt_one_right ha hx1
  have cy0 : 0 ≤ c * y := mul_nonneg hc.le hy0
  have e : c * ((hi - lo) * a * x * (1 - y)) - (hi - lo) * a * (c - (a - b)) =
      ((hi - lo) / 2) * ((a - b) - c * y) * (2 * a - c + c * y) := by
    linear_combination ((hi - lo) * c * (1 - y) / 2) * hD
  have k : 0 ≤ ((hi - lo) / 2) * ((a - b) - c * y) * (2 * a - c + c * y) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)); linarith
  have : c * ((hi - lo) * (a + b) - (hi - lo) * a * x * (1 - y)) <
      c * ((hi - lo) * t * (2 * b + (a - b) * t)) := by linarith
  exact lt_of_mul_lt_mul_left this hc.le

theorem classify {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) (hwide : c ≤ a + b)
    (ht : 2 * c * t = c + (a - b)) (R : Polygon) (hR : Step (trap a b lo hi) R) :
    area R < Ast a b lo hi t ∨ R = Cap a b lo hi t := by
  obtain ⟨⟨i, x⟩, ⟨j, y⟩, ⟨⟨hi4, hx0, hx1⟩, ⟨hj4, hy0, hy1⟩, habs⟩, rfl⟩ := hR
  change i < 4 at hi4
  change j < 4 at hj4
  dsimp only at hx0 hx1 hy0 hy1
  have ha : 0 < a := by linarith
  have hH : 0 < hi - lo := by linarith
  have hδc : a - b < c := by nlinarith [mul_pos hH hH]
  have hA : 0 < Ast a b lo hi t := by
    have := F1 hb hab hh hc hwide ht
    have := mul_pos hH (show (0:ℝ) < a + b by linarith)
    simp only [Ast]
    linarith
  rw [perim hb ha hc hc2] at habs
  have hP : (0:ℝ) ≤ (2 * c + 2 * b + 2 * a) / 2 := by linarith
  have cx1 : c * x < c := mul_lt_of_lt_one_right hc hx1
  have cx0 : 0 ≤ c * x := mul_nonneg hc.le hx0
  have cy1 : c * y < c := mul_lt_of_lt_one_right hc hy1
  have cy0 : 0 ≤ c * y := mul_nonneg hc.le hy0
  have bx1 : b * x < b := mul_lt_of_lt_one_right hb hx1
  have bx0 : 0 ≤ b * x := mul_nonneg hb.le hx0
  have by1 : b * y < b := mul_lt_of_lt_one_right hb hy1
  have by0 : 0 ≤ b * y := mul_nonneg hb.le hy0
  have ax1 : a * x < a := mul_lt_of_lt_one_right ha hx1
  have ax0 : 0 ≤ a * x := mul_nonneg ha.le hx0
  have ay1 : a * y < a := mul_lt_of_lt_one_right ha hy1
  have ay0 : 0 ≤ a * y := mul_nonneg ha.le hy0
  interval_cases i <;> interval_cases j
  -- (0,0)
  · left; rw [Asame 0 (by norm_num)]; exact hA
  -- (0,1)
  · exfalso
    rw [arc1 hb ha hc hc2, arc0 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD <;> linarith
  -- (0,2)
  · rw [arc2 hb ha hc hc2, arc0 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exact c02 hb hab hh hc ht hx0 hy1 (by linarith)
    · exfalso; linarith
  -- (0,3)
  · rw [arc3 hb ha hc hc2, arc0 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exact Or.inl (c03 hb hab hh hc hc2 hwide ht hx1 hy0 (by linarith))
    · exfalso; linarith
  -- (1,0)
  · exfalso
    rw [arc0 hb ha hc hc2, arc1 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD <;> linarith
  -- (1,1)
  · left; rw [Asame 1 (by norm_num)]; exact hA
  -- (1,2)
  · exfalso
    rw [arc2 hb ha hc hc2, arc1 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD <;> linarith
  -- (1,3)
  · rw [arc3 hb ha hc hc2, arc1 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · by_cases hy : y = 0
      · exfalso; subst hy; linarith
      · exact Or.inl (c13 hb hab hh hc hwide ht hy (by linarith))
    · exfalso; linarith
  -- (2,0)
  · rw [arc0 hb ha hc hc2, arc2 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exfalso; linarith
    · exact Or.inl (c20 hb hab hh hc hwide ht hx1 hy0 (by linarith))
  -- (2,1)
  · exfalso
    rw [arc1 hb ha hc hc2, arc2 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD <;> linarith
  -- (2,2)
  · left; rw [Asame 2 (by norm_num)]; exact hA
  -- (2,3)
  · rw [arc3 hb ha hc hc2, arc2 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · by_cases hy : y = 0
      · exfalso; subst hy; linarith
      · exact Or.inl (c23 hb hab hh hc hwide ht hx0 hy (by linarith))
    · exfalso; linarith
  -- (3,0)
  · rw [arc0 hb ha hc hc2, arc3 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exfalso; linarith
    · by_cases hy : y = 0
      · exfalso; subst hy; linarith
      · exact Or.inl (c30 hb hab hh hc hwide ht hy1 hy (by linarith))
  -- (3,1)
  · rw [arc1 hb ha hc hc2, arc3 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exfalso; linarith
    · exact Or.inl (c31 hb hab hh hc hwide ht (by linarith))
  -- (3,2)
  · rw [arc2 hb ha hc hc2, arc3 hb ha hc hc2] at habs
    rcases (abs_eq hP).1 habs with hD | hD
    · exfalso; linarith
    · exact Or.inl (c32 hb hab hh hc hc2 hwide ht hx1 hy0 (by linarith))
  -- (3,3)
  · left; rw [Asame 3 (by norm_num)]; exact hA

lemma step_cap {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) (ht : 2 * c * t = c + (a - b)) :
    Step (trap a b lo hi) (trap (b + (a - b) * t) b (hi - (hi - lo) * t) hi) := by
  have ha : 0 < a := by linarith
  have hH : 0 < hi - lo := by linarith
  have hδc : a - b < c := by nlinarith [mul_pos hH hH]
  have t0 : 0 < t := by nlinarith
  have t1 : t < 1 := by nlinarith
  refine ⟨(0, 1 - t), (2, t), ⟨⟨by show (0:ℕ) < 4; norm_num, by dsimp only; linarith,
    by dsimp only; linarith⟩, ⟨by show (2:ℕ) < 4; norm_num, by dsimp only; linarith,
    by dsimp only; linarith⟩, ?_⟩, ?_⟩
  · rw [arc2 hb ha hc hc2, arc0 hb ha hc hc2, perim hb ha hc hc2]
    rw [abs_of_pos (by nlinarith)]
    linarith
  · rw [piece02 (ne_of_gt t0)]
    have e1 : interpolate (a, lo) (b, hi) (1 - t) = (b + (a - b) * t, hi - (hi - lo) * t) := by
      simp only [interpolate, Prod.mk.injEq]; constructor <;> ring
    have e2 : interpolate (-b, hi) (-a, lo) t = (-(b + (a - b) * t), hi - (hi - lo) * t) := by
      simp only [interpolate, Prod.mk.injEq]; constructor <;> ring
    rw [e1, e2]; rfl

theorem trap_greedy {t : ℝ} (hb : 0 < b) (hab : b < a) (hh : lo < hi) (hc : 0 < c)
    (hc2 : c ^ 2 = (a - b) ^ 2 + (hi - lo) ^ 2) (hwide : c ≤ a + b)
    (ht : 2 * c * t = c + (a - b)) :
    GreedyStep (trap a b lo hi) (trap (b + (a - b) * t) b (hi - (hi - lo) * t) hi) ∧
      ∀ D, GreedyStep (trap a b lo hi) D → D = trap (b + (a - b) * t) b (hi - (hi - lo) * t) hi := by
  have hS := step_cap hb hab hh hc hc2 ht
  have hAr : area (trap (b + (a - b) * t) b (hi - (hi - lo) * t) hi) = Ast a b lo hi t := by
    rw [area_trap]; simp only [Ast]; ring
  refine ⟨⟨hS, fun R hR => ?_⟩, fun D hD => ?_⟩
  · rcases classify hb hab hh hc hc2 hwide ht R hR with h | h
    · rw [hAr]; exact h.le
    · rw [h]
  · rcases classify hb hab hh hc hc2 hwide ht D hD.1 with h | h
    · have := hD.2 _ hS
      rw [hAr] at this
      linarith
    · exact h

end

def Q0 : Polygon := [(-400, 0), (441, 0), (400, 840)]

def R0 : Polygon := piece Q0 (0, 9 / 58) (1, 49 / 58)

lemma convexP : ConvexPolygon (trap 441 400 0 840) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [trap]
  · rw [area_trap]; norm_num
  · intro i j k hij hjk hk
    change k < 4 at hk
    interval_cases k <;> interval_cases j <;> interval_cases i <;>
      norm_num [orient, cross, vertex, trap]

lemma stepPQ : Step (trap 441 400 0 840) Q0 := by
  have hb : (0:ℝ) < 400 := by norm_num
  have ha : (0:ℝ) < 441 := by norm_num
  have hc : (0:ℝ) < 841 := by norm_num
  have hc2 : (841:ℝ) ^ 2 = (441 - 400) ^ 2 + (840 - 0) ^ 2 := by norm_num
  refine ⟨(3, 41 / 882), (1, 0), ⟨⟨by show (3:ℕ) < 4; norm_num, by norm_num, by norm_num⟩,
    ⟨by show (1:ℕ) < 4; norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · rw [arc1 hb ha hc hc2, arc3 hb ha hc hc2, perim hb ha hc hc2]
    norm_num
  · norm_num [Q0, piece, endpoint, vertex, trap, List.range_succ, interpolate]

lemma qe0 : edge Q0 0 = 841 := by
  show Real.sqrt ((441 - -400) ^ 2 + (0 - 0) ^ 2) = 841
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

lemma qe1 : edge Q0 1 = 841 := by
  show Real.sqrt ((400 - 441) ^ 2 + (840 - 0) ^ 2) = 841
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

lemma qe2 : edge Q0 2 = 1160 := by
  have h3 : vertex Q0 (2 + 1) = (-400, 0) := by simp [vertex, Q0]
  have h2 : vertex Q0 2 = (400, 840) := rfl
  rw [edge, h3, h2]
  show Real.sqrt ((-400 - 400) ^ 2 + (0 - 840) ^ 2) = 1160
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

lemma stepQR : Step Q0 R0 := by
  refine ⟨(0, 9 / 58), (1, 49 / 58), ⟨⟨by show (0:ℕ) < 3; norm_num, by norm_num, by norm_num⟩,
    ⟨by show (1:ℕ) < 3; norm_num, by norm_num, by norm_num⟩, ?_⟩, rfl⟩
  have hl : Q0.length = 3 := rfl
  simp only [arclength, perimeter, hl, Finset.sum_range_succ, Finset.sum_range_zero, qe0, qe1,
    qe2]
  norm_num

lemma area_R0 : area R0 = 252105 := by
  have e : R0 = [interpolate (-400, 0) (441, 0) (9 / 58), (441, 0),
      interpolate (441, 0) (400, 840) (49 / 58)] := by
    norm_num [R0, piece, endpoint, vertex, Q0, List.range_succ]
  rw [e, area3]
  simp only [cross, interpolate]
  norm_num

end

end TCB190

theorem OMA.solution : type_of% @OMA.S_mo_190946.main := by
  have hP := TCB190.trap_greedy (a := 441) (b := 400) (lo := 0) (hi := 840) (c := 841)
    (t := 441 / 841) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hG := TCB190.trap_greedy (a := 400 + (441 - 400) * (441 / 841)) (b := 400)
    (lo := 840 - (840 - 0) * (441 / 841)) (hi := 840) (c := 441) (t := 441 / 841)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨TCB190.trap 441 400 0 840, TCB190.Q0, TCB190.R0, TCB190.convexP, TCB190.stepPQ,
    TCB190.stepQR, ⟨_, _, hP.1, hG.1⟩, ?_⟩
  intro G H hG1 hH1
  have e1 := hP.2 G hG1
  subst e1
  have e2 := hG.2 H hH1
  subst e2
  rw [TCB190.area_R0, TCB190.area_trap]
  norm_num
