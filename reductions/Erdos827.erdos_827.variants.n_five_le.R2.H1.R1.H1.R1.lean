import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1
-- Credit: DavidZag
-- Reused code: reflected_dist and chord_sum follow OMA.FanCycleH2 / n_five_le.R1.H3.R1.

/-! Cross-ratio hyperbola bounds for saturated four-sets and reduction of H1

For an equal-radius four-set `Q ⊆ X` (`Q.card = 4`, all triangles of circumradius `r`) and any
pair `P = {x, y} ⊆ X \ Q`, we analyze Type-2 equalities `OnCircleOfRadius {qᵢ, x, y} c ∧
OnCircleOfRadius {qⱼ, x, y} c`:

1. `type2_hyperbola`: Using `chord_sum` (`o₁ + o₂ = x + y`), `OnCircleOfRadius {p, x, y} c` and
   `OnCircleOfRadius {q, x, y} c` force the complex products `(x - p)(x - q)` and `(y - p)(y - q)`
   to be linearly dependent, placing `x` and `y` on a common rectangular hyperbola.
2. `no_three_equal_outer`: Three points of `Q` cannot share the same circumradius with `{x, y}`.
3. `eq_radius_four_no_parallelogram`: No two disjoint pairs of `Q` have equal sum (`p + q ≠ p' + q'`).
4. `two_hyperbolas_le_four` and `double_type2_le_147`: Any two rectangular hyperbolas with distinct
   centers `(p + q) / 2 ≠ (p' + q') / 2` intersect in at most 4 points of `X` (`≤ 3` besides `x`),
   so at most `3 * 49 = 147` pairs in `G` exhibit two disjoint Type-2 equalities. Hence at least
   `249` outside pairs in `G` avoid double Type-2 equalities.
5. Combining with the convex hull bound (`H1`), the excess bound (`H2`), and the bounded-excess
   closure (`H3`) reduces `R2.H1.R1.H1` to the high-excess case `31969 ≤ EX` (`H4`) equipped with
   these proved `Q`-geometry invariants. -/

namespace OMA.CircumradiusHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      have H := congrArg (fun z : ℝ² => z 0) h
      have K := congrArg (fun z : ℝ² => z 0) k
      have H1 := congrArg (fun z : ℝ² => z 1) h
      have K1 := congrArg (fun z : ℝ² => z 1) k
      change p 0 + q 0 - a 0 = a 0 at H
      change p 0 + q 0 - b 0 = b 0 at K
      change p 1 + q 1 - a 1 = a 1 at H1
      change p 1 + q 1 - b 1 = b 1 at K1
      exact ext2 (by linarith) (by linarith)
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma four_mem_ne_centers {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {p q x y o₁ o₂ : ℝ²} (c : ℝ)
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : ∀ z ∈ ({p, x, y} : Finset ℝ²), dist z o₁ = c)
    (h2 : ∀ z ∈ ({q, x, y} : Finset ℝ²), dist z o₂ = c) : o₁ ≠ o₂ := by
  intro e
  subst e
  apply hNF (↑({p, q, x, y} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc4]
  · refine ⟨o₁, c, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)

lemma quadCollinear_self (p q x : ℝ²) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) -
    ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
      ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) = 0 := by
  ring

lemma quad_nz {p q x : ℝ²} (hxp : x ≠ p) (hxq : x ≠ q) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) ^ 2 +
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) ^ 2 ≠ 0 := by
  have id_eq : ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) ^ 2 +
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) ^ 2 =
      ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * ((x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2) := by
    ring
  rw [id_eq]
  exact mul_ne_zero (ne_sq_sum_ne_zero hxp) (ne_sq_sum_ne_zero hxq)

lemma quad_expand (A B p0 p1 q0 q1 y0 y1 : ℝ) :
    A * ((y0 - p0) * (y1 - q1) + (y1 - p1) * (y0 - q0)) -
      B * ((y0 - p0) * (y0 - q0) - (y1 - p1) * (y1 - q1)) =
    B * (y1 ^ 2 - y0 ^ 2) + 2 * A * y0 * y1 +
    (B * (p0 + q0) - A * (p1 + q1)) * y0 + (-B * (p1 + q1) - A * (p0 + q0)) * y1 +
    (A * (p0 * q1 + p1 * q0) - B * (p0 * q0 - p1 * q1)) := by
  ring

theorem type2_hyperbola {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p q x y : ℝ²} {c : ℝ}
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : OnCircleOfRadius {p, x, y} c) (h2 : OnCircleOfRadius {q, x, y} c) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
      ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
    ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
      ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0 := by
  obtain ⟨o₁, ho₁⟩ := h1
  obtain ⟨o₂, ho₂⟩ := h2
  have xny : x ≠ y := by
    intro e; subst e
    have le3 : ({p, q, x} : Finset ℝ²).card ≤ 3 := card_le_three
    have eq3 : ({p, q, x, x} : Finset ℝ²) = {p, q, x} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [eq3] at hc4; omega
  have ne12 : o₁ ≠ o₂ := four_mem_ne_centers gp.2 c hp hq hx hy hc4 ho₁ ho₂
  have hsum : o₁ + o₂ = x + y :=
    chord_sum ne12 xny
      ((dist_comm o₁ x).trans (ho₁ x (by simp))) ((dist_comm o₁ y).trans (ho₁ y (by simp)))
      ((dist_comm o₂ x).trans (ho₂ x (by simp))) ((dist_comm o₂ y).trans (ho₂ y (by simp)))
  have ho2_eq : o₂ = x + y - o₁ := by
    rw [eq_sub_iff_add_eq, add_comm o₂ o₁, hsum]
  have e_px : dist p o₁ ^ 2 = dist x o₁ ^ 2 := by rw [ho₁ p (by simp), ho₁ x (by simp)]
  have e_py : dist p o₁ ^ 2 = dist y o₁ ^ 2 := by rw [ho₁ p (by simp), ho₁ y (by simp)]
  have e_qx : dist q o₂ ^ 2 = dist p o₁ ^ 2 := by rw [ho₂ q (by simp), ho₁ p (by simp)]
  rw [dist_sq, dist_sq] at e_px e_py e_qx
  have o20 : o₂ 0 = x 0 + y 0 - o₁ 0 := congrArg (fun z : ℝ² => z 0) ho2_eq
  have o21 : o₂ 1 = x 1 + y 1 - o₁ 1 := congrArg (fun z : ℝ² => z 1) ho2_eq
  rw [o20, o21] at e_qx
  set dx := x 0 - p 0
  set ax := x 1 - p 1
  set dy := y 0 - p 0
  set ay := y 1 - p 1
  set dq := q 0 - p 0
  set aq := q 1 - p 1
  set u0 := o₁ 0 - p 0
  set u1 := o₁ 1 - p 1
  have E1 : 2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2) = 0 := by
    have hdiff : (p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2 - ((x 0 - o₁ 0) ^ 2 + (x 1 - o₁ 1) ^ 2) =
        2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2) := by
      dsimp [dx, ax, u0, u1]; ring
    linarith
  have E2 : 2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2) = 0 := by
    have hdiff : (p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2 - ((y 0 - o₁ 0) ^ 2 + (y 1 - o₁ 1) ^ 2) =
        2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2) := by
      dsimp [dy, ay, u0, u1]; ring
    linarith
  have E3 : (dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
      2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay)) = 0 := by
    have hdiff : (q 0 - (x 0 + y 0 - o₁ 0)) ^ 2 + (q 1 - (x 1 + y 1 - o₁ 1)) ^ 2 -
        ((p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2) =
        (dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
        2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay)) := by
      dsimp [dx, ax, dy, ay, dq, aq, u0, u1]; ring
    linarith
  have id2 : 2 * (((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
        ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
        ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1))) =
      2 * (dx * ay - ax * dy) *
        ((dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
          2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay))) -
      2 * (dq - dx - dy) * (ay * (2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2)) -
        ax * (2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2))) -
      2 * (aq - ax - ay) * (dx * (2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2)) -
        dy * (2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2))) := by
    dsimp [dx, ax, dy, ay, dq, aq, u0, u1]
    ring
  have hcr2 : 2 * (((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
        ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
        ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1))) = 0 := by
    rw [id2, E1, E2, E3]
    ring
  linarith

theorem no_three_equal_outer {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {q₀ q₁ q₂ x y : ℝ²} {c : ℝ}
    (hq0 : q₀ ∈ X) (hq1 : q₁ ∈ X) (hq2 : q₂ ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h12 : q₁ ≠ q₂)
    (hx0 : x ≠ q₀) (hx1 : x ≠ q₁) (hx2 : x ≠ q₂)
    (hy0 : y ≠ q₀) (hy1 : y ≠ q₁) (hy2 : y ≠ q₂) (hxy : x ≠ y)
    (c0 : OnCircleOfRadius {q₀, x, y} c)
    (c1 : OnCircleOfRadius {q₁, x, y} c)
    (c2 : OnCircleOfRadius {q₂, x, y} c) : False := by
  obtain ⟨o₀, ho₀⟩ := c0
  obtain ⟨o₁, ho₁⟩ := c1
  obtain ⟨o₂, ho₂⟩ := c2
  have card4 (p q : ℝ²) (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) :
      ({p, q, x, y} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [hpq, hpx, hpy]),
      card_insert_of_notMem (by simp [hqx, hqy]), card_pair hxy]
  have n01 : o₀ ≠ o₁ := four_mem_ne_centers hNF c hq0 hq1 hx hy
    (card4 q₀ q₁ h01 hx0.symm hy0.symm hx1.symm hy1.symm) ho₀ ho₁
  have n12 : o₁ ≠ o₂ := four_mem_ne_centers hNF c hq1 hq2 hx hy
    (card4 q₁ q₂ h12 hx1.symm hy1.symm hx2.symm hy2.symm) ho₁ ho₂
  have n02 : o₀ ≠ o₂ := four_mem_ne_centers hNF c hq0 hq2 hx hy
    (card4 q₀ q₂ h02 hx0.symm hy0.symm hx2.symm hy2.symm) ho₀ ho₂
  have s01 : o₀ + o₁ = x + y :=
    chord_sum n01 hxy
      ((dist_comm o₀ x).trans (ho₀ x (by simp))) ((dist_comm o₀ y).trans (ho₀ y (by simp)))
      ((dist_comm o₁ x).trans (ho₁ x (by simp))) ((dist_comm o₁ y).trans (ho₁ y (by simp)))
  have s12 : o₁ + o₂ = x + y :=
    chord_sum n12 hxy
      ((dist_comm o₁ x).trans (ho₁ x (by simp))) ((dist_comm o₁ y).trans (ho₁ y (by simp)))
      ((dist_comm o₂ x).trans (ho₂ x (by simp))) ((dist_comm o₂ y).trans (ho₂ y (by simp)))
  apply n02
  exact add_right_cancel (s01.trans (s12.symm.trans (add_comm o₁ o₂)))

theorem eq_radius_four_no_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {q₀ q₁ q₂ q₃ : ℝ²} {r : ℝ}
    (h0 : q₀ ∈ X) (h1 : q₁ ∈ X) (h2 : q₂ ∈ X) (h3 : q₃ ∈ X)
    (hc4 : ({q₀, q₁, q₂, q₃} : Finset ℝ²).card = 4)
    (c012 : OnCircleOfRadius {q₀, q₁, q₂} r)
    (c013 : OnCircleOfRadius {q₀, q₁, q₃} r)
    (c023 : OnCircleOfRadius {q₀, q₂, q₃} r) :
    q₀ + q₁ ≠ q₂ + q₃ := by
  have k3 (u v w : ℝ²) : ({u, v, w} : Finset ℝ²).card ≤ 3 := card_le_three
  have ne01 : q₀ ≠ q₁ := by
    intro e; subst e
    rw [insert_eq_of_mem (by simp)] at hc4; have := k3 q₀ q₂ q₃; omega
  have ne02 : q₀ ≠ q₂ := by
    intro e; subst e
    rw [insert_eq_of_mem (by simp)] at hc4; have := k3 q₁ q₀ q₃; omega
  have ne03 : q₀ ≠ q₃ := by
    intro e; subst e
    rw [insert_eq_of_mem (by simp)] at hc4; have := k3 q₁ q₂ q₀; omega
  have ne12 : q₁ ≠ q₂ := by
    intro e; subst e
    rw [insert_comm q₀ q₁, insert_eq_of_mem (by simp)] at hc4; have := k3 q₀ q₁ q₃; omega
  have ne13 : q₁ ≠ q₃ := by
    intro e; subst e
    rw [insert_comm q₀ q₁, insert_eq_of_mem (by simp)] at hc4; have := k3 q₀ q₂ q₁; omega
  have ne23 : q₂ ≠ q₃ := by
    intro e; subst e
    have ee : ({q₀, q₁, q₂, q₂} : Finset ℝ²) = {q₀, q₁, q₂} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [ee] at hc4; have := k3 q₀ q₁ q₂; omega
  obtain ⟨o₁, ho₁⟩ := c012
  obtain ⟨o₂, ho₂⟩ := c013
  obtain ⟨o₃, ho₃⟩ := c023
  have n12 : o₁ ≠ o₂ := by
    refine four_mem_ne_centers hNF r h2 h3 h0 h1 ?_ (fun z hz => ?_) (fun z hz => ?_)
    · rw [card_insert_of_notMem (by simp [ne23, ne02.symm, ne12.symm]),
        card_insert_of_notMem (by simp [ne03.symm, ne13.symm]), card_pair ne01]
    · apply ho₁; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    · apply ho₂; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine four_mem_ne_centers hNF r h1 h3 h0 h2 ?_ (fun z hz => ?_) (fun z hz => ?_)
    · rw [card_insert_of_notMem (by simp [ne13, ne01.symm, ne12]),
        card_insert_of_notMem (by simp [ne03.symm, ne23.symm]), card_pair ne02]
    · apply ho₁; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    · apply ho₃; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have n23 : o₂ ≠ o₃ := by
    refine four_mem_ne_centers hNF r h1 h2 h0 h3 ?_ (fun z hz => ?_) (fun z hz => ?_)
    · rw [card_insert_of_notMem (by simp [ne12, ne01.symm, ne13]),
        card_insert_of_notMem (by simp [ne02.symm, ne23]), card_pair ne03]
    · apply ho₂; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    · apply ho₃; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have s12 : o₁ + o₂ = q₀ + q₁ :=
    chord_sum n12 ne01
      ((dist_comm o₁ q₀).trans (ho₁ q₀ (by simp))) ((dist_comm o₁ q₁).trans (ho₁ q₁ (by simp)))
      ((dist_comm o₂ q₀).trans (ho₂ q₀ (by simp))) ((dist_comm o₂ q₁).trans (ho₂ q₁ (by simp)))
  have s13 : o₁ + o₃ = q₀ + q₂ :=
    chord_sum n13 ne02
      ((dist_comm o₁ q₀).trans (ho₁ q₀ (by simp))) ((dist_comm o₁ q₂).trans (ho₁ q₂ (by simp)))
      ((dist_comm o₃ q₀).trans (ho₃ q₀ (by simp))) ((dist_comm o₃ q₂).trans (ho₃ q₂ (by simp)))
  have s23 : o₂ + o₃ = q₀ + q₃ :=
    chord_sum n23 ne03
      ((dist_comm o₂ q₀).trans (ho₂ q₀ (by simp))) ((dist_comm o₂ q₃).trans (ho₂ q₃ (by simp)))
      ((dist_comm o₃ q₀).trans (ho₃ q₀ (by simp))) ((dist_comm o₃ q₃).trans (ho₃ q₃ (by simp)))
  intro hpar
  have h2o : (2 : ℝ) • o₂ = (2 : ℝ) • q₃ := by
    have : (o₁ + o₂) + (o₂ + o₃) - (o₁ + o₃) = (q₀ + q₁) + (q₀ + q₃) - (q₀ + q₂) := by
      rw [s12, s23, s13]
    have hl : (o₁ + o₂) + (o₂ + o₃) - (o₁ + o₃) = (2 : ℝ) • o₂ := by
      ext i; simp; ring
    have hr : (q₀ + q₁) + (q₀ + q₃) - (q₀ + q₂) = (2 : ℝ) • q₃ := by
      have hp0 : q₀ 0 + q₁ 0 = q₂ 0 + q₃ 0 := by simpa using congrArg (fun z : ℝ² => z 0) hpar
      have hp1 : q₀ 1 + q₁ 1 = q₂ 1 + q₃ 1 := by simpa using congrArg (fun z : ℝ² => z 1) hpar
      apply ext2 <;> simp <;> linarith [hp0, hp1]
    rw [hl, hr] at this
    exact this
  have ho2q3 : o₂ = q₃ := smul_right_injective ℝ² (by norm_num) h2o
  have hr0 : r = 0 := by
    have := ho₂ q₃ (by simp)
    rw [← ho2q3, dist_self] at this
    exact this.symm
  have hq0o1 : dist q₀ o₁ = 0 := by rw [ho₁ q₀ (by simp), hr0]
  have hq1o1 : dist q₁ o₁ = 0 := by rw [ho₁ q₁ (by simp), hr0]
  exact ne01 ((eq_of_dist_eq_zero hq0o1).trans (eq_of_dist_eq_zero hq1o1).symm)

lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring

private lemma prop_sq_norm1 (A₁ A₂ B₂ d0 d1 : ℝ) :
    (A₁ * (B₂ * d0 - A₂ * d1)) ^ 2 + (-A₁ * (B₂ * d1 + A₂ * d0)) ^ 2 =
    A₁ ^ 2 * (A₂ ^ 2 + B₂ ^ 2) * (d0 ^ 2 + d1 ^ 2) := by ring

private lemma prop_sq_norm2 (B₁ B₂ d0 d1 : ℝ) :
    (B₁ * B₂ * d0) ^ 2 + (-B₁ * B₂ * d1) ^ 2 =
    (B₁ * B₂) ^ 2 * (d0 ^ 2 + d1 ^ 2) := by ring

private lemma hyp_prop_lin1 (A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' y0 y1 : ℝ)
    (hprop : A₁ * B₂ - A₂ * B₁ = 0)
    (hy1 : B₁ * (y1 ^ 2 - y0 ^ 2) + 2 * A₁ * y0 * y1 + (B₁ * S0 - A₁ * S1) * y0 +
      (-B₁ * S1 - A₁ * S0) * y1 + (A₁ * M1 - B₁ * M0) = 0)
    (hy2 : B₂ * (y1 ^ 2 - y0 ^ 2) + 2 * A₂ * y0 * y1 + (B₂ * S0' - A₂ * S1') * y0 +
      (-B₂ * S1' - A₂ * S0') * y1 + (A₂ * M1' - B₂ * M0') = 0) :
    (A₁ * (B₂ * (S0 - S0') - A₂ * (S1 - S1'))) * y0 +
      (-A₁ * (B₂ * (S1 - S1') + A₂ * (S0 - S0'))) * y1 +
      (A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')) = 0 := by
  linear_combination A₂ * hy1 - A₁ * hy2 + (y1 ^ 2 - y0 ^ 2) * hprop + S0 * y0 * hprop - S1 * y1 * hprop

private lemma hyp_prop_lin2 (B₁ B₂ S0 S1 M0 M1 S0' S1' M0' M1' y0 y1 : ℝ)
    (hy1 : B₁ * (y1 ^ 2 - y0 ^ 2) + 2 * 0 * y0 * y1 + (B₁ * S0 - 0 * S1) * y0 +
      (-B₁ * S1 - 0 * S0) * y1 + (0 * M1 - B₁ * M0) = 0)
    (hy2 : B₂ * (y1 ^ 2 - y0 ^ 2) + 2 * 0 * y0 * y1 + (B₂ * S0' - 0 * S1') * y0 +
      (-B₂ * S1' - 0 * S0') * y1 + (0 * M1' - B₂ * M0') = 0) :
    (B₁ * B₂ * (S0 - S0')) * y0 + (-B₁ * B₂ * (S1 - S1')) * y1 +
      (B₂ * (-B₁ * M0) - B₁ * (-B₂ * M0')) = 0 := by
  linear_combination B₂ * hy1 - B₁ * hy2

private lemma hyp_nonprop_Q1 (A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' Δ y0 y1 : ℝ)
    (hΔ : Δ = A₁ * B₂ - A₂ * B₁) (hnd : Δ ≠ 0)
    (hy1 : B₁ * (y1 ^ 2 - y0 ^ 2) + 2 * A₁ * y0 * y1 + (B₁ * S0 - A₁ * S1) * y0 +
      (-B₁ * S1 - A₁ * S0) * y1 + (A₁ * M1 - B₁ * M0) = 0)
    (hy2 : B₂ * (y1 ^ 2 - y0 ^ 2) + 2 * A₂ * y0 * y1 + (B₂ * S0' - A₂ * S1') * y0 +
      (-B₂ * S1' - A₂ * S0') * y1 + (A₂ * M1' - B₂ * M0') = 0) :
    y1 ^ 2 - y0 ^ 2 +
      ((A₂ * (B₁ * S0 - A₁ * S1) - A₁ * (B₂ * S0' - A₂ * S1')) / (-Δ)) * y0 +
      ((A₂ * (-B₁ * S1 - A₁ * S0) - A₁ * (-B₂ * S1' - A₂ * S0')) / (-Δ)) * y1 +
      ((A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')) / (-Δ)) = 0 := by
  have hneg : -Δ ≠ 0 := neg_ne_zero.mpr hnd
  apply mul_left_cancel₀ hneg
  rw [mul_zero]
  have hgoal : -Δ * (y1 ^ 2 - y0 ^ 2 +
      ((A₂ * (B₁ * S0 - A₁ * S1) - A₁ * (B₂ * S0' - A₂ * S1')) / (-Δ)) * y0 +
      ((A₂ * (-B₁ * S1 - A₁ * S0) - A₁ * (-B₂ * S1' - A₂ * S0')) / (-Δ)) * y1 +
      ((A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')) / (-Δ))) =
      (-Δ) * (y1 ^ 2 - y0 ^ 2) +
      (A₂ * (B₁ * S0 - A₁ * S1) - A₁ * (B₂ * S0' - A₂ * S1')) * y0 +
      (A₂ * (-B₁ * S1 - A₁ * S0) - A₁ * (-B₂ * S1' - A₂ * S0')) * y1 +
      (A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')) := by
    field_simp [hneg]
    ring
  rw [hgoal, hΔ]
  linear_combination A₂ * hy1 - A₁ * hy2

private lemma hyp_nonprop_Q2 (A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' Δ y0 y1 : ℝ)
    (hΔ : Δ = A₁ * B₂ - A₂ * B₁) (hnd : Δ ≠ 0)
    (hy1 : B₁ * (y1 ^ 2 - y0 ^ 2) + 2 * A₁ * y0 * y1 + (B₁ * S0 - A₁ * S1) * y0 +
      (-B₁ * S1 - A₁ * S0) * y1 + (A₁ * M1 - B₁ * M0) = 0)
    (hy2 : B₂ * (y1 ^ 2 - y0 ^ 2) + 2 * A₂ * y0 * y1 + (B₂ * S0' - A₂ * S1') * y0 +
      (-B₂ * S1' - A₂ * S0') * y1 + (A₂ * M1' - B₂ * M0') = 0) :
    y0 * y1 +
      ((B₂ * (B₁ * S0 - A₁ * S1) - B₁ * (B₂ * S0' - A₂ * S1')) / (2 * Δ)) * y0 +
      ((B₂ * (-B₁ * S1 - A₁ * S0) - B₁ * (-B₂ * S1' - A₂ * S0')) / (2 * Δ)) * y1 +
      ((B₂ * (A₁ * M1 - B₁ * M0) - B₁ * (A₂ * M1' - B₂ * M0')) / (2 * Δ)) = 0 := by
  have h2d : 2 * Δ ≠ 0 := mul_ne_zero (by norm_num) hnd
  apply mul_left_cancel₀ h2d
  rw [mul_zero]
  have hgoal : (2 * Δ) * (y0 * y1 +
      ((B₂ * (B₁ * S0 - A₁ * S1) - B₁ * (B₂ * S0' - A₂ * S1')) / (2 * Δ)) * y0 +
      ((B₂ * (-B₁ * S1 - A₁ * S0) - B₁ * (-B₂ * S1' - A₂ * S0')) / (2 * Δ)) * y1 +
      ((B₂ * (A₁ * M1 - B₁ * M0) - B₁ * (A₂ * M1' - B₂ * M0')) / (2 * Δ))) =
      (2 * Δ) * (y0 * y1) +
      (B₂ * (B₁ * S0 - A₁ * S1) - B₁ * (B₂ * S0' - A₂ * S1')) * y0 +
      (B₂ * (-B₁ * S1 - A₁ * S0) - B₁ * (-B₂ * S1' - A₂ * S0')) * y1 +
      (B₂ * (A₁ * M1 - B₁ * M0) - B₁ * (A₂ * M1' - B₂ * M0')) := by
    field_simp [h2d]
  rw [hgoal, hΔ]
  linear_combination B₂ * hy1 - B₁ * hy2

private lemma hyp_deg_fac (c d e y0 y1 : ℝ) (h : c * d = e)
    (hq : y0 * y1 + c * y0 + d * y1 + e = 0) :
    (y0 + d) * (y1 + c) = 0 := by
  linear_combination hq + h

private lemma hyp_deg_nz (c d e y0 y1 : ℝ) (hnd : c * d ≠ e)
    (hq : y0 * y1 + c * y0 + d * y1 + e = 0) :
    y0 + d ≠ 0 := by
  intro h0
  exact hnd (by linear_combination -hq + (y1 + c) * h0)

private lemma hyp_deg_eq (c d e y01 y02 y11 y12 : ℝ) (heq : y01 = y02)
    (hnz : y01 + d ≠ 0)
    (hq1 : y01 * y11 + c * y01 + d * y11 + e = 0)
    (hq2 : y02 * y12 + c * y02 + d * y12 + e = 0) :
    y11 = y12 := by
  have hm : (y01 + d) * (y11 - y12) = 0 := by
    linear_combination hq1 - hq2 - (y12 + c) * heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hnz)

private lemma hyp_poly_elim (p q r c d e y0 y1 : ℝ)
    (hq1 : y1 ^ 2 - y0 ^ 2 + p * y0 + q * y1 + r = 0)
    (hq2 : y0 * y1 + c * y0 + d * y1 + e = 0) :
    -(y0) ^ 4 + (p - 2 * d) * (y0) ^ 3 +
      (c ^ 2 - d ^ 2 + 2 * p * d - q * c + r) * (y0) ^ 2 +
      (2 * c * e + p * d ^ 2 - q * (c * d + e) + 2 * r * d) * y0 +
      (e ^ 2 - q * e * d + r * d ^ 2) = 0 := by
  linear_combination (y0 + d) ^ 2 * hq1 + (-(y0 + d) * y1 + c * y0 + e - q * (y0 + d)) * hq2

theorem two_hyperbolas_le_four {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p q p' q' x : ℝ²} (hxp : x ≠ p) (hxq : x ≠ q) (hxp' : x ≠ p') (hxq' : x ≠ q')
    (hsum : p + q ≠ p' + q') :
    (X.filter (fun y =>
      (((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
        ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
        ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0) ∧
      (((x 0 - p' 0) * (x 0 - q' 0) - (x 1 - p' 1) * (x 1 - q' 1)) *
        ((y 0 - p' 0) * (y 1 - q' 1) + (y 1 - p' 1) * (y 0 - q' 0)) -
      ((x 0 - p' 0) * (x 1 - q' 1) + (x 1 - p' 1) * (x 0 - q' 0)) *
        ((y 0 - p' 0) * (y 0 - q' 0) - (y 1 - p' 1) * (y 1 - q' 1)) = 0))).card ≤ 4 := by
  set A₁ := (x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)
  set B₁ := (x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)
  set A₂ := (x 0 - p' 0) * (x 0 - q' 0) - (x 1 - p' 1) * (x 1 - q' 1)
  set B₂ := (x 0 - p' 0) * (x 1 - q' 1) + (x 1 - p' 1) * (x 0 - q' 0)
  have nz1 : A₁ ^ 2 + B₁ ^ 2 ≠ 0 := quad_nz hxp hxq
  have nz2 : A₂ ^ 2 + B₂ ^ 2 ≠ 0 := quad_nz hxp' hxq'
  have hS : (p 0 + q 0 - (p' 0 + q' 0)) ^ 2 + (p 1 + q 1 - (p' 1 + q' 1)) ^ 2 ≠ 0 := by
    apply sq_sum_ne_zero
    by_contra h
    push Not at h
    apply hsum
    exact ext2 (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
  set S0 := p 0 + q 0; set S1 := p 1 + q 1
  set M0 := p 0 * q 0 - p 1 * q 1; set M1 := p 0 * q 1 + p 1 * q 0
  set S0' := p' 0 + q' 0; set S1' := p' 1 + q' 1
  set M0' := p' 0 * q' 0 - p' 1 * q' 1; set M1' := p' 0 * q' 1 + p' 1 * q' 0
  by_cases hprop : A₁ * B₂ - A₂ * B₁ = 0
  · rcases ne_or_eq A₁ 0 with ha1 | ha1
    · let α := A₁ * (B₂ * (S0 - S0') - A₂ * (S1 - S1'))
      let β := -A₁ * (B₂ * (S1 - S1') + A₂ * (S0 - S0'))
      let γ := A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')
      have hnz : α ^ 2 + β ^ 2 ≠ 0 := by
        have id1 : α ^ 2 + β ^ 2 = A₁ ^ 2 * (A₂ ^ 2 + B₂ ^ 2) * ((S0 - S0') ^ 2 + (S1 - S1') ^ 2) :=
          prop_sq_norm1 A₁ A₂ B₂ (S0 - S0') (S1 - S1')
        rw [id1]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha1) nz2) hS
      have le2 : (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 :=
        collinear_le_two gp.1 hnz
      refine le_trans (card_le_card ?_) (le_trans le2 (by decide))
      intro y hy
      obtain ⟨hyX, hy1, hy2⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyX, ?_⟩
      change A₁ * _ - B₁ * _ = 0 at hy1
      change A₂ * _ - B₂ * _ = 0 at hy2
      rw [quad_expand A₁ B₁ (p 0) (p 1) (q 0) (q 1) (y 0) (y 1)] at hy1
      rw [quad_expand A₂ B₂ (p' 0) (p' 1) (q' 0) (q' 1) (y 0) (y 1)] at hy2
      exact hyp_prop_lin1 A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' (y 0) (y 1) hprop hy1 hy2
    · have hb1 : B₁ ≠ 0 := by intro hb1; rw [ha1, hb1] at nz1; simp at nz1
      have ha2 : A₂ = 0 := by
        rw [ha1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hprop
        exact hprop.resolve_right hb1
      have hb2 : B₂ ≠ 0 := by intro hb2; rw [ha2, hb2] at nz2; simp at nz2
      let α := B₁ * B₂ * (S0 - S0')
      let β := -B₁ * B₂ * (S1 - S1')
      let γ := B₂ * (-B₁ * M0) - B₁ * (-B₂ * M0')
      have hnz : α ^ 2 + β ^ 2 ≠ 0 := by
        have id1 : α ^ 2 + β ^ 2 = (B₁ * B₂) ^ 2 * ((S0 - S0') ^ 2 + (S1 - S1') ^ 2) :=
          prop_sq_norm2 B₁ B₂ (S0 - S0') (S1 - S1')
        rw [id1]
        exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hb1 hb2)) hS
      have le2 : (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 :=
        collinear_le_two gp.1 hnz
      refine le_trans (card_le_card ?_) (le_trans le2 (by decide))
      intro y hy
      obtain ⟨hyX, hy1, hy2⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyX, ?_⟩
      change A₁ * _ - B₁ * _ = 0 at hy1
      change A₂ * _ - B₂ * _ = 0 at hy2
      rw [quad_expand A₁ B₁ (p 0) (p 1) (q 0) (q 1) (y 0) (y 1), ha1] at hy1
      rw [quad_expand A₂ B₂ (p' 0) (p' 1) (q' 0) (q' 1) (y 0) (y 1), ha2] at hy2
      exact hyp_prop_lin2 B₁ B₂ S0 S1 M0 M1 S0' S1' M0' M1' (y 0) (y 1) hy1 hy2
  · set Δ := A₁ * B₂ - A₂ * B₁
    let p_c := (A₂ * (B₁ * S0 - A₁ * S1) - A₁ * (B₂ * S0' - A₂ * S1')) / (-Δ)
    let q_c := (A₂ * (-B₁ * S1 - A₁ * S0) - A₁ * (-B₂ * S1' - A₂ * S0')) / (-Δ)
    let r_c := (A₂ * (A₁ * M1 - B₁ * M0) - A₁ * (A₂ * M1' - B₂ * M0')) / (-Δ)
    let c_c := (B₂ * (B₁ * S0 - A₁ * S1) - B₁ * (B₂ * S0' - A₂ * S1')) / (2 * Δ)
    let d_c := (B₂ * (-B₁ * S1 - A₁ * S0) - B₁ * (-B₂ * S1' - A₂ * S0')) / (2 * Δ)
    let e_c := (B₂ * (A₁ * M1 - B₁ * M0) - B₁ * (A₂ * M1' - B₂ * M0')) / (2 * Δ)
    have hQ1 : ∀ {y : ℝ²},
        (A₁ * ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
          B₁ * ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0) →
        (A₂ * ((y 0 - p' 0) * (y 1 - q' 1) + (y 1 - p' 1) * (y 0 - q' 0)) -
          B₂ * ((y 0 - p' 0) * (y 0 - q' 0) - (y 1 - p' 1) * (y 1 - q' 1)) = 0) →
        y 1 ^ 2 - y 0 ^ 2 + p_c * y 0 + q_c * y 1 + r_c = 0 := by
      intro y hy1 hy2
      rw [quad_expand A₁ B₁ (p 0) (p 1) (q 0) (q 1) (y 0) (y 1)] at hy1
      rw [quad_expand A₂ B₂ (p' 0) (p' 1) (q' 0) (q' 1) (y 0) (y 1)] at hy2
      exact hyp_nonprop_Q1 A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' Δ (y 0) (y 1) rfl hprop hy1 hy2
    have hQ2 : ∀ {y : ℝ²},
        (A₁ * ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
          B₁ * ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0) →
        (A₂ * ((y 0 - p' 0) * (y 1 - q' 1) + (y 1 - p' 1) * (y 0 - q' 0)) -
          B₂ * ((y 0 - p' 0) * (y 0 - q' 0) - (y 1 - p' 1) * (y 1 - q' 1)) = 0) →
        y 0 * y 1 + c_c * y 0 + d_c * y 1 + e_c = 0 := by
      intro y hy1 hy2
      rw [quad_expand A₁ B₁ (p 0) (p 1) (q 0) (q 1) (y 0) (y 1)] at hy1
      rw [quad_expand A₂ B₂ (p' 0) (p' 1) (q' 0) (q' 1) (y 0) (y 1)] at hy2
      exact hyp_nonprop_Q2 A₁ B₁ A₂ B₂ S0 S1 M0 M1 S0' S1' M0' M1' Δ (y 0) (y 1) rfl hprop hy1 hy2
    by_cases hdeg : c_c * d_c = e_c
    · have sub_lines : X.filter (fun y =>
          (A₁ * ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
            B₁ * ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0) ∧
          (A₂ * ((y 0 - p' 0) * (y 1 - q' 1) + (y 1 - p' 1) * (y 0 - q' 0)) -
            B₂ * ((y 0 - p' 0) * (y 0 - q' 0) - (y 1 - p' 1) * (y 1 - q' 1)) = 0)) ⊆
          X.filter (fun z : ℝ² => 1 * z 0 + 0 * z 1 + d_c = 0) ∪
          X.filter (fun z : ℝ² => 0 * z 0 + 1 * z 1 + c_c = 0) := by
        intro y hy
        obtain ⟨hyX, hy1, hy2⟩ := mem_filter.mp hy
        have hfac := hyp_deg_fac c_c d_c e_c (y 0) (y 1) hdeg (hQ2 hy1 hy2)
        rcases mul_eq_zero.mp hfac with hu | hv
        · exact mem_union_left _ (mem_filter.mpr ⟨hyX, by simpa only [one_mul, zero_mul, add_zero] using hu⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hyX, by simpa only [one_mul, zero_mul, zero_add] using hv⟩)
      have l1 := collinear_le_two gp.1 (α := 1) (β := 0) (γ := d_c) (by norm_num)
      have l2 := collinear_le_two gp.1 (α := 0) (β := 1) (γ := c_c) (by norm_num)
      exact (card_le_card sub_lines).trans ((card_union_le _ _).trans (by omega))
    · let a₃ := p_c - 2 * d_c
      let a₂ := c_c ^ 2 - d_c ^ 2 + 2 * p_c * d_c - q_c * c_c + r_c
      let a₁ := 2 * c_c * e_c + p_c * d_c ^ 2 - q_c * (c_c * d_c + e_c) + 2 * r_c * d_c
      let a₀ := e_c ^ 2 - q_c * e_c * d_c + r_c * d_c ^ 2
      let R : Polynomial ℝ :=
        -Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
          Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
      have hRcoeff (n : ℕ) : R.coeff n =
          (if n = 4 then -1 else 0) + (if n = 3 then a₃ else 0) +
          (if n = 2 then a₂ else 0) + (if n = 1 then a₁ else 0) + (if n = 0 then a₀ else 0) := by
        dsimp [R]
        simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        split_ifs <;> simp
      have hRcoeff4 : R.coeff 4 = -1 := by rw [hRcoeff 4]; norm_num
      have hRne : R ≠ 0 := by
        intro h0
        have := congrArg (fun P : Polynomial ℝ => P.coeff 4) h0
        rw [hRcoeff4, Polynomial.coeff_zero] at this
        norm_num at this
      have hRdeg : R.natDegree ≤ 4 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [hRcoeff n]
        have n4 : n ≠ 4 := by omega
        have n3 : n ≠ 3 := by omega
        have n2 : n ≠ 2 := by omega
        have n1 : n ≠ 1 := by omega
        have n0 : n ≠ 0 := by omega
        simp [n4, n3, n2, n1, n0]
      have hroots : R.roots.toFinset.card ≤ 4 :=
        (Multiset.toFinset_card_le R.roots).trans ((Polynomial.card_roots' R).trans hRdeg)
      let F := X.filter (fun y =>
        (A₁ * ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
          B₁ * ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0) ∧
        (A₂ * ((y 0 - p' 0) * (y 1 - q' 1) + (y 1 - p' 1) * (y 0 - q' 0)) -
          B₂ * ((y 0 - p' 0) * (y 0 - q' 0) - (y 1 - p' 1) * (y 1 - q' 1)) = 0))
      have hinj : Set.InjOn (fun y : ℝ² => y 0) (F : Set ℝ²) := by
        intro y₁ hy₁ y₂ hy₂ heq0
        obtain ⟨-, h1a, h1b⟩ := mem_filter.mp (mem_coe.mp hy₁)
        obtain ⟨-, h2a, h2b⟩ := mem_filter.mp (mem_coe.mp hy₂)
        have q1 := hQ2 h1a h1b
        have q2 := hQ2 h2a h2b
        have hnz1 : y₁ 0 + d_c ≠ 0 := hyp_deg_nz c_c d_c e_c (y₁ 0) (y₁ 1) hdeg q1
        have hyeq1 : y₁ 1 = y₂ 1 := hyp_deg_eq c_c d_c e_c (y₁ 0) (y₂ 0) (y₁ 1) (y₂ 1) heq0 hnz1 q1 q2
        exact ext2 heq0 hyeq1
      have himg : F.image (fun y : ℝ² => y 0) ⊆ R.roots.toFinset := by
        intro u hu
        obtain ⟨y, hyF, rfl⟩ := mem_image.mp hu
        obtain ⟨-, hy1, hy2⟩ := mem_filter.mp hyF
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr ?_)
        have q1 := hQ1 hy1 hy2
        have q2 := hQ2 hy1 hy2
        change R.eval (y 0) = 0
        have heval : R.eval (y 0) = -(y 0) ^ 4 + a₃ * (y 0) ^ 3 + a₂ * (y 0) ^ 2 + a₁ * y 0 + a₀ := by
          dsimp [R]
          simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        rw [heval]
        exact hyp_poly_elim p_c q_c r_c c_c d_c e_c (y 0) (y 1) q1 q2
      exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans hroots)

lemma four_partition_cases {q₀ q₁ q₂ q₃ p q p' q' x y : ℝ²}
    (hp : p ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²)) (hq : q ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²))
    (hp' : p' ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²)) (hq' : q' ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²))
    (heq : ({p, q, p', q'} : Finset ℝ²) = {q₀, q₁, q₂, q₃})
    (hpq : p ≠ q) (hpq2 : p' ≠ q') (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q')
    (hc1 : ∃ c₁, OnCircleOfRadius {p, x, y} c₁ ∧ OnCircleOfRadius {q, x, y} c₁)
    (hc2 : ∃ c₂, OnCircleOfRadius {p', x, y} c₂ ∧ OnCircleOfRadius {q', x, y} c₂) :
    ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₁, x, y} c₁) ∧
      (∃ c₂, OnCircleOfRadius {q₂, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂)) ∨
    ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₂, x, y} c₁) ∧
      (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂)) ∨
    ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₃, x, y} c₁) ∧
      (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₂, x, y} c₂)) := by
  have swap2 : ∀ {u v : ℝ²},
      (∃ c₀, OnCircleOfRadius {u, x, y} c₀ ∧ OnCircleOfRadius {v, x, y} c₀) →
      (∃ c₀, OnCircleOfRadius {v, x, y} c₀ ∧ OnCircleOfRadius {u, x, y} c₀) := by
    rintro u v ⟨c₀, hu, hv⟩
    exact ⟨c₀, hv, hu⟩
  have wlog_first : ∀ {u v w z : ℝ²},
      u ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²) → v ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²) →
      w ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²) → z ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²) →
      u ≠ v → w ≠ z → u ≠ w → u ≠ z → v ≠ w → v ≠ z → u = q₀ →
      (∃ c₁, OnCircleOfRadius {u, x, y} c₁ ∧ OnCircleOfRadius {v, x, y} c₁) →
      (∃ c₂, OnCircleOfRadius {w, x, y} c₂ ∧ OnCircleOfRadius {z, x, y} c₂) →
      ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₁, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₂, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂)) ∨
      ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₂, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂)) ∨
      ((∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₃, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₂, x, y} c₂)) := by
    intro u v w z _ hv hw hz huv hwz huw huz hvw hvz hu_eq hc1' hc2'
    subst hu_eq
    simp only [mem_insert, mem_singleton] at hv hw hz
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · refine Or.inl ⟨hc1', ?_⟩
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd rfl huw
      · exact absurd rfl hvw
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact absurd rfl hvz
        · exact absurd rfl hwz
        · exact hc2'
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact absurd rfl hvz
        · exact swap2 hc2'
        · exact absurd rfl hwz
    · refine Or.inr (Or.inl ⟨hc1', ?_⟩)
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd rfl huw
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact absurd rfl hwz
        · exact absurd rfl hvz
        · exact hc2'
      · exact absurd rfl hvw
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact swap2 hc2'
        · exact absurd rfl hvz
        · exact absurd rfl hwz
    · refine Or.inr (Or.inr ⟨hc1', ?_⟩)
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd rfl huw
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact absurd rfl hwz
        · exact hc2'
        · exact absurd rfl hvz
      · rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl huz
        · exact swap2 hc2'
        · exact absurd rfl hwz
        · exact absurd rfl hvz
      · exact absurd rfl hvw
  have hq0m : q₀ ∈ ({p, q, p', q'} : Finset ℝ²) := by rw [heq]; simp
  simp only [mem_insert, mem_singleton] at hq0m
  rcases hq0m with rfl | rfl | rfl | rfl
  · exact wlog_first hp hq hp' hq' hpq hpq2 hpp' hpq' hqp' hqq' rfl hc1 hc2
  · exact wlog_first hq hp hp' hq' hpq.symm hpq2 hqp' hqq' hpp' hpq' rfl (swap2 hc1) hc2
  · exact wlog_first hp' hq' hp hq hpq2 hpq hpp'.symm hqp'.symm hpq'.symm hqq'.symm rfl hc2 hc1
  · exact wlog_first hq' hp' hp hq hpq2.symm hpq hpq'.symm hqq'.symm hpp'.symm hqp'.symm rfl (swap2 hc2) hc1

private lemma double_type2_split_le_49 {X Q : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (hQX : Q ⊆ X) (hQ4 : Q.card = 4)
    {r : ℝ} (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
    {a b c d : ℝ²} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (((X \ Q).powersetCard 2).filter (fun P =>
      ∃ x y, P = {x, y} ∧ x ≠ y ∧
      (∃ c₁, OnCircleOfRadius {a, x, y} c₁ ∧ OnCircleOfRadius {b, x, y} c₁) ∧
      (∃ c₂, OnCircleOfRadius {c, x, y} c₂ ∧ OnCircleOfRadius {d, x, y} c₂))).card ≤ 49 := by
  have hXdiff : (X \ Q).card = 33 := by rw [card_sdiff_of_subset hQX, hX, hQ4]
  have h4abcd : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  have mem3 : ∀ {u v w : ℝ²}, u ∈ Q → v ∈ Q → w ∈ Q → u ≠ v → u ≠ w → v ≠ w →
      OnCircleOfRadius {u, v, w} r := by
    intro u v w hu hv hw huv huw hvw
    apply hQr {u, v, w} (mem_powersetCard.mpr ⟨fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption,
      card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩⟩)
  have hsum : a + b ≠ c + d :=
    eq_radius_four_no_parallelogram gp.2 (hQX ha) (hQX hb) (hQX hc) (hQX hd) h4abcd
      (mem3 ha hb hc hab hac hbc) (mem3 ha hb hd hab had hbd) (mem3 ha hc hd hac had hcd)
  let E := ((X \ Q).powersetCard 2).filter (fun P =>
    ∃ x y, P = {x, y} ∧ x ≠ y ∧
    (∃ c₁, OnCircleOfRadius {a, x, y} c₁ ∧ OnCircleOfRadius {b, x, y} c₁) ∧
    (∃ c₂, OnCircleOfRadius {c, x, y} c₂ ∧ OnCircleOfRadius {d, x, y} c₂))
  let R_dir := ((X \ Q) ×ˢ (X \ Q)).filter (fun xy : ℝ² × ℝ² =>
    xy.1 ≠ xy.2 ∧
    (((xy.1 0 - a 0) * (xy.1 0 - b 0) - (xy.1 1 - a 1) * (xy.1 1 - b 1)) *
      ((xy.2 0 - a 0) * (xy.2 1 - b 1) + (xy.2 1 - a 1) * (xy.2 0 - b 0)) -
    ((xy.1 0 - a 0) * (xy.1 1 - b 1) + (xy.1 1 - a 1) * (xy.1 0 - b 0)) *
      ((xy.2 0 - a 0) * (xy.2 0 - b 0) - (xy.2 1 - a 1) * (xy.2 1 - b 1)) = 0) ∧
    (((xy.1 0 - c 0) * (xy.1 0 - d 0) - (xy.1 1 - c 1) * (xy.1 1 - d 1)) *
      ((xy.2 0 - c 0) * (xy.2 1 - d 1) + (xy.2 1 - c 1) * (xy.2 0 - d 0)) -
    ((xy.1 0 - c 0) * (xy.1 1 - d 1) + (xy.1 1 - c 1) * (xy.1 0 - d 0)) *
      ((xy.2 0 - c 0) * (xy.2 0 - d 0) - (xy.2 1 - c 1) * (xy.2 1 - d 1)) = 0))
  have hRbound : R_dir.card ≤ 99 := by
    rw [card_filter, sum_product]
    calc _ ≤ ∑ _x ∈ X \ Q, 3 := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hxX, hxQ⟩ := mem_sdiff.mp hx
          have hxa : x ≠ a := fun e => hxQ (e ▸ ha)
          have hxb : x ≠ b := fun e => hxQ (e ▸ hb)
          have hxc : x ≠ c := fun e => hxQ (e ▸ hc)
          have hxd : x ≠ d := fun e => hxQ (e ▸ hd)
          have h4 := two_hyperbolas_le_four gp hxa hxb hxc hxd hsum
          let F_x := (X \ Q).filter (fun y =>
            x ≠ y ∧
            (((x 0 - a 0) * (x 0 - b 0) - (x 1 - a 1) * (x 1 - b 1)) *
              ((y 0 - a 0) * (y 1 - b 1) + (y 1 - a 1) * (y 0 - b 0)) -
            ((x 0 - a 0) * (x 1 - b 1) + (x 1 - a 1) * (x 0 - b 0)) *
              ((y 0 - a 0) * (y 0 - b 0) - (y 1 - a 1) * (y 1 - b 1)) = 0) ∧
            (((x 0 - c 0) * (x 0 - d 0) - (x 1 - c 1) * (x 1 - d 1)) *
              ((y 0 - c 0) * (y 1 - d 1) + (y 1 - c 1) * (y 0 - d 0)) -
            ((x 0 - c 0) * (x 1 - d 1) + (x 1 - c 1) * (x 0 - d 0)) *
              ((y 0 - c 0) * (y 0 - d 0) - (y 1 - c 1) * (y 1 - d 1)) = 0))
          have hsub : insert x F_x ⊆ X.filter (fun y =>
              (((x 0 - a 0) * (x 0 - b 0) - (x 1 - a 1) * (x 1 - b 1)) *
                ((y 0 - a 0) * (y 1 - b 1) + (y 1 - a 1) * (y 0 - b 0)) -
              ((x 0 - a 0) * (x 1 - b 1) + (x 1 - a 1) * (x 0 - b 0)) *
                ((y 0 - a 0) * (y 0 - b 0) - (y 1 - a 1) * (y 1 - b 1)) = 0) ∧
              (((x 0 - c 0) * (x 0 - d 0) - (x 1 - c 1) * (x 1 - d 1)) *
                ((y 0 - c 0) * (y 1 - d 1) + (y 1 - c 1) * (y 0 - d 0)) -
              ((x 0 - c 0) * (x 1 - d 1) + (x 1 - c 1) * (x 0 - d 0)) *
                ((y 0 - c 0) * (y 0 - d 0) - (y 1 - c 1) * (y 1 - d 1)) = 0)) := by
            intro y hy
            rcases mem_insert.mp hy with hyx | hy
            · rw [hyx]; exact mem_filter.mpr ⟨hxX, quadCollinear_self a b x, quadCollinear_self c d x⟩
            · obtain ⟨hyS, -, hy1, hy2⟩ := mem_filter.mp hy
              exact mem_filter.mpr ⟨(mem_sdiff.mp hyS).1, hy1, hy2⟩
          have hx_not : x ∉ F_x := fun hmem => (mem_filter.mp hmem).2.1 rfl
          have le4 : (insert x F_x).card ≤ 4 := (card_le_card hsub).trans h4
          rw [card_insert_of_notMem hx_not] at le4
          have le3 : F_x.card ≤ 3 := by omega
          simpa only [F_x, card_filter] using le3
      _ = 99 := by rw [sum_const, hXdiff, smul_eq_mul]
  let pairFib := fun P : Finset ℝ² => (P ×ˢ P).filter (fun xy : ℝ² × ℝ² => xy.1 ≠ xy.2)
  have hdisj : (E : Set (Finset ℝ²)).PairwiseDisjoint pairFib := by
    intro P₁ hP₁ P₂ hP₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨h1p, h1ne⟩ := mem_filter.mp h1
    obtain ⟨h2p, h2ne⟩ := mem_filter.mp h2
    obtain ⟨h1x, h1y⟩ := mem_product.mp h1p
    obtain ⟨h2x, h2y⟩ := mem_product.mp h2p
    have c1 : P₁.card = 2 := (mem_powersetCard.mp (mem_filter.mp hP₁).1).2
    have c2 : P₂.card = 2 := (mem_powersetCard.mp (mem_filter.mp hP₂).1).2
    have sub1 : ({xy.1, xy.2} : Finset ℝ²) ⊆ P₁ := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact h1x
      · rw [mem_singleton.mp hz]; exact h1y
    have sub2 : ({xy.1, xy.2} : Finset ℝ²) ⊆ P₂ := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact h2x
      · rw [mem_singleton.mp hz]; exact h2y
    have eq1 : ({xy.1, xy.2} : Finset ℝ²) = P₁ :=
      eq_of_subset_of_card_le sub1 (by rw [card_pair h1ne, c1])
    have eq2 : ({xy.1, xy.2} : Finset ℝ²) = P₂ :=
      eq_of_subset_of_card_le sub2 (by rw [card_pair h2ne, c2])
    exact hne (eq1.symm.trans eq2)
  have hfib_sub : E.biUnion pairFib ⊆ R_dir := by
    intro xy hxy
    obtain ⟨P, hPE, hxyP⟩ := mem_biUnion.mp hxy
    obtain ⟨hPp, x, y, rfl, xne, ⟨c₁, hc1a, hc1b⟩, ⟨c₂, hc2c, hc2d⟩⟩ := mem_filter.mp hPE
    have hPsub := (mem_powersetCard.mp hPp).1
    obtain ⟨hxys, hne⟩ := mem_filter.mp hxyP
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxys
    have hxS : xy.1 ∈ X \ Q := hPsub hx1
    have hyS : xy.2 ∈ X \ Q := hPsub hx2
    have seteq : ({xy.1, xy.2} : Finset ℝ²) = {x, y} :=
      eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact hx1
        · rw [mem_singleton.mp hz]; exact hx2) (by rw [card_pair hne, card_pair xne])
    have hxX : xy.1 ∈ X := (mem_sdiff.mp hxS).1
    have hyX : xy.2 ∈ X := (mem_sdiff.mp hyS).1
    have hxQ : xy.1 ∉ Q := (mem_sdiff.mp hxS).2
    have hyQ : xy.2 ∉ Q := (mem_sdiff.mp hyS).2
    have circ_eq (u : ℝ²) (c₀ : ℝ) :
        OnCircleOfRadius {u, x, y} c₀ → OnCircleOfRadius {u, xy.1, xy.2} c₀ := by
      intro h
      have heq3 : ({u, xy.1, xy.2} : Finset ℝ²) = {u, x, y} := congrArg (insert u) seteq
      rwa [heq3]
    have card4 (u v : ℝ²) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
        ({u, v, xy.1, xy.2} : Finset ℝ²).card = 4 := by
      rw [card_insert_of_notMem (by simp [huv, show u ≠ xy.1 from fun e => hxQ (e ▸ hu),
          show u ≠ xy.2 from fun e => hyQ (e ▸ hu)]),
        card_insert_of_notMem (by simp [show v ≠ xy.1 from fun e => hxQ (e ▸ hv),
          show v ≠ xy.2 from fun e => hyQ (e ▸ hv)]),
        card_pair hne]
    have hyp1 := type2_hyperbola gp (hQX ha) (hQX hb) hxX hyX (card4 a b ha hb hab)
      (circ_eq a c₁ hc1a) (circ_eq b c₁ hc1b)
    have hyp2 := type2_hyperbola gp (hQX hc) (hQX hd) hxX hyX (card4 c d hc hd hcd)
      (circ_eq c c₂ hc2c) (circ_eq d c₂ hc2d)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hxS, hyS⟩, hne, hyp1, hyp2⟩
  have hfib_card : ∀ P ∈ E, (pairFib P).card = 2 := by
    intro P hPE
    obtain ⟨-, x, y, rfl, xne, -⟩ := mem_filter.mp hPE
    have hpeq : pairFib {x, y} = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [pairFib, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, huv⟩
        · exact absurd rfl huv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, xne⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, xne.symm⟩
    rw [hpeq, card_pair (fun e => xne (congrArg Prod.fst e))]
  have hsum_eq : ∑ P ∈ E, (pairFib P).card = 2 * E.card := by
    rw [sum_congr rfl hfib_card, sum_const, smul_eq_mul, mul_comm]
  have hle_R : (E.biUnion pairFib).card ≤ R_dir.card := card_le_card hfib_sub
  rw [card_biUnion hdisj, hsum_eq] at hle_R
  change E.card ≤ 49
  omega

theorem double_type2_le_147 {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) :
    (((X \ Q).powersetCard 2).filter (fun P =>
      ∃ p ∈ Q, ∃ q ∈ Q, ∃ p' ∈ Q, ∃ q' ∈ Q,
        ({p, q, p', q'} : Finset ℝ²) = Q ∧ p ≠ q ∧ p' ≠ q' ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {p, x, y} c₁ ∧ OnCircleOfRadius {q, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {p', x, y} c₂ ∧ OnCircleOfRadius {q', x, y} c₂))).card ≤ 147 := by
  obtain ⟨S4, hS4Q, hS4c⟩ := exists_subset_card_eq (by rw [hQ4] : 4 ≤ Q.card)
  have hS4eq : S4 = Q := eq_of_subset_of_card_le hS4Q (by rw [hQ4, hS4c])
  rcases card_eq_four.mp hS4c with ⟨q₀, q₁, q₂, q₃, n01, n02, n03, n12, n13, n23, rfl⟩
  have hQeq : Q = {q₀, q₁, q₂, q₃} := hS4eq.symm
  subst hQeq
  have b1 := double_type2_split_le_49 hX gp hQX hQ4 hQr (by simp) (by simp) (by simp) (by simp)
    n01 n02 n03 n12 n13 n23
  have b2 := double_type2_split_le_49 hX gp hQX hQ4 hQr (by simp) (by simp) (by simp) (by simp)
    n02 n01 n03 n12.symm n23 n13
  have b3 := double_type2_split_le_49 hX gp hQX hQ4 hQr (by simp) (by simp) (by simp) (by simp)
    n03 n01 n02 n13.symm n23.symm n12
  have hcover : (((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
      ∃ p ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²), ∃ q ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²),
      ∃ p' ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²), ∃ q' ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²),
        ({p, q, p', q'} : Finset ℝ²) = {q₀, q₁, q₂, q₃} ∧
        p ≠ q ∧ p' ≠ q' ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {p, x, y} c₁ ∧ OnCircleOfRadius {q, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {p', x, y} c₂ ∧ OnCircleOfRadius {q', x, y} c₂))) ⊆
      (((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₁, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₂, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂))) ∪
      ((((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₂, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂))) ∪
      (((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₃, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₂, x, y} c₂)))) := by
    intro P hP
    obtain ⟨hPp, p, hp, q, hq, p', hp', q', hq', heq, hpq, hpq2, hpp', hpq', hqp', hqq', x, y, rfl, xne, hc1, hc2⟩ :=
      mem_filter.mp hP
    rcases four_partition_cases hp hq hp' hq' heq hpq hpq2 hpp' hpq' hqp' hqq' hc1 hc2 with
      h1 | h2 | h3
    · exact mem_union_left _ (mem_filter.mpr ⟨hPp, x, y, rfl, xne, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hPp, x, y, rfl, xne, h2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hPp, x, y, rfl, xne, h3⟩))
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (by
    have := card_union_le
      (((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₂, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₃, x, y} c₂)))
      (((X \ {q₀, q₁, q₂, q₃}).powersetCard 2).filter (fun P =>
        ∃ x y, P = {x, y} ∧ x ≠ y ∧
        (∃ c₁, OnCircleOfRadius {q₀, x, y} c₁ ∧ OnCircleOfRadius {q₃, x, y} c₁) ∧
        (∃ c₂, OnCircleOfRadius {q₁, x, y} c₂ ∧ OnCircleOfRadius {q₂, x, y} c₂)))
    omega))

end OMA.CircumradiusHyperbola

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusHyperbola
open scoped Classical

/-- Hull bound: for 37 points in general position, `38 * k ≤ 222 + Def'`, where `k` is the
number of convex-hull vertices and `Def'` is the doubled pair deficit. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)

/-- Excess-deficit inequality: either a rainbow 5-set exists or `23310 + 21 * Def' ≤ EX`. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)

/-- Bounded-excess closure: when `k ≤ 16`, `Def' ≤ 412`, and `EX ≤ 31968`, a rainbow 5-set exists. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 16 →
  (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 412 →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) ≤ 31968 →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- High-excess core of `R2.H1.R1.H1`: `31969 ≤ EX`, `23310 + 21 * Def' ≤ EX`, `38 * k ≤ 222 + Def'`,
the saturated equal-radius four-set `Q`, no three equal outer circumradii on any pair in `G`, and at
least 249 outside pairs in `G` without two disjoint Type-2 circumradius equalities. -/
def H4 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  31969 ≤ EX → 23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ a ∈ X, let F (r : ℝ) := (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r))
  ∀ (s : ℝ), 13 ≤ (F s).card → ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  (∃ r ∈ C, OnCircleOfRadius (insert a D) r) →
  ∀ r ∈ insert s C, ∀ Q ⊆ X, Q.card = 4 → a ∈ Q →
  (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
  let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬ OnCircleOfRadius (insert b P) r)
  396 ≤ G.card →
  (∀ q₀ ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
    ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, x ≠ y → ∀ c : ℝ,
      ¬ (OnCircleOfRadius {q₀, x, y} c ∧ OnCircleOfRadius {q₁, x, y} c ∧ OnCircleOfRadius {q₂, x, y} c)) →
  249 ≤ (G.filter (fun P => ¬ ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂ ∈ Q.powersetCard 2, Disjoint B₁ B₂ ∧
    ∃ x y, P = {x, y} ∧ x ≠ y ∧
      (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
      (∃ c₂, ∀ v ∈ B₂, OnCircleOfRadius {v, x, y} c₂))).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1.H1 := by
  intro hull excess bounded high X hX gp a ha F s hs D hD C hC hCr haD r hr Q hQX hQ4 haQ hQr hsat hG
  rcases excess X hX gp with found | hex
  · exact found
  · have hhull := hull X hX gp
    by_cases hle :
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          (((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) ≤ 31968
    · have hDef : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 412 := by omega
      have hk : (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 16 := by
        omega
      exact bounded X hX gp hex hk hDef hle
    · have h31969 : 31969 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          (((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) := by omega
      have hno3 : ∀ q₀ ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
          ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, x ≠ y → ∀ c : ℝ,
            ¬ (OnCircleOfRadius {q₀, x, y} c ∧ OnCircleOfRadius {q₁, x, y} c ∧ OnCircleOfRadius {q₂, x, y} c) := by
        intro q₀ hq0 q₁ hq1 q₂ hq2 n01 n02 n12 x hx y hy hxy c ⟨c0, c1, c2⟩
        obtain ⟨hxX, hxQ⟩ := mem_sdiff.mp hx
        obtain ⟨hyX, hyQ⟩ := mem_sdiff.mp hy
        exact no_three_equal_outer gp.2 (hQX hq0) (hQX hq1) (hQX hq2) hxX hyX n01 n02 n12
          (fun e => hxQ (e ▸ hq0)) (fun e => hxQ (e ▸ hq1)) (fun e => hxQ (e ▸ hq2))
          (fun e => hyQ (e ▸ hq0)) (fun e => hyQ (e ▸ hq1)) (fun e => hyQ (e ▸ hq2))
          hxy c0 c1 c2
      have hdbl := double_type2_le_147 hX gp hQX hQ4 hQr
      let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬ OnCircleOfRadius (insert b P) r)
      let B₂ := ((X \ Q).powersetCard 2).filter (fun P =>
        ∃ p ∈ Q, ∃ q ∈ Q, ∃ p' ∈ Q, ∃ q' ∈ Q,
          ({p, q, p', q'} : Finset ℝ²) = Q ∧ p ≠ q ∧ p' ≠ q' ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
          (∃ c₁, OnCircleOfRadius {p, x, y} c₁ ∧ OnCircleOfRadius {q, x, y} c₁) ∧
          (∃ c₂, OnCircleOfRadius {p', x, y} c₂ ∧ OnCircleOfRadius {q', x, y} c₂))
      have hsubB : G.filter (fun P => ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2, Disjoint B₁ B₂' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂)) ⊆ B₂ := by
        intro P hP
        obtain ⟨hPG, B₁, hB₁, B₂', hB₂, hdisj, x, y, rfl, xne, ⟨c₁, hc1⟩, ⟨c₂, hc2⟩⟩ := mem_filter.mp hP
        obtain ⟨hB₁Q, hB₁c⟩ := mem_powersetCard.mp hB₁
        obtain ⟨hB₂Q, hB₂c⟩ := mem_powersetCard.mp hB₂
        obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hB₁c
        obtain ⟨p', q', hp'q', rfl⟩ := card_eq_two.mp hB₂c
        have hpp' : p ≠ p' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_self ..) (mem_insert_self ..)
        have hpq' : p ≠ q' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self ..))
        have hqp' : q ≠ p' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_of_mem (mem_singleton_self ..)) (mem_insert_self ..)
        have hqq' : q ≠ q' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_of_mem (mem_singleton_self ..)) (mem_insert_of_mem (mem_singleton_self ..))
        have hunion : ({p, q, p', q'} : Finset ℝ²) = Q := by
          apply eq_of_subset_of_card_le
          · intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact hB₁Q (by simp)
            · exact hB₁Q (by simp)
            · exact hB₂Q (by simp)
            · exact hB₂Q (by simp)
          · rw [hQ4, card_insert_of_notMem (by simp [hpq, hpp', hpq']),
              card_insert_of_notMem (by simp [hqp', hqq']), card_pair hp'q']
        exact mem_filter.mpr ⟨(mem_filter.mp hPG).1,
          p, hB₁Q (by simp), q, hB₁Q (by simp), p', hB₂Q (by simp), q', hB₂Q (by simp),
          hunion, hpq, hp'q', hpp', hpq', hqp', hqq', x, y, rfl, xne,
          ⟨c₁, hc1 p (by simp), hc1 q (by simp)⟩, ⟨c₂, hc2 p' (by simp), hc2 q' (by simp)⟩⟩
      have hparts := card_filter_add_card_filter_not (s := G) (fun P =>
        ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2, Disjoint B₁ B₂' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))
      have h249 : 249 ≤ (G.filter (fun P => ¬ ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2,
          Disjoint B₁ B₂' ∧ ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))).card := by
        have hb2 : (G.filter (fun P => ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2,
            Disjoint B₁ B₂' ∧ ∃ x y, P = {x, y} ∧ x ≠ y ∧
              (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
              (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))).card ≤ 147 :=
          (card_le_card hsubB).trans hdbl
        change G.card ≥ 396 at hG
        omega
      exact high X hX gp h31969 hex hhull a ha s hs D hD C hC hCr haD r hr Q hQX hQ4 haQ hQr hsat hG hno3 h249

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1
