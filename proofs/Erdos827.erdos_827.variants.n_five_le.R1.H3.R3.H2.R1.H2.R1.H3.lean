import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: chord_sum and reflected_dist are copied from the n_five_le.R1.H3.R1 reduction;
-- distinct4, centres_ne and the centre bookkeeping follow the H2 step of the same reduction.

/-! # Incidences of fan four-cycles: every apex lies on the rectangular hyperbola through `Q`

Let `Q = {b₁, b₂, b₃, b₄}` be a fan four-cycle at `a` and `M = b₁ + b₂ + b₃ + b₄`. With centres
`oᵢ` of the four circles, `chord_sum` gives `bᵢ = o_{i-1} + o_i - a`, hence `b₁ + b₃ = b₂ + b₄`, and
a single `linear_combination` of the relations `|oᵢ - a|² = r²` shows that the complex squares of
`4a - M`, `4b₁ - M`, `4b₂ - M` are collinear (`apex_geom`). So `a` lies on the conic `cf` (the
rectangular hyperbola through the four vertices, centred at `M / 4`), and so do the vertices.

* `conic_unique`: five points with no three collinear lie on at most one conic up to scaling
  (a conic through three points of a line and three non-collinear points off it is zero).
* `same_centre`: proportional hyperbola conics have the same centre.
* `key`: if `Q₀` has at least `32` apexes then all but one point of the set lies on its conic, so a
  fan four-cycle `Q` with at least `10` apexes shares five points with it and has the same centre.
* `centre_count`: the four-cycles with a given centre are unions of two of the at most `18`
  disjoint pairs with that midpoint, so there are at most `C(18,2) = 153` of them.

Hence `I ≤ 31 P`, or `I ≤ 33 * min(P,153) + 9 * (P - min(P,153))`. -/

namespace OMA.FanHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem reflected_dist (p q x : ℝ²) :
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
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma coord_of_sum {a b p q : ℝ²} (h : a + b = p + q) (i : Fin 2) : b i = p i + q i - a i := by
  have := congrArg (fun z : ℝ² => z i) h
  simp only [PiLp.add_apply] at this
  linarith

/-- First coordinate of the complex square of `4 x - M`. -/
noncomputable def sqx (M x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
/-- Second coordinate of the complex square of `4 x - M`. -/
noncomputable def sqy (M x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
/-- Collinearity of the squares of `4a - M`, `4x - M`, `4y - M`. -/
noncomputable def colz (M a x y : ℝ²) : ℝ :=
  (sqx M x - sqx M a) * (sqy M y - sqy M a) - (sqy M x - sqy M a) * (sqx M y - sqx M a)

theorem core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

/-- A fan four-cycle `b₁ b₂ b₃ b₄` at `a` is a parallelogram, and `a` lies on its rectangular
hyperbola: with `M = b₁ + b₂ + b₃ + b₄`, the squares of `4a - M`, `4b₁ - M`, `4b₂ - M` are
collinear. -/
theorem apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ ∧ colz (b₁ + b₂ + b₃ + b₄) a b₁ b₂ = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  refine ⟨?_, ?_⟩
  · have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
      rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rw [l, m] at k
    exact k
  · have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
      rw [← h, dist_comm, dist_sq]
    have K := core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
      (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp)))
      (sq o₄ (k₄ a (by simp))) ((b₁ + b₂ + b₃ + b₄) 0) ((b₁ + b₂ + b₃ + b₄) 1)
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 0, coord_of_sum hc 0,
        coord_of_sum he 0, coord_of_sum hd 0])
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 1, coord_of_sum hc 1,
        coord_of_sum he 1, coord_of_sum hd 1])
    simp only [colz, sqx, sqy]
    rw [coord_of_sum hb 0, coord_of_sum hb 1, coord_of_sum hc 0, coord_of_sum hc 1]
    linear_combination K


/-- Collinearity determinant of three planar points. -/
def col3 (Z0 Z1 U0 U1 W0 W1 : ℝ) : ℝ := (U0 - Z0) * (W1 - Z1) - (U1 - Z1) * (W0 - Z0)

lemma col3_rep {Z0 Z1 U0 U1 W0 W1 X0 X1 Y0 Y1 : ℝ} (h : col3 Z0 Z1 U0 U1 W0 W1 = 0)
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3] at h ⊢
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring
  · exact h
  · linear_combination -h
  · ring

lemma col3_vert {U0 U1 W0 W1 Z0 Z1 X0 X1 Y0 Y1 : ℝ}
    (hZ : (Z0 = U0 ∧ Z1 = U1) ∨ (Z0 = W0 ∧ Z1 = W1))
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3]
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

lemma colz_eq (M a x y : ℝ²) :
    colz M a x y = col3 (sqx M a) (sqy M a) (sqx M x) (sqy M x) (sqx M y) (sqy M y) := by
  simp only [colz, col3]

/-- In a parallelogram the four vertices have only two squares. -/
lemma sq_rep {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) :
    ∀ x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²),
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₁ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₁) ∨
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₂ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₂) := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [sqx, sqy, PiLp.add_apply]
  rcases hx with rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0) = -(4 * b₁ 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1) = -(4 * b₁ 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring
  · right
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0) = -(4 * b₂ 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1) = -(4 * b₂ 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring

lemma sum4 {b₁ b₂ b₃ b₄ : ℝ²} (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) :
    ∑ z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), z = b₁ + b₂ + b₃ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]),
    sum_pair d34]
  abel

/-- Apexes and vertices of a fan four-cycle lie on its hyperbola, in label-free form. -/
theorem on_hyp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) {a : ℝ²} (ha : a ∈ X) (haQ : a ∉ Q)
    (hc : ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
      OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
      OnCircleOfRadius {a, b₄, b₁} r) :
    (∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) a x y = 0) ∧
    (∀ v ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) v x y = 0) := by
  obtain ⟨r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := hc
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, col⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  rw [sum4 d]
  have rep := sq_rep par
  refine ⟨fun x hx y hy => ?_, fun v hv x hx y hy => ?_⟩
  · rw [colz_eq] at col ⊢
    exact col3_rep col (rep x hx) (rep y hy)
  · rw [colz_eq]
    exact col3_vert (rep v hv) (rep x hx) (rep y hy)

/-- Value of the conic with coefficients `h` at `(x, y)`. -/
def ev (h : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  h 0 * x ^ 2 + h 1 * x * y + h 2 * y ^ 2 + h 3 * x + h 4 * y + h 5

lemma coeffs_zero (h : Fin 6 → ℝ) (H : ∀ x y, ev h x y = 0) : ∀ i, h i = 0 := by
  have e00 := H 0 0
  have e10 := H 1 0
  have em0 := H (-1) 0
  have e01 := H 0 1
  have e0m := H 0 (-1)
  have e11 := H 1 1
  simp only [ev] at e00 e10 em0 e01 e0m e11
  intro i
  fin_cases i <;> simp <;> nlinarith

/-- A conic through three points of a line (`p`, `p + d`, `p + 2 d`) and through three
non-collinear points off that line is the zero conic. -/
theorem line_kill (h : Fin 6 → ℝ) (p0 p1 d0 d1 : ℝ) (hd : d0 ^ 2 + d1 ^ 2 ≠ 0)
    (e0 : ev h p0 p1 = 0) (e1 : ev h (p0 + d0) (p1 + d1) = 0)
    (e2 : ev h (p0 + 2 * d0) (p1 + 2 * d1) = 0)
    (u0 u1 v0 v1 w0 w1 : ℝ)
    (lu : d0 * (u1 - p1) - d1 * (u0 - p0) ≠ 0) (lv : d0 * (v1 - p1) - d1 * (v0 - p0) ≠ 0)
    (lw : d0 * (w1 - p1) - d1 * (w0 - p0) ≠ 0)
    (hu : ev h u0 u1 = 0) (hv : ev h v0 v1 = 0) (hw : ev h w0 w1 = 0)
    (ncol : (v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0) ≠ 0) : ∀ i, h i = 0 := by
  set L := (2 * h 0 * p0 + h 1 * p1 + h 3) * d0 + (h 1 * p0 + 2 * h 2 * p1 + h 4) * d1 with hL
  set K := h 0 * d0 ^ 2 + h 1 * d0 * d1 + h 2 * d1 ^ 2 with hK
  have i1 : ev h (p0 + d0) (p1 + d1) = ev h p0 p1 + L + K := by simp only [ev, hL, hK]; ring
  have i2 : ev h (p0 + 2 * d0) (p1 + 2 * d1) = ev h p0 p1 + 2 * L + 4 * K := by
    simp only [ev, hL, hK]; ring
  have L0 : L = 0 := by linarith
  have K0 : K = 0 := by linarith
  set M0 := (2 * h 0 * p0 + h 1 * p1 + h 3) * (-d1) + (h 1 * p0 + 2 * h 2 * p1 + h 4) * d0
  set M1 := -2 * h 0 * d0 * d1 + h 1 * (d0 ^ 2 - d1 ^ 2) + 2 * h 2 * d0 * d1
  set M2 := h 0 * d1 ^ 2 - h 1 * d0 * d1 + h 2 * d0 ^ 2
  set N := d0 ^ 2 + d1 ^ 2 with hN
  have ident : ∀ z0 z1 : ℝ, N ^ 2 * ev h z0 z1 = N ^ 2 * ev h p0 p1 +
      N * ((z0 - p0) * d0 + (z1 - p1) * d1) * L + ((z0 - p0) * d0 + (z1 - p1) * d1) ^ 2 * K +
      (d0 * (z1 - p1) - d1 * (z0 - p0)) *
        (N * M0 + M1 * ((z0 - p0) * d0 + (z1 - p1) * d1) + M2 * (d0 * (z1 - p1) - d1 * (z0 - p0))) := by
    intro z0 z1
    simp only [ev, hL, hK, hN, M0, M1, M2]
    ring
  set c1 := M1 * d0 - M2 * d1
  set c2 := M1 * d1 + M2 * d0
  set c0 := N * M0 - M1 * (p0 * d0 + p1 * d1) + M2 * (d1 * p0 - d0 * p1)
  have mform : ∀ z0 z1 : ℝ, N * M0 + M1 * ((z0 - p0) * d0 + (z1 - p1) * d1) +
      M2 * (d0 * (z1 - p1) - d1 * (z0 - p0)) = c0 + c1 * z0 + c2 * z1 := by
    intro z0 z1; simp only [c0, c1, c2]; ring
  have mz : ∀ z0 z1 : ℝ, ev h z0 z1 = 0 → d0 * (z1 - p1) - d1 * (z0 - p0) ≠ 0 →
      c0 + c1 * z0 + c2 * z1 = 0 := by
    intro z0 z1 hz hl
    have := ident z0 z1
    rw [hz, e0, L0, K0, mform] at this
    have : (d0 * (z1 - p1) - d1 * (z0 - p0)) * (c0 + c1 * z0 + c2 * z1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hl
    · exact h'
  have mu := mz u0 u1 hu lu
  have mv := mz v0 v1 hv lv
  have mw := mz w0 w1 hw lw
  have c1z : c1 = 0 := by
    have : c1 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) = 0 := by
      linear_combination (w1 - u1) * mv - (v1 - u1) * mw + (v1 - w1) * mu
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' ncol
  have c2z : c2 = 0 := by
    have : c2 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) = 0 := by
      linear_combination -(w0 - u0) * mv + (v0 - u0) * mw + (w0 - v0) * mu
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' ncol
  have c0z : c0 = 0 := by rw [c1z, c2z] at mu; linarith
  apply coeffs_zero
  intro z0 z1
  have := ident z0 z1
  rw [e0, L0, K0, mform, c0z, c1z, c2z] at this
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have : N ^ 2 * ev h z0 z1 = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hN2
  · exact h'

/-- Collinearity determinant of three planar points. -/
def cr3 (a0 a1 b0 b1 c0 c1 : ℝ) : ℝ := (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)

/-- Five points with no three collinear lie on at most one conic (up to scaling). -/
theorem conic_unique (f g : Fin 6 → ℝ) (hf : ∃ i, f i ≠ 0)
    (x : Fin 5 → ℝ) (y : Fin 5 → ℝ)
    (ncol : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → cr3 (x i) (y i) (x j) (y j) (x k) (y k) ≠ 0)
    (fz : ∀ i, ev f (x i) (y i) = 0) (gz : ∀ i, ev g (x i) (y i) = 0) :
    ∃ l : ℝ, ∀ i, g i = l * f i := by
  have nc (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) := ncol i j k hij hik hjk
  have d0 : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ≠ 0 := by
    intro h
    have hx : x 1 - x 0 = 0 := by nlinarith [sq_nonneg (x 1 - x 0), sq_nonneg (y 1 - y 0)]
    have hy : y 1 - y 0 = 0 := by nlinarith [sq_nonneg (x 1 - x 0), sq_nonneg (y 1 - y 0)]
    apply nc 0 1 2 (by decide) (by decide) (by decide)
    simp only [cr3]; rw [hx, hy]; ring
  have off (k : Fin 5) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      (x 1 - x 0) * (y k - y 0) - (y 1 - y 0) * (x k - x 0) ≠ 0 := by
    have := nc 0 1 k (by decide) (Ne.symm hk0) (Ne.symm hk1)
    simpa [cr3] using this
  have n234 := nc 2 3 4 (by decide) (by decide) (by decide)
  simp only [cr3] at n234
  have e1 (h : Fin 6 → ℝ) (hz : ev h (x 1) (y 1) = 0) :
      ev h (x 0 + (x 1 - x 0)) (y 0 + (y 1 - y 0)) = 0 := by
    rw [show x 0 + (x 1 - x 0) = x 1 by ring, show y 0 + (y 1 - y 0) = y 1 by ring]; exact hz
  by_cases hs : ev f (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0)) = 0
  · exfalso
    obtain ⟨i, hi⟩ := hf
    exact hi (line_kill f (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) d0 (fz 0) (e1 f (fz 1)) hs
      (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (off 2 (by decide) (by decide))
      (off 3 (by decide) (by decide)) (off 4 (by decide) (by decide)) (fz 2) (fz 3) (fz 4)
      n234 i)
  · set sf := ev f (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0))
    set sg := ev g (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0))
    let h : Fin 6 → ℝ := fun i => sf * g i - sg * f i
    have evh : ∀ a b, ev h a b = sf * ev g a b - sg * ev f a b := by
      intro a b; simp only [ev, h]; ring
    have hz : ∀ i, ev h (x i) (y i) = 0 := by intro i; rw [evh, fz, gz]; ring
    have hs2 : ev h (x 0 + 2 * (x 1 - x 0)) (y 0 + 2 * (y 1 - y 0)) = 0 := by
      rw [evh]; simp only [sf, sg]; ring
    have K := line_kill h (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) d0 (hz 0) (e1 h (hz 1)) hs2
      (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (off 2 (by decide) (by decide))
      (off 3 (by decide) (by decide)) (off 4 (by decide) (by decide)) (hz 2) (hz 3) (hz 4) n234
    refine ⟨sg / sf, fun i => ?_⟩
    have := K i
    simp only [h] at this
    field_simp
    linarith


/-- Coefficients of the hyperbola `col3 (sq a) U W = 0` as a conic in `a`. -/
noncomputable def cf (M : ℝ²) (U0 U1 W0 W1 : ℝ) : Fin 6 → ℝ :=
  ![16 * (U1 - W1), 32 * (W0 - U0), -16 * (U1 - W1),
    -8 * (U1 - W1) * M 0 - 8 * (W0 - U0) * M 1, 8 * (U1 - W1) * M 1 - 8 * (W0 - U0) * M 0,
    (U0 * W1 - U1 * W0) + (U1 - W1) * (M 0 ^ 2 - M 1 ^ 2) + 2 * (W0 - U0) * M 0 * M 1]

lemma ev_cf (M a : ℝ²) (U0 U1 W0 W1 : ℝ) :
    ev (cf M U0 U1 W0 W1) (a 0) (a 1) = col3 (sqx M a) (sqy M a) U0 U1 W0 W1 := by
  simp [ev, cf, col3, sqx, sqy]
  ring

/-- The hyperbola of a parallelogram is a genuine conic. -/
lemma nondeg {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) (d12 : b₁ ≠ b₂) (d23 : b₂ ≠ b₃) :
    (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 ≠ 0 := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  have e4 : b₄ 0 = b₁ 0 + b₃ 0 - b₂ 0 := by linarith
  have f4 : b₄ 1 = b₁ 1 + b₃ 1 - b₂ 1 := by linarith
  have iden : (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 =
      256 * ((b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2) * ((b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2) := by
    simp only [sqx, sqy, PiLp.add_apply]
    rw [e4, f4]
    ring
  rw [iden]
  have n1 : (b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2 ≠ 0 := by
    intro h
    apply d12
    apply ext2
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
  have n2 : (b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2 ≠ 0 := by
    intro h
    apply d23
    apply ext2
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
  positivity

/-- Proportional hyperbola conics have the same centre. -/
lemma same_centre (M N : ℝ²) (U0 U1 W0 W1 U0' U1' W0' W1' l : ℝ)
    (hp : ∀ i, cf N U0' U1' W0' W1' i = l * cf M U0 U1 W0 W1 i)
    (nd : (U1 - W1) ^ 2 + (W0 - U0) ^ 2 ≠ 0) (nd' : (U1' - W1') ^ 2 + (W0' - U0') ^ 2 ≠ 0) :
    N = M := by
  have e0 := hp 0
  have e1 := hp 1
  have e3 := hp 3
  have e4 := hp 4
  simp [cf] at e0 e1 e3 e4
  set α := U1 - W1
  set β := W0 - U0
  have hα : U1' - W1' = l * α := by linarith
  have hβ : W0' - U0' = l * β := by linarith
  have hl : l ≠ 0 := by
    intro h; apply nd'; rw [hα, hβ, h]; ring
  have A : l * (α * (N 0 - M 0) + β * (N 1 - M 1)) = 0 := by
    rw [hα, hβ] at e3; linear_combination (-1/8) * e3
  have B : l * (α * (N 1 - M 1) - β * (N 0 - M 0)) = 0 := by
    rw [hα, hβ] at e4; linear_combination (1/8) * e4
  have A' : α * (N 0 - M 0) + β * (N 1 - M 1) = 0 := by
    rcases mul_eq_zero.mp A with h | h
    · exact absurd h hl
    · exact h
  have B' : α * (N 1 - M 1) - β * (N 0 - M 0) = 0 := by
    rcases mul_eq_zero.mp B with h | h
    · exact absurd h hl
    · exact h
  have C0 : (α ^ 2 + β ^ 2) * (N 0 - M 0) = 0 := by linear_combination α * A' - β * B'
  have C1 : (α ^ 2 + β ^ 2) * (N 1 - M 1) = 0 := by linear_combination β * A' + α * B'
  apply ext2
  · rcases mul_eq_zero.mp C0 with h | h
    · exact absurd h nd
    · linarith
  · rcases mul_eq_zero.mp C1 with h | h
    · exact absurd h nd
    · linarith


lemma collinear_of_cr3 {v w x : ℝ²} (hvw : v ≠ w)
    (h : (w 0 - v 0) * (x 1 - v 1) - (w 1 - v 1) * (x 0 - v 0) = 0) :
    Collinear ℝ ({v, w, x} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  have A : 0 < (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 := by
    rcases eq_or_ne (w 0 - v 0) 0 with h0 | h0
    · have h1 : w 1 - v 1 ≠ 0 := fun h1 => hvw (ext2 (by linarith) (by linarith)).symm
      positivity
    · positivity
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · set N := (p 0 - v 0) * (w 0 - v 0) + (p 1 - v 1) * (w 1 - v 1) with hN
    set A' := (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 with hA'
    have key0 : (p 0 - v 0) * A' = N * (w 0 - v 0) := by
      rw [hN, hA']; linear_combination (-(w 1 - v 1)) * h
    have key1 : (p 1 - v 1) * A' = N * (w 1 - v 1) := by
      rw [hN, hA']; linear_combination (w 0 - v 0) * h
    refine ⟨N / A', ?_⟩
    apply ext2
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 0 - v 0) = p 0 - v 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key0]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 1 - v 1) = p 1 - v 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key1]
      linarith

/-- `Q` is a fan four-cycle at `a`. -/
def cycP (a : ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
    OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
    OnCircleOfRadius {a, b₄, b₁} r

/-- Labelled data of a fan four-cycle: a parallelogram whose hyperbola is a genuine conic. -/
lemma label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ : ℝ², b₁ ∈ Q ∧ b₂ ∈ Q ∧
      (sqy (∑ z ∈ Q, z) b₁ - sqy (∑ z ∈ Q, z) b₂) ^ 2 +
        (sqx (∑ z ∈ Q, z) b₂ - sqx (∑ z ∈ Q, z) b₁) ^ 2 ≠ 0 := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  refine ⟨b₁, b₂, by simp, by simp, ?_⟩
  rw [sum4 d]
  exact nondeg par d.1 d.2.2.2.1

/-- If `Q₀` has at least `32` apexes and `Q` at least `10`, they have the same centre. -/
theorem key {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    {Q Q₀ : Finset ℝ²} (hQ : Q ∈ X.powersetCard 4) (hQ₀ : Q₀ ∈ X.powersetCard 4)
    (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) (w₀ : ∃ a ∈ X, a ∉ Q₀ ∧ cycP a Q₀)
    (big₀ : 32 ≤ (X.filter (fun a => a ∉ Q₀ ∧ cycP a Q₀)).card)
    (big : 10 ≤ (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card) :
    ∑ z ∈ Q, z = ∑ z ∈ Q₀, z := by
  obtain ⟨b₁, b₂, hb₁, hb₂, nd₀⟩ := label gp hQ₀ w₀
  obtain ⟨c₁, c₂, hc₁, hc₂, nd⟩ := label gp hQ w
  obtain ⟨Q₀X, Q₀4⟩ := mem_powersetCard.mp hQ₀
  set M₀ := ∑ z ∈ Q₀, z
  set M := ∑ z ∈ Q, z
  set A₀ := X.filter (fun a => a ∉ Q₀ ∧ cycP a Q₀)
  set A := X.filter (fun a => a ∉ Q ∧ cycP a Q)
  have disj : Disjoint A₀ Q₀ := by
    rw [Finset.disjoint_left]; intro x hx; exact (mem_filter.mp hx).2.1
  have cU : (A₀ ∪ Q₀).card = A₀.card + 4 := by rw [card_union_of_disjoint disj, Q₀4]
  have sub : A ∪ (A₀ ∪ Q₀) ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · rcases mem_union.mp h with h' | h'
      · exact (mem_filter.mp h').1
      · exact Q₀X h'
  have cT : 5 ≤ (A ∩ (A₀ ∪ Q₀)).card := by
    have := card_union_add_card_inter A (A₀ ∪ Q₀)
    have := card_le_card sub
    omega
  obtain ⟨T, hT, T5⟩ := exists_subset_card_eq cT
  set e := T.equivFin.symm
  let pt : Fin 5 → ℝ² := fun i => ((e (Fin.cast T5.symm i)) : ℝ²)
  have ptT : ∀ i, pt i ∈ T := fun i => (e (Fin.cast T5.symm i)).2
  have ptA : ∀ i, pt i ∈ A := fun i => (mem_inter.mp (hT (ptT i))).1
  have ptB : ∀ i, pt i ∈ A₀ ∪ Q₀ := fun i => (mem_inter.mp (hT (ptT i))).2
  have ptX : ∀ i, pt i ∈ X := fun i => (mem_filter.mp (ptA i)).1
  have ptinj : ∀ i j, i ≠ j → pt i ≠ pt j := by
    intro i j hij h
    apply hij
    have h' : e (Fin.cast T5.symm i) = e (Fin.cast T5.symm j) := Subtype.ext h
    have := e.injective h'
    exact Fin.cast_injective _ this
  let f := cf M₀ (sqx M₀ b₁) (sqy M₀ b₁) (sqx M₀ b₂) (sqy M₀ b₂)
  let g := cf M (sqx M c₁) (sqy M c₁) (sqx M c₂) (sqy M c₂)
  have hf : ∃ i, f i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    simp [f, cf] at h0 h1
    apply nd₀
    have u : sqy M₀ b₁ - sqy M₀ b₂ = 0 := by linarith
    have v : sqx M₀ b₂ - sqx M₀ b₁ = 0 := by linarith
    rw [u, v]; ring
  have ncol : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      cr3 (pt i 0) (pt i 1) (pt j 0) (pt j 1) (pt k 0) (pt k 1) ≠ 0 := by
    intro i j k hij hik hjk h
    have col := collinear_of_cr3 (ptinj i j hij) (by simpa [cr3] using h)
    exact gp.1 (show pt i ∈ (X : Set ℝ²) from ptX i) (show pt j ∈ (X : Set ℝ²) from ptX j)
      (show pt k ∈ (X : Set ℝ²) from ptX k) (ptinj i j hij) (ptinj j k hjk) (ptinj i k hik) col
  have fz : ∀ i, ev f (pt i 0) (pt i 1) = 0 := by
    intro i
    simp only [f]
    rw [ev_cf, ← colz_eq]
    rcases mem_union.mp (ptB i) with h | h
    · obtain ⟨hx, hn, hc⟩ := mem_filter.mp h
      exact (on_hyp gp hQ₀ hx hn hc).1 b₁ hb₁ b₂ hb₂
    · obtain ⟨a, ha, haQ, hc⟩ := w₀
      exact (on_hyp gp hQ₀ ha haQ hc).2 (pt i) h b₁ hb₁ b₂ hb₂
  have gz : ∀ i, ev g (pt i 0) (pt i 1) = 0 := by
    intro i
    simp only [g]
    rw [ev_cf, ← colz_eq]
    obtain ⟨hx, hn, hc⟩ := mem_filter.mp (ptA i)
    exact (on_hyp gp hQ hx hn hc).1 c₁ hc₁ c₂ hc₂
  obtain ⟨l, hl⟩ := conic_unique f g hf (fun i => pt i 0) (fun i => pt i 1) ncol fz gz
  exact same_centre M₀ M _ _ _ _ _ _ _ _ l hl nd₀ nd


lemma par_label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) ∧ b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  exact ⟨b₁, b₂, b₃, b₄, rfl, d, par⟩

lemma half_eq {u v : ℝ²} (h : u + u = v + v) : u = v := by
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [PiLp.add_apply] at h0 h1
  exact ext2 (by linarith) (by linarith)

lemma pairs_disjoint {X : Finset ℝ²} (M₀ : ℝ²) :
    ∀ e ∈ (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀),
    ∀ e' ∈ (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀),
    e ≠ e' → Disjoint e e' := by
  intro e he e' he' hne
  obtain ⟨he2, hs⟩ := mem_filter.mp he
  obtain ⟨he2', hs'⟩ := mem_filter.mp he'
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he2).2
  obtain ⟨x', y', hxy', rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he2').2
  rw [sum_pair hxy] at hs
  rw [sum_pair hxy'] at hs'
  have S : x + y = x' + y' := half_eq (hs.trans hs'.symm)
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [mem_insert, mem_singleton] at hz hz'
  apply hne
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · subst h
    have : y = y' := by
      have := congrArg (fun t => t - z) S; simp only [add_sub_cancel_left] at this; exact this
    rw [this]
  · subst h
    have : y = x' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_left, add_sub_cancel_right] at this; exact this
    rw [this, pair_comm]
  · subst h
    have : x = y' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_left, add_sub_cancel_right] at this; exact this
    rw [this, pair_comm]
  · subst h
    have : x = x' := by
      have := congrArg (fun t => t - z) S
      simp only [add_sub_cancel_right] at this; exact this
    rw [this]

lemma card_union_pairs {s : Finset (Finset ℝ²)} (hs : ∀ e ∈ s, e.card = 2)
    (hd : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → Disjoint e e') : (s.biUnion id).card = 2 * s.card := by
  rw [card_biUnion (t := id) (fun e he e' he' h => hd e he e' he' h)]
  simp only [id]
  rw [sum_congr rfl (fun e he => hs e he), sum_const, smul_eq_mul, mul_comm]

/-- At most `C(18,2) = 153` fan four-cycles share a centre. -/
theorem centre_count {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (M₀ : ℝ²) :
    ((X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧ ∑ z ∈ Q, z = M₀)).card
      ≤ 153 := by
  set Pi := (X.powersetCard 2).filter (fun e => ∑ z ∈ e, z + ∑ z ∈ e, z = M₀) with hPi
  have hd := pairs_disjoint (X := X) M₀
  have two : ∀ e ∈ Pi, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have Pi18 : Pi.card ≤ 18 := by
    have h := card_union_pairs two hd
    have sub : Pi.biUnion id ⊆ X := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (mem_filter.mp he).1).1 hxe
    have := card_le_card sub
    omega
  let φ : Finset ℝ² → Finset (Finset ℝ²) := fun Q => Pi.filter (fun e => e ⊆ Q)
  have cover : ∀ Q ∈ (X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀), (φ Q).biUnion id = Q := by
    intro Q hQ
    obtain ⟨hQ4, w, hsum⟩ := mem_filter.mp hQ
    obtain ⟨b₁, b₂, b₃, b₄, rfl, d, par⟩ := par_label gp hQ4 w
    obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
    have QX := (mem_powersetCard.mp hQ4).1
    apply Subset.antisymm
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp he).2 hxe
    · have s4 := sum4 ⟨d12, d13, d14, d23, d24, d34⟩
      have mem13 : ({b₁, b₃} : Finset ℝ²) ∈ φ ({b₁, b₂, b₃, b₄} : Finset ℝ²) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair d13⟩, ?_⟩, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact QX (by simp)
        · rw [sum_pair d13, ← hsum, s4]
          have : b₁ + b₂ + b₃ + b₄ = (b₁ + b₃) + (b₂ + b₄) := by abel
          rw [this, ← par]
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp
      have mem24 : ({b₂, b₄} : Finset ℝ²) ∈ φ ({b₁, b₂, b₃, b₄} : Finset ℝ²) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair d24⟩, ?_⟩, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact QX (by simp)
        · rw [sum_pair d24, ← hsum, s4]
          have : b₁ + b₂ + b₃ + b₄ = (b₁ + b₃) + (b₂ + b₄) := by abel
          rw [this, par]
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨_, mem13, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem24, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem13, by simp⟩
      · exact mem_biUnion.mpr ⟨_, mem24, by simp⟩
  have maps : ∀ Q ∈ (X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀), φ Q ∈ Pi.powersetCard 2 := by
    intro Q hQ
    have sub : φ Q ⊆ Pi := filter_subset _ _
    have h := card_union_pairs (s := φ Q) (fun e he => two e (sub he))
      (fun e he e' he' h => hd e (sub he) e' (sub he') h)
    rw [cover Q hQ, (mem_powersetCard.mp (mem_filter.mp hQ).1).2] at h
    exact mem_powersetCard.mpr ⟨sub, by omega⟩
  have inj : Set.InjOn φ ((X.powersetCard 4).filter (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧
      ∑ z ∈ Q, z = M₀) : Set (Finset ℝ²)) := by
    intro Q hQ Q' hQ' h
    rw [← cover Q hQ, ← cover Q' hQ', h]
  have le := card_le_card_of_injOn φ maps inj
  rw [card_powersetCard] at le
  have : Pi.card.choose 2 ≤ Nat.choose 18 2 := Nat.choose_le_choose 2 Pi18
  have c : Nat.choose 18 2 = 153 := by decide
  omega


/-- Counting pairs `(apex, four-cycle)` by four-cycles. -/
lemma swap_sum (X : Finset ℝ²) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card =
    ∑ Q ∈ (X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q),
      (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card := by
  have e1 : ∀ a ∈ X, ((X.erase a).powersetCard 4).filter (fun Q => cycP a Q) =
      (X.powersetCard 4).filter (fun Q => a ∉ Q ∧ cycP a Q) := by
    intro a ha
    ext Q
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, hy⟩
      refine ⟨⟨hs.trans (erase_subset a X), hc⟩, fun h => ?_, hy⟩
      have := hs h
      simp at this
    · rintro ⟨⟨hs, hc⟩, hn, hy⟩
      refine ⟨⟨fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx), hs hx⟩, hc⟩, hy⟩
  rw [sum_congr rfl (fun a ha => by rw [e1 a ha])]
  simp only [card_filter]
  rw [sum_comm]
  symm
  apply sum_filter_of_ne
  intro Q _ hne
  obtain ⟨a, ha, hh⟩ : ∃ a ∈ X, a ∉ Q ∧ cycP a Q := by
    by_contra hcon
    apply hne
    apply sum_eq_zero
    intro a ha
    rw [if_neg]
    intro h
    exact hcon ⟨a, ha, h⟩
  exact ⟨a, ha, hh⟩

theorem main_ineq (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card ≤
      31 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card ∨
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => cycP a Q)).card ≤
      33 * min ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card 153 +
      9 * (((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q)).card - 153) := by
  rw [swap_sum X]
  set P := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ cycP a Q) with hP
  set ap : Finset ℝ² → ℕ := fun Q => (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card with hap
  have ap33 : ∀ Q ∈ P, ap Q ≤ 33 := by
    intro Q hQ
    have hQ4 := (mem_filter.mp hQ).1
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
    have sub : X.filter (fun a => a ∉ Q ∧ cycP a Q) ⊆ X \ Q := by
      intro a ha
      obtain ⟨hx, hn, -⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨hx, hn⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset QX, hX, Q4] at this
    simp only [hap]
    omega
  by_cases hA : ∀ Q ∈ P, ap Q ≤ 31
  · left
    have := sum_le_card_nsmul P ap 31 hA
    simp only [smul_eq_mul] at this
    linarith
  · right
    push Not at hA
    obtain ⟨Q₀, hQ₀, big₀⟩ := hA
    set S := P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) with hS
    have bound : ∀ Q ∈ P, ap Q ≤ if ∑ z ∈ Q, z = ∑ z ∈ Q₀, z then 33 else 9 := by
      intro Q hQ
      by_cases h10 : 10 ≤ ap Q
      · have hc := key hX gp (mem_filter.mp hQ).1 (mem_filter.mp hQ₀).1 (mem_filter.mp hQ).2
          (mem_filter.mp hQ₀).2 (by simp only [hap] at big₀; omega) h10
        rw [if_pos hc]
        exact ap33 Q hQ
      · split_ifs
        · exact ap33 Q hQ
        · omega
    obtain ⟨s, hs⟩ : ∃ s, s = (P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z)).card := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = (P.filter (fun Q => ¬ ∑ z ∈ Q, z = ∑ z ∈ Q₀, z)).card := ⟨_, rfl⟩
    have h1 : P.sum ap ≤ 33 * s + 9 * t := by
      rw [hs, ht]
      refine (sum_le_sum bound).trans_eq ?_
      rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : s + t = P.card := by
      rw [hs, ht]
      exact card_filter_add_card_filter_not _
    have h3 : s ≤ 153 := by
      rw [hs]
      have sub : P.filter (fun Q => ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) ⊆ (X.powersetCard 4).filter
          (fun Q => (∃ a ∈ X, a ∉ Q ∧ cycP a Q) ∧ ∑ z ∈ Q, z = ∑ z ∈ Q₀, z) := by
        intro Q hQ
        obtain ⟨hQP, hs⟩ := mem_filter.mp hQ
        obtain ⟨hQ4, hw⟩ := mem_filter.mp hQP
        exact mem_filter.mpr ⟨hQ4, hw, hs⟩
      exact (card_le_card sub).trans (centre_count hX gp _)
    show P.sum ap ≤ 33 * min P.card 153 + 9 * (P.card - 153)
    omega

end OMA.FanHyperbola

open Finset EuclideanGeometry Erdos827 OMA.FanHyperbola in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H3 := by
  intro X hX gp
  exact main_ineq X hX gp
