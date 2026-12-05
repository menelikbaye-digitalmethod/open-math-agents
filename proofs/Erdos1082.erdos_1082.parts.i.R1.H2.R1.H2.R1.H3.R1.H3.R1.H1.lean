import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Proof of `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1`

We prove the regular diameter-pentagon bound `S.card ≤ 8`: if `p : Fin 5 → ℝ²` is a regular
pentagon of diagonal `1 / √s` and side `√(a / s)` (`a = (3 - √5) / 2`) inside a non-trilinear
set `A`, and `S ⊆ A` is disjoint from `p` with all `S`-`p` and `S`-`S` squared distances
(scaled by `s`) lying in a set `D ⊆ (0, 1)` of size at most `5` containing `a`, then `S.card ≤ 8`.

1. Using the centroid `O` of the pentagon, we place an orthonormal frame `(e1, e2)` in which
   the five vertices lie at `R • (cos(2πk/5), sin(2πk/5))`.
2. Each of the five symmetry axes passes through a pentagon vertex in `A \ S`, so by
   `NonTrilinear A` each axis contains at most one point of `S`; hence `S_axis.card ≤ 5`.
3. Every off-axis point `z ∈ S_off` has five pairwise distinct distances to the pentagon, so
   its distance multiset equals `D` and `S_off` lies in a single `D_5` orbit of size `10` on
   a circle around `O` intersecting the side-length circle around some vertex.
4. If `S_off.card ≥ 4`, pigeonhole forces a same-chirality edge in `D`, which reduces to ten
   linear-circle intersections: eight have no valid off-axis solution inside the Reuleaux
   pentagon, and at the two remaining isolated points neither the other same-chirality distance
   nor any opposite-chirality distance lies in `D`, forcing `S_off.card ≤ 2`. Thus
   `S.card = S_axis.card + S_off.card ≤ 5 + 3 = 8`.
-/

open EuclideanGeometry
open scoped InnerProductSpace

namespace OMA.E1082RegPent

/- ### Part 1: Algebraic constants for the regular pentagon -/

noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def side2 : ℝ := (5 - s5) / 2
noncomputable def diag2 : ℝ := (5 + s5) / 2
noncomputable def c1 : ℝ := (s5 - 1) / 4
noncomputable def s1 : ℝ := Real.sqrt ((5 + s5) / 8)
noncomputable def c2 : ℝ := -(s5 + 1) / 4
noncomputable def s2 : ℝ := Real.sqrt ((5 - s5) / 8)

private lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
private lemma s5_lo : (2.236 : ℝ) < s5 := by
  have h : (2.236 : ℝ) ^ 2 < s5 ^ 2 := by rw [s5_sq]; norm_num
  nlinarith [s5_pos]
private lemma s5_hi : s5 < (2.2361 : ℝ) := by
  have h : s5 ^ 2 < (2.2361 : ℝ) ^ 2 := by rw [s5_sq]; norm_num
  nlinarith [s5_pos]

private lemma side2_pos : 0 < side2 := by unfold side2; linarith [s5_hi]
private lemma diag2_pos : 0 < diag2 := by unfold diag2; linarith [s5_pos]

private lemma s1_sq : s1 ^ 2 = (5 + s5) / 8 := by
  unfold s1; exact Real.sq_sqrt (by linarith [s5_pos])
private lemma s2_sq : s2 ^ 2 = (5 - s5) / 8 := by
  unfold s2; exact Real.sq_sqrt (by linarith [s5_hi])
private lemma s1_pos : 0 < s1 := by
  unfold s1; exact Real.sqrt_pos.mpr (by linarith [s5_pos])
private lemma s2_pos : 0 < s2 := by
  unfold s2; exact Real.sqrt_pos.mpr (by linarith [s5_hi])

private lemma s1_lo : (0.951 : ℝ) < s1 := by
  have h : (0.951 : ℝ) ^ 2 < s1 ^ 2 := by rw [s1_sq]; linarith [s5_lo]
  nlinarith [s1_pos]
private lemma s1_hi : s1 < (0.9511 : ℝ) := by
  have h : s1 ^ 2 < (0.9511 : ℝ) ^ 2 := by rw [s1_sq]; linarith [s5_hi]
  nlinarith [s1_pos]
private lemma s2_lo : (0.5877 : ℝ) < s2 := by
  have h : (0.5877 : ℝ) ^ 2 < s2 ^ 2 := by rw [s2_sq]; linarith [s5_hi]
  nlinarith [s2_pos]
private lemma s2_hi : s2 < (0.5878 : ℝ) := by
  have h : s2 ^ 2 < (0.5878 : ℝ) ^ 2 := by rw [s2_sq]; linarith [s5_lo]
  nlinarith [s2_pos]

private lemma s1_mul_s2 : s1 * s2 = s5 / 4 := by
  have hsq : (s1 * s2) ^ 2 = (s5 / 4) ^ 2 := by
    calc (s1 * s2) ^ 2 = s1 ^ 2 * s2 ^ 2 := by ring
      _ = ((5 + s5) / 8) * ((5 - s5) / 8) := by rw [s1_sq, s2_sq]
      _ = (25 - s5 ^ 2) / 64 := by ring
      _ = 5 / 16 := by rw [s5_sq]; norm_num
      _ = s5 ^ 2 / 16 := by rw [s5_sq]
      _ = (s5 / 4) ^ 2 := by ring
  nlinarith [mul_pos s1_pos s2_pos, s5_pos]

private lemma c1_sq_add_s1_sq : c1 ^ 2 + s1 ^ 2 = 1 := by
  unfold c1; rw [s1_sq]; nlinarith [s5_sq]

private lemma c2_sq_add_s2_sq : c2 ^ 2 + s2 ^ 2 = 1 := by
  unfold c2; rw [s2_sq]; nlinarith [s5_sq]

private lemma side2_mul_diag2 : side2 * diag2 = 5 := by
  unfold side2 diag2; nlinarith [s5_sq]

private lemma s1_eq_phi_s2 : 2 * s1 = (1 + s5) * s2 := by
  have hsq : (2 * s1) ^ 2 = ((1 + s5) * s2) ^ 2 := by
    calc (2 * s1) ^ 2 = 4 * s1 ^ 2 := by ring
      _ = (5 + s5) / 2 := by rw [s1_sq]; ring
      _ = (1 + s5) ^ 2 * ((5 - s5) / 8) := by nlinarith [s5_sq]
      _ = ((1 + s5) * s2) ^ 2 := by rw [← s2_sq]; ring
  have hpos : 0 < (1 + s5) * s2 := mul_pos (by linarith [s5_pos]) s2_pos
  nlinarith [s1_pos]

/-- The 5 vertices of the unit regular pentagon in cyclic order. -/
noncomputable def ux : Fin 5 → ℝ
  | 0 => 1
  | 1 => c1
  | 2 => c2
  | 3 => c2
  | 4 => c1

noncomputable def uy : Fin 5 → ℝ
  | 0 => 0
  | 1 => s1
  | 2 => s2
  | 3 => -s2
  | 4 => -s1

private lemma u_unit (k : Fin 5) : ux k ^ 2 + uy k ^ 2 = 1 := by
  fin_cases k
  · simp [ux, uy]
  · exact c1_sq_add_s1_sq
  · exact c2_sq_add_s2_sq
  · simp [ux, uy]; exact c2_sq_add_s2_sq
  · simp [ux, uy]; exact c1_sq_add_s1_sq

private lemma sum_ux : ∑ k : Fin 5, ux k = 0 := by
  rw [Fin.sum_univ_five]
  simp only [ux, c1, c2]; ring

private lemma sum_uy : ∑ k : Fin 5, uy k = 0 := by
  rw [Fin.sum_univ_five]
  simp only [uy]; ring

/-- Squared distance from `(x, y)` to vertex `k` of the unit regular pentagon. -/
noncomputable def dk (x y : ℝ) (k : Fin 5) : ℝ :=
  (x - ux k) ^ 2 + (y - uy k) ^ 2

private lemma sum_dk (x y : ℝ) : ∑ k : Fin 5, dk x y k = 5 * (x ^ 2 + y ^ 2 + 1) := by
  have h : ∀ k : Fin 5, dk x y k = x ^ 2 + y ^ 2 + 1 - 2 * x * ux k - 2 * y * uy k := by
    intro k; unfold dk; linear_combination u_unit k
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ux, sum_uy]
  simp; ring

/- ### Part 2: Core 2D algebraic geometry bound (`S_off.card ≤ 3`) -/

/-- `(x, y)` lies on symmetry axis `k` iff it is orthogonal to `(-uy k, ux k)`. -/
def onAxisCoord (k : Fin 5) (z : ℝ × ℝ) : Prop :=
  -uy k * z.1 + ux k * z.2 = 0

private lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> simp

private lemma u_diff_sq_step1 (k l : Fin 5) (h : l = k + 1 ∨ k = l + 1) :
    (ux k - ux l) ^ 2 + (uy k - uy l) ^ 2 = side2 := by
  have h01 : (1 - c1) ^ 2 + (0 - s1) ^ 2 = side2 := by
    unfold side2 c1; ring_nf; rw [s1_sq, s5_sq]; ring
  have h12 : (c1 - c2) ^ 2 + (s1 - s2) ^ 2 = side2 := by
    have : (c1 - c2) ^ 2 + (s1 - s2) ^ 2 = (c1 ^ 2 + s1 ^ 2) + (c2 ^ 2 + s2 ^ 2) - 2 * c1 * c2 - 2 * (s1 * s2) := by ring
    rw [this, c1_sq_add_s1_sq, c2_sq_add_s2_sq, s1_mul_s2]; unfold c1 c2 side2; ring_nf; rw [s5_sq]; ring
  have h23 : (c2 - c2) ^ 2 + (s2 - -s2) ^ 2 = side2 := by
    ring_nf; rw [s2_sq]; unfold side2; ring
  rcases h with rfl | rfl
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ux, uy, Fin.isValue, Fin.reduceAdd] <;>
      first | linear_combination h01 | linear_combination h12 | linear_combination h23
  · rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ux, uy, Fin.isValue, Fin.reduceAdd] <;>
      first | linear_combination h01 | linear_combination h12 | linear_combination h23

private lemma u_diff_sq_step2 (k l : Fin 5) (h : l = k + 2 ∨ k = l + 2) :
    (ux k - ux l) ^ 2 + (uy k - uy l) ^ 2 = diag2 := by
  have h02 : (1 - c2) ^ 2 + (0 - s2) ^ 2 = diag2 := by
    unfold diag2 c2; ring_nf; rw [s2_sq, s5_sq]; ring
  have h13 : (c1 - c2) ^ 2 + (s1 - -s2) ^ 2 = diag2 := by
    have : (c1 - c2) ^ 2 + (s1 - -s2) ^ 2 = (c1 ^ 2 + s1 ^ 2) + (c2 ^ 2 + s2 ^ 2) - 2 * c1 * c2 + 2 * (s1 * s2) := by ring
    rw [this, c1_sq_add_s1_sq, c2_sq_add_s2_sq, s1_mul_s2]; unfold c1 c2 diag2; ring_nf; rw [s5_sq]; ring
  have h14 : (c1 - c1) ^ 2 + (s1 - -s1) ^ 2 = diag2 := by
    ring_nf; rw [s1_sq]; unfold diag2; ring
  rcases h with rfl | rfl
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ux, uy, Fin.isValue, Fin.reduceAdd] <;>
      first | linear_combination h02 | linear_combination h13 | linear_combination h14
  · rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ux, uy, Fin.isValue, Fin.reduceAdd] <;>
      first | linear_combination h02 | linear_combination h13 | linear_combination h14

private lemma u_diff_orth (i j : Fin 5) :
    (ux j - ux i) * ux (3 * (i + j)) + (uy j - uy i) * uy (3 * (i + j)) = 0 := by
  have hc1s1 : c1 ^ 2 + s1 ^ 2 = 1 := c1_sq_add_s1_sq
  have hc2s2 : c2 ^ 2 + s2 ^ 2 = 1 := c2_sq_add_s2_sq
  have h12 : (c1 - 1) * c2 - s1 * s2 = 0 := by
    rw [s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h21 : (c2 - 1) * c1 + s2 * s1 = 0 := by
    rw [mul_comm s2 s1, s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h12_1 : (c2 - c1) * c1 + (s2 - s1) * (-s1) = 0 := by
    have : (c2 - c1) * c1 + (s2 - s1) * (-s1) = c2 * c1 - (c1 ^ 2 + s1 ^ 2) + 2 * s1 ^ 2 - s1 * s2 := by ring
    rw [this, hc1s1, s1_sq, s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h12_2 : (c2 - c1) * c2 + (-s2 - s1) * s2 = 0 := by
    have : (c2 - c1) * c2 + (-s2 - s1) * s2 = (c2 ^ 2 + s2 ^ 2) - 2 * s2 ^ 2 - c1 * c2 - s1 * s2 := by ring
    rw [this, hc2s2, s2_sq, s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.reduceAdd, Fin.reduceMul, ux, uy, Fin.isValue] <;>
    first
    | linear_combination
    | linear_combination h12
    | linear_combination -h12
    | linear_combination h21
    | linear_combination -h21
    | linear_combination h12_1
    | linear_combination -h12_1
    | linear_combination h12_2
    | linear_combination -h12_2

private lemma offAxis_dk_injective {x y : ℝ}
    (hoff : ∀ k : Fin 5, ¬ onAxisCoord k (x, y)) :
    Function.Injective (dk x y) := by
  intro i j hij
  by_contra hne
  have hlin : (ux j - ux i) * x + (uy j - uy i) * y = 0 := by
    unfold dk at hij
    have hi := u_unit i; have hj := u_unit j
    linear_combination (hij - hi + hj) / 2
  set k := 3 * (i + j)
  have horth : (ux j - ux i) * ux k + (uy j - uy i) * uy k = 0 := u_diff_orth i j
  have hpos_d : 0 < (ux j - ux i) ^ 2 + (uy j - uy i) ^ 2 := by
    rw [show (ux j - ux i) ^ 2 + (uy j - uy i) ^ 2 = (ux i - ux j) ^ 2 + (uy i - uy j) ^ 2 by ring]
    have hcase : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
      revert hne; fin_cases i <;> fin_cases j <;> decide
    rcases hcase with h | h | h | h
    · rw [u_diff_sq_step1 i j (Or.inl h)]; exact side2_pos
    · rw [u_diff_sq_step1 i j (Or.inr h)]; exact side2_pos
    · rw [u_diff_sq_step2 i j (Or.inl h)]; exact diag2_pos
    · rw [u_diff_sq_step2 i j (Or.inr h)]; exact diag2_pos
  have hnz : (ux j - ux i) * (-uy k) + (uy j - uy i) * ux k ≠ 0 := by
    intro h0
    have hlag : ((ux j - ux i) * ux k + (uy j - uy i) * uy k) ^ 2 +
        ((ux j - ux i) * (-uy k) + (uy j - uy i) * ux k) ^ 2 =
        ((ux j - ux i) ^ 2 + (uy j - uy i) ^ 2) * (ux k ^ 2 + uy k ^ 2) := by ring
    rw [horth, h0, u_unit k] at hlag
    nlinarith
  have hprod : ((ux j - ux i) * (-uy k) + (uy j - uy i) * ux k) * (-uy k * x + ux k * y) = 0 := by
    linear_combination (ux k ^ 2 + uy k ^ 2) * hlin - (ux k * x + uy k * y) * horth
  exact hoff k ((mul_eq_zero.mp hprod).resolve_left hnz)

/-- Rotation of `(x, y)` by `2πk/5` with chirality `sg ∈ {+1, -1}`. -/
noncomputable def orbitPt (x y : ℝ) (sg : Bool) (k : Fin 5) : ℝ × ℝ :=
  let y' := if sg then y else -y
  (ux k * x - uy k * y', uy k * x + ux k * y')

private lemma same_chirality_dist2 (x y : ℝ) (sg : Bool) (k l : Fin 5) (hkl : k ≠ l) :
    let p := orbitPt x y sg k
    let q := orbitPt x y sg l
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (x ^ 2 + y ^ 2) * side2 ∨
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (x ^ 2 + y ^ 2) * diag2 := by
  dsimp only [orbitPt]
  set y' := if sg then y else -y
  have hy' : y' ^ 2 = y ^ 2 := by cases sg <;> simp [y']
  have hform : (ux k * x - uy k * y' - (ux l * x - uy l * y')) ^ 2 +
      (uy k * x + ux k * y' - (uy l * x + ux l * y')) ^ 2 =
      (x ^ 2 + y ^ 2) * ((ux k - ux l) ^ 2 + (uy k - uy l) ^ 2) := by
    rw [← hy']; ring
  rw [hform]
  have hcase : l = k + 1 ∨ k = l + 1 ∨ l = k + 2 ∨ k = l + 2 := by
    revert hkl; fin_cases k <;> fin_cases l <;> decide
  rcases hcase with h | h | h | h
  · left; rw [u_diff_sq_step1 k l (Or.inl h)]
  · left; rw [u_diff_sq_step1 k l (Or.inr h)]
  · right; rw [u_diff_sq_step2 k l (Or.inl h)]
  · right; rw [u_diff_sq_step2 k l (Or.inr h)]

private lemma same_chirality_step_dist2 (x y : ℝ) (sg : Bool) (k l : Fin 5) :
    let p := orbitPt x y sg k
    let q := orbitPt x y sg l
    (l = k + 1 ∨ k = l + 1 → (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (x ^ 2 + y ^ 2) * side2) ∧
    (l = k + 2 ∨ k = l + 2 → (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (x ^ 2 + y ^ 2) * diag2) := by
  dsimp only [orbitPt]
  set y' := if sg then y else -y
  have hy' : y' ^ 2 = y ^ 2 := by cases sg <;> simp [y']
  have hform : (ux k * x - uy k * y' - (ux l * x - uy l * y')) ^ 2 +
      (uy k * x + ux k * y' - (uy l * x + ux l * y')) ^ 2 =
      (x ^ 2 + y ^ 2) * ((ux k - ux l) ^ 2 + (uy k - uy l) ^ 2) := by
    rw [← hy']; ring
  rw [hform]
  exact ⟨fun h => by rw [u_diff_sq_step1 k l h], fun h => by rw [u_diff_sq_step2 k l h]⟩

private lemma u_dot_sub (k l : Fin 5) : ux k * ux l + uy k * uy l = ux (k - l) := by
  have hc1s1 := c1_sq_add_s1_sq
  have hc2s2 := c2_sq_add_s2_sq
  have h12 : c1 * c2 + s1 * s2 = c1 := by
    rw [s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h12' : c1 * c2 - s1 * s2 = c2 := by
    rw [s1_mul_s2]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h11 : c1 * c1 - s1 * s1 = c2 := by
    rw [show s1 * s1 = s1 ^ 2 by ring, s1_sq]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  have h22 : c2 * c2 - s2 * s2 = c1 := by
    rw [show s2 * s2 = s2 ^ 2 by ring, s2_sq]; unfold c1 c2; ring_nf; rw [s5_sq]; ring
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.reduceSub, ux, uy, Fin.isValue] <;>
    first
    | linear_combination
    | linear_combination hc1s1
    | linear_combination hc2s2
    | linear_combination h12
    | linear_combination h12'
    | linear_combination h11
    | linear_combination h22

private lemma u_cross_sub (k l : Fin 5) : uy k * ux l - ux k * uy l = uy (k - l) := by
  have hphi := s1_eq_phi_s2
  have h5 : 2 * s5 * s1 = (5 + s5) * s2 := by linear_combination s5 * hphi + s2 * s5_sq
  have h12 : s1 * c2 - c1 * s2 = -s1 := by unfold c1 c2; linarith
  have h12' : s1 * c2 + c1 * s2 = -s2 := by unfold c1 c2; linarith
  have h11 : 2 * s1 * c1 = s2 := by unfold c1; linarith
  have h22 : 2 * s2 * c2 = -s1 := by unfold c2; linarith
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.reduceSub, ux, uy, Fin.isValue] <;>
    first
    | linear_combination
    | linear_combination h12
    | linear_combination -h12
    | linear_combination h12'
    | linear_combination -h12'
    | linear_combination h11
    | linear_combination -h11
    | linear_combination h22
    | linear_combination -h22

private lemma opp_chirality_dist2 (x y : ℝ) (k l : Fin 5) :
    let p := orbitPt x y true k
    let q := orbitPt x y false l
    ∃ m : Fin 5, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 =
      2 * (1 - ux m) * x ^ 2 + 2 * (1 + ux m) * y ^ 2 + 4 * uy m * x * y := by
  refine ⟨k - l, ?_⟩
  simp only [orbitPt, ↓reduceIte, Bool.false_eq_true]
  have hcx := u_dot_sub k l
  have hsy := u_cross_sub k l
  have huk := u_unit k
  have hul := u_unit l
  linear_combination (x ^ 2 + y ^ 2) * huk + (x ^ 2 + y ^ 2) * hul -
    2 * (x ^ 2 - y ^ 2) * hcx + 4 * x * y * hsy

/-- Any 3 distinct elements of `Fin 5` contain both a step-1 pair and a step-2 pair. -/
private lemma fin5_three_has_both (T : Finset (Fin 5)) (hT : 3 ≤ T.card) :
    (∃ k ∈ T, ∃ l ∈ T, l = k + 1 ∨ k = l + 1) ∧
    (∃ k ∈ T, ∃ l ∈ T, l = k + 2 ∨ k = l + 2) := by
  revert T; decide

set_option maxHeartbeats 1200000 in
/-- Key algebraic lemma: if `(x, y)` lies on `(x - 1)^2 + y^2 = side2` with `y > 0`,
all `dk x y k ∈ (0, diag2)` pairwise distinct, and `r2 * M = dk x y k` for `M ∈ {side2, diag2}`,
then either it's impossible or it forces one of the two isolated points where the other
same-chirality distance and all five opposite-chirality distances miss `{dk x y j}`. -/
private lemma circle_same_chirality_analysis {x y : ℝ}
    (hcirc : (x - 1) ^ 2 + y ^ 2 = side2)
    (hy : 0 < y)
    (hlo : ∀ k : Fin 5, 0 < dk x y k)
    (hhi : ∀ k : Fin 5, dk x y k < diag2)
    (hinj : Function.Injective (dk x y))
    (hsame : (∃ k : Fin 5, (x ^ 2 + y ^ 2) * side2 = dk x y k) ∨
             (∃ k : Fin 5, (x ^ 2 + y ^ 2) * diag2 = dk x y k)) :
    (¬ (∃ k : Fin 5, (x ^ 2 + y ^ 2) * side2 = dk x y k) ∨
     ¬ (∃ k : Fin 5, (x ^ 2 + y ^ 2) * diag2 = dk x y k)) ∧
    ∀ m k : Fin 5,
      2 * (1 - ux m) * x ^ 2 + 2 * (1 + ux m) * y ^ 2 + 4 * uy m * x * y ≠ dk x y k := by
  have hr2 : x ^ 2 + y ^ 2 = 2 * x + side2 - 1 := by linarith
  have hr2_pos : 0 < x ^ 2 + y ^ 2 := by nlinarith
  have hd0 : dk x y 0 = side2 := by simp [dk, ux, uy, hcirc]
  have hd1 : dk x y 1 = 2 * x + side2 - 2 * (c1 * x + s1 * y) := by
    unfold dk; simp only [ux, uy]; linear_combination hcirc + c1_sq_add_s1_sq
  have hd2 : dk x y 2 = 2 * x + side2 - 2 * (c2 * x + s2 * y) := by
    unfold dk; simp only [ux, uy]; linear_combination hcirc + c2_sq_add_s2_sq
  have hd3 : dk x y 3 = 2 * x + side2 - 2 * (c2 * x - s2 * y) := by
    unfold dk; simp only [ux, uy]; linear_combination hcirc + c2_sq_add_s2_sq
  have hd4 : dk x y 4 = 2 * x + side2 - 2 * (c1 * x - s1 * y) := by
    unfold dk; simp only [ux, uy]; linear_combination hcirc + c1_sq_add_s1_sq
  have hx_lt : x < (s5 - 1) / 2 := by
    have h3 := hhi 3
    rw [hd3] at h3
    have hcoeff : 2 - 2 * c2 = diag2 := by unfold c2 diag2; ring
    have hkey : side2 + diag2 * x + 2 * s2 * y < diag2 := by nlinarith
    have hs2y : 0 < 2 * s2 * y := by positivity [s2_pos]
    have h1 : diag2 * x < diag2 - side2 := by linarith
    have h2 : diag2 * ((s5 - 1) / 2) = diag2 - side2 := by
      unfold diag2 side2; nlinarith [s5_sq]
    nlinarith [diag2_pos]
  have hx_gt : -0.2 < x := by
    have : 0 < 2 * x + side2 - 1 := by linarith
    unfold side2 at this; linarith [s5_lo]
  have hd0_ne_d3 : dk x y 0 ≠ dk x y 3 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have hnot_q1 : ¬ (x = c1 ∧ y = s1) := by
    rintro ⟨rfl, rfl⟩
    have h1 := hlo 1
    rw [hd1] at h1
    have hc := c1_sq_add_s1_sq
    simp only [c1, side2] at h1 hc
    nlinarith [s5_sq, s1_sq]
  -- Helper for Cases 7 & 8: diag2 * x = 2 * s2 * y forces x = c1 ∧ y = s1
  have hcase78 : diag2 * x = 2 * s2 * y → False := by
    intro heq
    have hxpos : 0 < x := by nlinarith [diag2_pos, s2_pos]
    have hquad : side2 * (x - 1) ^ 2 + diag2 ^ 2 * x ^ 2 = side2 ^ 2 := by
      have h4s2 : 4 * s2 ^ 2 = side2 := by rw [s2_sq]; unfold side2; ring
      linear_combination side2 * hcirc + (diag2 * x + 2 * s2 * y) * heq + y ^ 2 * h4s2
    have hfac : (x - c1) * ((side2 + diag2 ^ 2) * x + (3 * s5 - 5)) = 0 := by
      have hident : side2 * (x - 1) ^ 2 + diag2 ^ 2 * x ^ 2 - side2 ^ 2 =
          (x - c1) * ((side2 + diag2 ^ 2) * x + (3 * s5 - 5)) := by
        unfold side2 diag2 c1
        ring_nf
        rw [show s5 ^ 3 = s5 ^ 2 * s5 by ring, s5_sq]
        ring
      linarith
    have hpos2 : 0 < (side2 + diag2 ^ 2) * x + (3 * s5 - 5) := by
      nlinarith [side2_pos, diag2_pos, s5_lo]
    have hxc1 : x = c1 := by
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · linarith
    have hys1 : y = s1 := by
      have : 2 * s2 * y = 2 * s2 * s1 := by
        rw [← heq, hxc1]
        unfold diag2 c1
        rw [show 2 * s2 * s1 = 2 * (s1 * s2) by ring, s1_mul_s2]
        ring_nf; rw [s5_sq]; ring
      nlinarith [s2_pos]
    exact hnot_q1 ⟨hxc1, hys1⟩
  rcases hsame with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · -- Case 1: r2 * side2 = d_0 (= side2)
      rw [hd0] at hk
      have hr1 : x ^ 2 + y ^ 2 = 1 := by nlinarith [side2_pos]
      have hxc1 : x = c1 := by simp only [side2, c1] at hr2 hr1 ⊢; linarith
      have hysq : y ^ 2 = s1 ^ 2 := by rw [hxc1] at hr1; linarith [c1_sq_add_s1_sq]
      have hys1 : y = s1 := by nlinarith [s1_pos]
      exact False.elim (hnot_q1 ⟨hxc1, hys1⟩)
    · -- Case 10: r2 * side2 = d_1 (isolated valid point x ≈ -0.06552, y ≈ 0.49663)
      rw [hr2, hd1] at hk
      have hlin : side2 * x + 2 * s1 * y = (3 * s5 - 5) / 2 := by
        simp only [side2, c1] at hk ⊢; ring_nf at hk ⊢; linarith [s5_sq]
      have hquad : diag2 * (x - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * x) ^ 2 = 5 := by
        have h4s1 : 4 * s1 ^ 2 = diag2 := by rw [s1_sq]; unfold diag2; ring
        have h2sy : 2 * s1 * y = (3 * s5 - 5) / 2 - side2 * x := by linarith only [hlin]
        linear_combination diag2 * hcirc + y ^ 2 * h4s1 - (2 * s1 * y + ((3 * s5 - 5) / 2 - side2 * x)) * h2sy + side2_mul_diag2
      have hside_lo : (1.3819 : ℝ) < side2 := by unfold side2; linarith only [s5_hi]
      have hside_hi : side2 < (1.3820 : ℝ) := by unfold side2; linarith only [s5_lo]
      have hdiag_lo : (3.6180 : ℝ) < diag2 := by unfold diag2; linarith only [s5_lo]
      have hdiag_hi : diag2 < (3.6181 : ℝ) := by unfold diag2; linarith only [s5_hi]
      -- Pin x ∈ (-0.066, -0.065) using convexity of hquad on [-0.2, 0.62]!
      have hx_lo : (-0.066 : ℝ) < x := by
        by_contra hle; push Not at hle
        have hx1 : (1.066 : ℝ) ^ 2 ≤ (x - 1) ^ 2 := by nlinarith only [hle]
        have hlin2 : (0.945 : ℝ) ≤ (3 * s5 - 5) / 2 - side2 * x := by
          have : (0.066 : ℝ) * side2 ≤ -side2 * x := by nlinarith only [hle, hside_lo]
          linarith only [this, hside_lo, s5_lo]
        have hsq2 : (0.945 : ℝ) ^ 2 ≤ ((3 * s5 - 5) / 2 - side2 * x) ^ 2 := by nlinarith only [hlin2]
        have hterm1 : (3.6180 : ℝ) * (1.066 : ℝ) ^ 2 ≤ diag2 * (x - 1) ^ 2 := by nlinarith only [hdiag_lo, hx1]
        linarith only [hquad, hsq2, hterm1]
      have hx_hi : x < (-0.065 : ℝ) := by
        by_contra hge; push Not at hge
        have hq065 : diag2 * ((-0.065 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ)) ^ 2 < 5 := by
          have h1 : (3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ) < (0.945 : ℝ) := by linarith only [s5_hi, hside_hi]
          have h2 : (0 : ℝ) < (3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ) := by linarith only [s5_lo, hside_lo]
          have h3 : ((3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ)) ^ 2 < (0.945 : ℝ) ^ 2 := by nlinarith only [h1, h2]
          have h4 : diag2 * ((-0.065 : ℝ) - 1) ^ 2 < (3.6181 : ℝ) * (1.065 : ℝ) ^ 2 := by nlinarith only [hdiag_hi]
          linarith only [h3, h4]
        have hq062 : diag2 * ((0.62 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (0.62 : ℝ)) ^ 2 < 5 := by
          have h1 : (-0.01 : ℝ) < (3 * s5 - 5) / 2 - side2 * (0.62 : ℝ) := by linarith only [s5_lo, hside_hi]
          have h2 : (3 * s5 - 5) / 2 - side2 * (0.62 : ℝ) < (0.01 : ℝ) := by linarith only [s5_hi, hside_lo]
          have h3 : ((3 * s5 - 5) / 2 - side2 * (0.62 : ℝ)) ^ 2 < (0.01 : ℝ) ^ 2 := by nlinarith only [h1, h2]
          have h4 : diag2 * ((0.62 : ℝ) - 1) ^ 2 < (3.6181 : ℝ) * (0.38 : ℝ) ^ 2 := by nlinarith only [hdiag_hi]
          linarith only [h3, h4]
        have hx62 : x < 0.62 := by linarith only [hx_lt, s5_hi]
        have hconv : diag2 * (x - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * x) ^ 2 < 5 := by
          have hlam : (x - (-0.065 : ℝ)) * ((0.62 : ℝ) - x) ≥ 0 := by nlinarith only [hge, hx62]
          have hcomb : ((0.62 : ℝ) - (-0.065 : ℝ)) *
              (diag2 * (x - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * x) ^ 2 - 5) =
              ((0.62 : ℝ) - x) * (diag2 * ((-0.065 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ)) ^ 2 - 5) +
              (x - (-0.065 : ℝ)) * (diag2 * ((0.62 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (0.62 : ℝ)) ^ 2 - 5) -
              ((0.62 : ℝ) - (-0.065 : ℝ)) * (diag2 + side2 ^ 2) * ((x - (-0.065 : ℝ)) * ((0.62 : ℝ) - x)) := by ring
          have hterm1 : ((0.62 : ℝ) - x) * (diag2 * ((-0.065 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (-0.065 : ℝ)) ^ 2 - 5) < 0 :=
            mul_neg_of_pos_of_neg (by linarith only [hx62]) (by linarith only [hq065])
          have hterm2 : (x - (-0.065 : ℝ)) * (diag2 * ((0.62 : ℝ) - 1) ^ 2 + ((3 * s5 - 5) / 2 - side2 * (0.62 : ℝ)) ^ 2 - 5) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith only [hge]) (by linarith only [hq062])
          have hterm3 : 0 ≤ ((0.62 : ℝ) - (-0.065 : ℝ)) * (diag2 + side2 ^ 2) * ((x - (-0.065 : ℝ)) * ((0.62 : ℝ) - x)) := by
            have : 0 ≤ diag2 + side2 ^ 2 := by nlinarith only [hdiag_lo, hside_lo]
            nlinarith only [this, hlam]
          linarith only [hcomb, hterm1, hterm2, hterm3]
        linarith only [hquad, hconv]
      have hy_lo : (0.495 : ℝ) < y := by nlinarith only [hlin, s5_lo, s1_hi, hx_lo, hx_hi, hside_lo, hside_hi, hy]
      have hy_hi : y < (0.498 : ℝ) := by nlinarith only [hlin, s5_hi, s1_lo, hx_lo, hx_hi, hside_lo, hside_hi, hy]
      have hr2_lo : (0.249 : ℝ) < x ^ 2 + y ^ 2 := by nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
      have hr2_hi : x ^ 2 + y ^ 2 < (0.253 : ℝ) := by nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
      have hd1_b : (0.340 : ℝ) < dk x y 1 ∧ dk x y 1 < (0.354 : ℝ) := by
        rw [hd1]; unfold c1; constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi, hside_lo, hside_hi, s5_lo, s5_hi, s1_lo, s1_hi]
      have hd2_b : (0.554 : ℝ) < dk x y 2 ∧ dk x y 2 < (0.568 : ℝ) := by
        rw [hd2]; unfold c2; constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi, hside_lo, hside_hi, s5_lo, s5_hi, s2_lo, s2_hi]
      have hd3_b : (1.720 : ℝ) < dk x y 3 ∧ dk x y 3 < (1.737 : ℝ) := by
        rw [hd3]; unfold c2; constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi, hside_lo, hside_hi, s5_lo, s5_hi, s2_lo, s2_hi]
      have hd4_b : (2.226 : ℝ) < dk x y 4 ∧ dk x y 4 < (2.246 : ℝ) := by
        rw [hd4]; unfold c1; constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi, hside_lo, hside_hi, s5_lo, s5_hi, s1_lo, s1_hi]
      constructor
      · right; rintro ⟨j, hj⟩
        have hdiag_b : (0.900 : ℝ) < (x ^ 2 + y ^ 2) * diag2 ∧ (x ^ 2 + y ^ 2) * diag2 < (0.916 : ℝ) := by
          constructor <;> nlinarith only [hr2_lo, hr2_hi, hdiag_lo, hdiag_hi]
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hj, hd0, hside_lo, hside_hi, hdiag_b.1, hdiag_b.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
      · intro m j hmj
        rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · -- m = 0: ref ≈ 0.9866
          simp only [ux, uy] at hmj
          have hb : (0.980 : ℝ) < 2 * (1 - 1) * x ^ 2 + 2 * (1 + 1) * y ^ 2 + 4 * 0 * x * y ∧
              2 * (1 - 1) * x ^ 2 + 2 * (1 + 1) * y ^ 2 + 4 * 0 * x * y < (0.993 : ℝ) := by
            constructor <;> nlinarith only [hy_lo, hy_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 1: ref ≈ 0.5279
          simp only [ux, uy] at hmj
          have hb : (0.519 : ℝ) < 2 * (1 - c1) * x ^ 2 + 2 * (1 + c1) * y ^ 2 + 4 * s1 * x * y ∧
              2 * (1 - c1) * x ^ 2 + 2 * (1 + c1) * y ^ 2 + 4 * s1 * x * y < (0.537 : ℝ) := by
            unfold c1
            have hx2 : (0.004225 : ℝ) < x ^ 2 ∧ x ^ 2 < (0.004356 : ℝ) := by constructor <;> nlinarith only [hx_lo, hx_hi]
            have hy2 : (0.245025 : ℝ) < y ^ 2 ∧ y ^ 2 < (0.248004 : ℝ) := by constructor <;> nlinarith only [hy_lo, hy_hi]
            have hxy : (-0.032868 : ℝ) < x * y ∧ x * y < (-0.032175 : ℝ) := by constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
            constructor <;> nlinarith only [hx2.1, hx2.2, hy2.1, hy2.2, hxy.1, hxy.2, s5_lo, s5_hi, s1_lo, s1_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 2: ref ≈ 0.0332
          simp only [ux, uy] at hmj
          have hb : 2 * (1 - c2) * x ^ 2 + 2 * (1 + c2) * y ^ 2 + 4 * s2 * x * y < (0.045 : ℝ) := by
            unfold c2
            have hx2 : x ^ 2 < (0.004356 : ℝ) := by nlinarith only [hx_lo, hx_hi]
            have hy2 : y ^ 2 < (0.248004 : ℝ) := by nlinarith only [hy_lo, hy_hi]
            have hxy : x * y < (-0.032175 : ℝ) := by nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
            nlinarith only [hx2, hy2, hxy, s5_lo, s5_hi, s2_lo, s2_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 3: ref ≈ 0.1862
          simp only [ux, uy] at hmj
          have hb : 2 * (1 - c2) * x ^ 2 + 2 * (1 + c2) * y ^ 2 + 4 * (-s2) * x * y < (0.200 : ℝ) := by
            unfold c2
            have hx2 : x ^ 2 < (0.004356 : ℝ) := by nlinarith only [hx_lo, hx_hi]
            have hy2 : y ^ 2 < (0.248004 : ℝ) := by nlinarith only [hy_lo, hy_hi]
            have hxy : (-0.032868 : ℝ) < x * y := by nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
            nlinarith only [hx2, hy2, hxy, s5_lo, s5_hi, s2_lo, s2_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 4: ref ≈ 0.7754
          simp only [ux, uy] at hmj
          have hb : (0.766 : ℝ) < 2 * (1 - c1) * x ^ 2 + 2 * (1 + c1) * y ^ 2 + 4 * (-s1) * x * y ∧
              2 * (1 - c1) * x ^ 2 + 2 * (1 + c1) * y ^ 2 + 4 * (-s1) * x * y < (0.785 : ℝ) := by
            unfold c1
            have hx2 : (0.004225 : ℝ) < x ^ 2 ∧ x ^ 2 < (0.004356 : ℝ) := by constructor <;> nlinarith only [hx_lo, hx_hi]
            have hy2 : (0.245025 : ℝ) < y ^ 2 ∧ y ^ 2 < (0.248004 : ℝ) := by constructor <;> nlinarith only [hy_lo, hy_hi]
            have hxy : (-0.032868 : ℝ) < x * y ∧ x * y < (-0.032175 : ℝ) := by constructor <;> nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
            constructor <;> nlinarith only [hx2.1, hx2.2, hy2.1, hy2.2, hxy.1, hxy.2, s5_lo, s5_hi, s1_lo, s1_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
    · -- Case 3: r2 * side2 = d_2 (tangent at (c1, s1))
      rw [hr2, hd2] at hk
      have hlin : 2 * s2 * y = ((3 * s5 - 5) / 2) * (1 + x) := by
        simp only [side2, c2] at hk ⊢; ring_nf at hk ⊢; linarith [s5_sq]
      have h4s2 : 4 * s2 ^ 2 = side2 := by rw [s2_sq]; unfold side2; ring
      have hsq0 : (20 - 8 * s5) * (x - c1) ^ 2 = 0 := by
        have h1 : side2 * ((x - 1) ^ 2 - side2) + (((3 * s5 - 5) / 2) * (1 + x)) ^ 2 = 0 := by
          linear_combination side2 * hcirc + y ^ 2 * h4s2 -
            (2 * s2 * y + ((3 * s5 - 5) / 2) * (1 + x)) * hlin
        have h2 : side2 * ((x - 1) ^ 2 - side2) + (((3 * s5 - 5) / 2) * (1 + x)) ^ 2 =
            (20 - 8 * s5) * (x - c1) ^ 2 := by
          unfold side2 c1; ring_nf; rw [show s5 ^ 3 = s5 * s5 ^ 2 by ring, s5_sq]; ring
        linarith
      have hxc1 : x = c1 := by
        have hpos : 0 < 20 - 8 * s5 := by linarith [s5_hi]
        have hsq : (x - c1) ^ 2 = 0 := by nlinarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hys1 : y = s1 := by
        have : 2 * s2 * y = 2 * s2 * s1 := by
          rw [hlin, hxc1]; unfold c1
          rw [show 2 * s2 * s1 = 2 * (s1 * s2) by ring, s1_mul_s2]
          ring_nf; rw [s5_sq]; ring
        nlinarith [s2_pos]
      exact False.elim (hnot_q1 ⟨hxc1, hys1⟩)
    · -- Case 4: r2 * side2 = d_3 (forces y < 0)
      rw [hr2, hd3] at hk
      have hlin : 2 * s2 * y = ((5 - 3 * s5) / 2) * (1 + x) := by
        simp only [side2, c2] at hk ⊢; nlinarith [s5_sq]
      have hneg : ((5 - 3 * s5) / 2) * (1 + x) < 0 := by nlinarith [s5_lo]
      have hpos : 0 < 2 * s2 * y := by positivity [s2_pos]
      linarith
    · -- Case 2: r2 * side2 = d_4 (forces y < 0)
      rw [hr2, hd4] at hk
      have hlin : 2 * s1 * y = side2 * (x - (s5 - 1) / 2) := by
        simp only [side2, c1] at hk ⊢; nlinarith [s5_sq]
      have hneg : side2 * (x - (s5 - 1) / 2) < 0 := by nlinarith [side2_pos]
      have hpos : 0 < 2 * s1 * y := by positivity [s1_pos]
      linarith
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · -- Case 9: r2 * diag2 = d_0 (= side2), exact point x = 0, y = (s5 - 1)/2
      rw [hd0] at hk
      have hr2_val : x ^ 2 + y ^ 2 = (3 - s5) / 2 := by
        have : ((3 - s5) / 2) * diag2 = side2 := by unfold side2 diag2; nlinarith [s5_sq]
        nlinarith [diag2_pos]
      have hx0 : x = 0 := by unfold side2 at hr2; linarith
      have hy_val : y = (s5 - 1) / 2 := by
        have hysq : y ^ 2 = ((s5 - 1) / 2) ^ 2 := by
          rw [hx0] at hr2_val; nlinarith [s5_sq]
        nlinarith [s5_lo]
      subst hx0; subst hy_val
      have hside_lo : (1.3819 : ℝ) < side2 := by unfold side2; linarith [s5_hi]
      have hside_hi : side2 < (1.3820 : ℝ) := by unfold side2; linarith [s5_lo]
      have hd1_b : (0.205 : ℝ) < dk 0 ((s5 - 1) / 2) 1 ∧ dk 0 ((s5 - 1) / 2) 1 < (0.208 : ℝ) := by
        rw [hd1]; constructor <;> nlinarith [s5_lo, s5_hi, s1_lo, s1_hi]
      have hd2_b : (0.654 : ℝ) < dk 0 ((s5 - 1) / 2) 2 ∧ dk 0 ((s5 - 1) / 2) 2 < (0.657 : ℝ) := by
        rw [hd2]; constructor <;> nlinarith [s5_lo, s5_hi, s2_lo, s2_hi]
      have hd3_b : (2.106 : ℝ) < dk 0 ((s5 - 1) / 2) 3 ∧ dk 0 ((s5 - 1) / 2) 3 < (2.111 : ℝ) := by
        rw [hd3]; constructor <;> nlinarith [s5_lo, s5_hi, s2_lo, s2_hi]
      have hd4_b : (2.555 : ℝ) < dk 0 ((s5 - 1) / 2) 4 ∧ dk 0 ((s5 - 1) / 2) 4 < (2.560 : ℝ) := by
        rw [hd4]; constructor <;> nlinarith [s5_lo, s5_hi, s1_lo, s1_hi]
      constructor
      · left; rintro ⟨j, hj⟩
        have hb : (0.526 : ℝ) < (0 ^ 2 + ((s5 - 1) / 2) ^ 2) * side2 ∧
            (0 ^ 2 + ((s5 - 1) / 2) ^ 2) * side2 < (0.530 : ℝ) := by
          rw [hr2_val]; constructor <;> nlinarith [s5_lo, s5_hi]
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
      · intro m j hmj
        rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · -- m = 0: ref ≈ 1.5279
          simp only [ux, uy] at hmj
          have hb : (1.525 : ℝ) < 2 * (1 - 1) * 0 ^ 2 + 2 * (1 + 1) * ((s5 - 1) / 2) ^ 2 + 4 * 0 * 0 * ((s5 - 1) / 2) ∧
              2 * (1 - 1) * 0 ^ 2 + 2 * (1 + 1) * ((s5 - 1) / 2) ^ 2 + 4 * 0 * 0 * ((s5 - 1) / 2) < (1.531 : ℝ) := by
            constructor <;> nlinarith only [s5_lo, s5_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 1: ref = 1.0
          simp only [ux, uy] at hmj
          have hb : (0.998 : ℝ) < 2 * (1 - c1) * 0 ^ 2 + 2 * (1 + c1) * ((s5 - 1) / 2) ^ 2 + 4 * s1 * 0 * ((s5 - 1) / 2) ∧
              2 * (1 - c1) * 0 ^ 2 + 2 * (1 + c1) * ((s5 - 1) / 2) ^ 2 + 4 * s1 * 0 * ((s5 - 1) / 2) < (1.002 : ℝ) := by
            unfold c1; constructor <;> nlinarith only [s5_lo, s5_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 2: ref ≈ 0.1459
          simp only [ux, uy] at hmj
          have hb : 2 * (1 - c2) * 0 ^ 2 + 2 * (1 + c2) * ((s5 - 1) / 2) ^ 2 + 4 * s2 * 0 * ((s5 - 1) / 2) < (0.150 : ℝ) := by
            unfold c2; nlinarith only [s5_lo, s5_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 3: ref ≈ 0.1459
          simp only [ux, uy] at hmj
          have hb : 2 * (1 - c2) * 0 ^ 2 + 2 * (1 + c2) * ((s5 - 1) / 2) ^ 2 + 4 * (-s2) * 0 * ((s5 - 1) / 2) < (0.150 : ℝ) := by
            unfold c2; nlinarith only [s5_lo, s5_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
        · -- m = 4: ref = 1.0
          simp only [ux, uy] at hmj
          have hb : (0.998 : ℝ) < 2 * (1 - c1) * 0 ^ 2 + 2 * (1 + c1) * ((s5 - 1) / 2) ^ 2 + 4 * (-s1) * 0 * ((s5 - 1) / 2) ∧
              2 * (1 - c1) * 0 ^ 2 + 2 * (1 + c1) * ((s5 - 1) / 2) ^ 2 + 4 * (-s1) * 0 * ((s5 - 1) / 2) < (1.002 : ℝ) := by
            unfold c1; constructor <;> nlinarith only [s5_lo, s5_hi]
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hmj, hd0, hside_lo, hside_hi, hb.1, hb.2, hd1_b.1, hd1_b.2, hd2_b.1, hd2_b.2, hd3_b.1, hd3_b.2, hd4_b.1, hd4_b.2]
    · -- Case 5: r2 * diag2 = d_1 -> d_3 = d_0
      rw [hr2, hd1] at hk
      have hzero : ((1 + s5) / 2) * (diag2 * x + 2 * s2 * y) = 0 := by
        simp only [side2, diag2, c1] at hk ⊢
        nlinarith [s5_sq, s1_eq_phi_s2]
      have hd30 : diag2 * x + 2 * s2 * y = 0 := by nlinarith [s5_pos]
      exfalso; apply hd0_ne_d3
      rw [hd0, hd3]; simp only [c2, diag2] at hd30 ⊢; linarith
    · -- Case 6: r2 * diag2 = d_2 -> d_3 = d_0
      rw [hr2, hd2] at hk
      have hd30 : diag2 * x + 2 * s2 * y = 0 := by
        simp only [side2, diag2, c2] at hk ⊢; nlinarith [s5_sq]
      exfalso; apply hd0_ne_d3
      rw [hd0, hd3]; simp only [c2, diag2] at hd30 ⊢; linarith
    · -- Case 7: r2 * diag2 = d_3
      rw [hr2, hd3] at hk
      have heq : diag2 * x = 2 * s2 * y := by
        simp only [side2, diag2, c2] at hk ⊢; nlinarith [s5_sq]
      exact False.elim (hcase78 heq)
    · -- Case 8: r2 * diag2 = d_4
      rw [hr2, hd4] at hk
      have hzero : ((1 + s5) / 2) * (diag2 * x - 2 * s2 * y) = 0 := by
        simp only [side2, diag2, c1] at hk ⊢
        nlinarith [s5_sq, s1_eq_phi_s2]
      have heq : diag2 * x = 2 * s2 * y := by nlinarith [s5_pos]
      exact False.elim (hcase78 heq)

/- ### Part 3: Orthonormal frame for a regular pentagon in `ℝ²` and main bound -/

/-- Any vector `w : ℝ²` expands in an orthonormal pair `(e1, e2)`. -/
private lemma r2_orthonormal_expand {e1 e2 : ℝ²}
    (he1 : ⟪e1, e1⟫_ℝ = 1) (he2 : ⟪e2, e2⟫_ℝ = 1) (h12 : ⟪e1, e2⟫_ℝ = 0) (w : ℝ²) :
    w = ⟪w, e1⟫_ℝ • e1 + ⟪w, e2⟫_ℝ • e2 := by
  have hi : ∀ u v : ℝ², ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  rw [hi] at he1 he2 h12
  have hdet : (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 = 1 := by
    linear_combination (e2 0 ^ 2 + e2 1 ^ 2) * he1 + he2 - (e1 0 * e2 0 + e1 1 * e2 1) * h12
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · have he20 : e2 0 = -e1 1 := by linear_combination -e2 0 * he1 + e1 0 * h12 - e1 1 * hd
    have he21 : e2 1 = e1 0 := by linear_combination -e2 1 * he1 + e1 1 * h12 + e1 0 * hd
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi]
    rcases hfin2 i with rfl | rfl
    · rw [he20, he21]; linear_combination -w 0 * he1
    · rw [he20, he21]; linear_combination -w 1 * he1
  · have he20 : e2 0 = e1 1 := by linear_combination -e2 0 * he1 + e1 0 * h12 - e1 1 * hd
    have he21 : e2 1 = -e1 0 := by linear_combination -e2 1 * he1 + e1 1 * h12 + e1 0 * hd
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi]
    rcases hfin2 i with rfl | rfl
    · rw [he20, he21]; linear_combination -w 0 * he1
    · rw [he20, he21]; linear_combination -w 1 * he1

set_option maxHeartbeats 1200000 in
private lemma main_reg_pent :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro A S hNT hSA p hpA hpS hpInj s hs a ha0 haEq hdist D hDcard hD01 hSp hSS haD
  dsimp only at hdist
  have ha_lt1 : a < 1 := (hD01 a haD).2
  have ha_val : a = (3 - s5) / 2 := by
    have h1 : (2 * a - 3) ^ 2 = s5 ^ 2 := by rw [s5_sq]; nlinarith
    nlinarith [s5_pos]
  -- Cyclic ordering q of the pentagon vertices: q k = p (2 * k)
  let q : Fin 5 → ℝ² := fun k => p (k + k)
  have hqA : ∀ k, q k ∈ A := fun k => hpA (k + k)
  have hqS : ∀ k, q k ∉ S := fun k => hpS (k + k)
  have hq_dist : ∀ k l : Fin 5,
      s * dist (q k) (q l) ^ 2 =
        if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1 := by
    intro k l
    have h := (hdist (k + k) (l + l)).symm
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
      simp [q] at h ⊢ <;> exact h
  -- Centroid O and centered vertices v k = q k - O
  let O : ℝ² := (1 / 5 : ℝ) • ∑ k : Fin 5, q k
  let v : Fin 5 → ℝ² := fun k => q k - O
  have hv_sum : ∑ k : Fin 5, v k = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, O]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hR2_pos : 0 < 1 / (s * diag2) := by positivity [diag2_pos]
  set R : ℝ := Real.sqrt (1 / (s * diag2))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = 1 / (s * diag2) := Real.sq_sqrt hR2_pos.le
  have hsR2 : s * R ^ 2 = 1 / diag2 := by rw [hR_sq]; field_simp
  have ha_diag : a * diag2 = side2 := by rw [ha_val]; unfold side2 diag2; nlinarith [s5_sq]
  have hv_diff_sq : ∀ k l : Fin 5,
      ‖v k - v l‖ ^ 2 =
        if k = l then 0 else if l = k + 1 ∨ k = l + 1 then R ^ 2 * side2 else R ^ 2 * diag2 := by
    intro k l
    have h1 : ‖v k - v l‖ ^ 2 = dist (q k) (q l) ^ 2 := by
      simp [v, dist_eq_norm]
    rw [h1]
    have h2 := hq_dist k l
    split_ifs at h2 ⊢
    · nlinarith
    · have : s * (R ^ 2 * side2) = a := by
        calc s * (R ^ 2 * side2) = (s * R ^ 2) * side2 := by ring
          _ = side2 / diag2 := by rw [hsR2]; ring
          _ = a := by rw [← ha_diag]; field_simp [diag2_pos.ne']
      nlinarith
    · have : s * (R ^ 2 * diag2) = 1 := by
        calc s * (R ^ 2 * diag2) = (s * R ^ 2) * diag2 := by ring
          _ = 1 := by rw [hsR2]; field_simp [diag2_pos.ne']
      nlinarith
  have hv_norm_sq : ∀ k : Fin 5, ‖v k‖ ^ 2 = R ^ 2 := by
    have hsum_eq : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 5 * ‖v k‖ ^ 2 + ∑ l : Fin 5, ‖v l‖ ^ 2 := by
      intro k
      have hterm : ∀ l : Fin 5, ‖v k - v l‖ ^ 2 = ‖v k‖ ^ 2 + ‖v l‖ ^ 2 - 2 * ⟪v k, v l⟫_ℝ := by
        intro l; rw [norm_sub_sq_real]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
        ← Finset.mul_sum, ← inner_sum, hv_sum, inner_zero_right, mul_zero, sub_zero]
      norm_num
    have hsum_val : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * R ^ 2 := by
      intro k
      simp_rw [hv_diff_sq]
      have hsd : side2 + diag2 = 5 := by unfold side2 diag2; ring
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Fin.sum_univ_five, Fin.reduceAdd, Fin.reduceEq, or_self, or_true, true_or,
          ↓reduceIte]; linear_combination 2 * R ^ 2 * hsd)
    have htot : ∑ l : Fin 5, ‖v l‖ ^ 2 = 5 * R ^ 2 := by
      have h1 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 50 * R ^ 2 := by
        simp [hsum_val]; ring
      have h2 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * ∑ l : Fin 5, ‖v l‖ ^ 2 := by
        simp_rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        norm_num; ring
      linarith
    intro k
    have := hsum_eq k
    rw [hsum_val k, htot] at this
    linarith
  have hv_inner : ∀ k l : Fin 5,
      ⟪v k, v l⟫_ℝ =
        if k = l then R ^ 2 else if l = k + 1 ∨ k = l + 1 then R ^ 2 * c1 else R ^ 2 * c2 := by
    intro k l
    have hsub := norm_sub_sq_real (v k) (v l)
    rw [hv_norm_sq k, hv_norm_sq l, hv_diff_sq k l] at hsub
    have hc1 : 1 - side2 / 2 = c1 := by unfold side2 c1; ring
    have hc2 : 1 - diag2 / 2 = c2 := by unfold diag2 c2; ring
    split_ifs at hsub ⊢ <;> nlinarith
  -- Construct an orthonormal basis (e1, e2) from any vertex rotation & sign
  have mk_frame : ∀ (k0 : Fin 5) (flip : Bool),
      ∃ (e1 e2 : ℝ²), ⟪e1, e1⟫_ℝ = 1 ∧ ⟪e2, e2⟫_ℝ = 1 ∧ ⟪e1, e2⟫_ℝ = 0 ∧
        ∀ k : Fin 5,
          let qk := if flip then q (k0 - k) else q (k0 + k)
          ⟪qk - O, e1⟫_ℝ = R * ux k ∧ ⟪qk - O, e2⟫_ℝ = R * uy k := by
    intro k0 flip
    let w : Fin 5 → ℝ² := fun k => if flip then v (k0 - k) else v (k0 + k)
    have hw_inner : ∀ k l : Fin 5,
        ⟪w k, w l⟫_ℝ =
          if k = l then R ^ 2 else if l = k + 1 ∨ k = l + 1 then R ^ 2 * c1 else R ^ 2 * c2 := by
      intro k l
      cases flip
      · simp only [w, Bool.false_eq_true, ↓reduceIte, hv_inner]
        have h1 : (k0 + k = k0 + l) ↔ k = l := add_right_inj k0
        have h2 : (k0 + l = k0 + k + 1 ∨ k0 + k = k0 + l + 1) ↔ (l = k + 1 ∨ k = l + 1) := by
          simp only [add_assoc, add_right_inj]
        simp only [h1, h2]
      · simp only [w, ↓reduceIte, hv_inner]
        have h1 : (k0 - k = k0 - l) ↔ k = l := sub_right_inj
        have h2 : (k0 - l = k0 - k + 1 ∨ k0 - k = k0 - l + 1) ↔ (l = k + 1 ∨ k = l + 1) := by
          revert k0 k l; decide
        simp only [h1, h2]
    let e1 : ℝ² := (1 / R) • w 0
    let e2 : ℝ² := (1 / (R * s1)) • (w 1 - c1 • w 0)
    have h00 : ⟪w 0, w 0⟫_ℝ = R ^ 2 := by simpa using hw_inner 0 0
    have h11 : ⟪w 1, w 1⟫_ℝ = R ^ 2 := by simpa using hw_inner 1 1
    have h01 : ⟪w 0, w 1⟫_ℝ = R ^ 2 * c1 := by simpa using hw_inner 0 1
    have h10 : ⟪w 1, w 0⟫_ℝ = R ^ 2 * c1 := by rw [real_inner_comm]; exact h01
    have he1 : ⟪e1, e1⟫_ℝ = 1 := by
      simp only [e1, real_inner_smul_left, real_inner_smul_right, h00]
      field_simp [hR_pos.ne']
    have h12 : ⟪e1, e2⟫_ℝ = 0 := by
      simp only [e1, e2, real_inner_smul_left, real_inner_smul_right, inner_sub_right, h01, h00]
      ring
    have he2 : ⟪e2, e2⟫_ℝ = 1 := by
      simp only [e2, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        h11, h10, h01, h00]
      have hcs := c1_sq_add_s1_sq
      field_simp [hR_pos.ne', s1_pos.ne']
      nlinarith
    refine ⟨e1, e2, he1, he2, h12, fun k => ?_⟩
    dsimp only
    have hqk : (if flip then q (k0 - k) else q (k0 + k)) - O = w k := by
      cases flip <;> simp [w, v]
    rw [hqk]
    have h20 : ⟪w 2, w 0⟫_ℝ = R ^ 2 * c2 := by simpa using hw_inner 2 0
    have h30 : ⟪w 3, w 0⟫_ℝ = R ^ 2 * c2 := by simpa using hw_inner 3 0
    have h40 : ⟪w 4, w 0⟫_ℝ = R ^ 2 * c1 := by simpa using hw_inner 4 0
    have h21 : ⟪w 2, w 1⟫_ℝ = R ^ 2 * c1 := by simpa using hw_inner 2 1
    have h31 : ⟪w 3, w 1⟫_ℝ = R ^ 2 * c2 := by simpa using hw_inner 3 1
    have h41 : ⟪w 4, w 1⟫_ℝ = R ^ 2 * c2 := by simpa using hw_inner 4 1
    have hke1 : ⟪w k, e1⟫_ℝ = R * ux k := by
      simp only [e1, real_inner_smul_right]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · simp only [ux]; rw [h00]; field_simp [hR_pos.ne']
      · simp only [ux]; rw [h10]; field_simp [hR_pos.ne']
      · simp only [ux]; rw [h20]; field_simp [hR_pos.ne']
      · simp only [ux]; rw [h30]; field_simp [hR_pos.ne']
      · simp only [ux]; rw [h40]; field_simp [hR_pos.ne']
    have hke2 : ⟪w k, e2⟫_ℝ = R * uy k := by
      simp only [e2, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · simp only [uy]; rw [h01, h00]; ring
      · simp only [uy]; rw [h11, h10]; field_simp [hR_pos.ne', s1_pos.ne']; nlinarith [c1_sq_add_s1_sq]
      · simp only [uy]; rw [h21, h20]; field_simp [hR_pos.ne', s1_pos.ne']; unfold c1 c2; nlinarith [s5_sq, s1_mul_s2]
      · simp only [uy]; rw [h31, h30]; field_simp [hR_pos.ne', s1_pos.ne']; unfold c1 c2; nlinarith [s5_sq, s1_mul_s2]
      · simp only [uy]; rw [h41, h40]; field_simp [hR_pos.ne', s1_pos.ne']; unfold c1 c2; nlinarith [s5_sq, s1_sq]
    exact ⟨hke1, hke2⟩
  -- Define on-axis predicate directly via O and q k (frame-independent)
  let onAxis (k : Fin 5) (z : ℝ²) : Prop := ∃ t : ℝ, z - O = t • (q k - O)
  let S_axis := S.filter (fun z => ∃ k : Fin 5, onAxis k z)
  let S_off := S.filter (fun z => ¬ ∃ k : Fin 5, onAxis k z)
  have hS_split : S.card = S_axis.card + S_off.card := by
    simpa [S_axis, S_off] using (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun z => ∃ k : Fin 5, onAxis k z)).symm
  -- Step 1: Each axis contains at most 1 point of S by NonTrilinear A
  have haxis_le1 : ∀ k : Fin 5, (S.filter (fun z => onAxis k z)).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter] at hz1 hz2
    by_contra hne
    obtain ⟨t1, ht1⟩ := hz1.2
    obtain ⟨t2, ht2⟩ := hz2.2
    have hqne1 : q k ≠ z1 := fun h => hqS k (h ▸ hz1.1)
    have hqne2 : q k ≠ z2 := fun h => hqS k (h ▸ hz2.1)
    have hcol : Collinear ℝ ({q k, z1, z2} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨O, q k - O, ?_⟩
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨t1, by simp [← ht1]⟩
      · exact ⟨t2, by simp [← ht2]⟩
    exact hNT (hqA k) (hSA hz1.1) (hSA hz2.1) hqne1 hne hqne2 hcol
  have hS_axis_le : S_axis.card ≤ 5 := by
    have hsub : S_axis ⊆ Finset.univ.biUnion (fun k : Fin 5 => S.filter (fun z => onAxis k z)) := by
      intro z hz
      simp only [S_axis, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨hzS, k, hk⟩ := hz
      exact ⟨k, hzS, hk⟩
    calc S_axis.card
        ≤ (Finset.univ.biUnion (fun k : Fin 5 => S.filter (fun z => onAxis k z))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k : Fin 5, (S.filter (fun z => onAxis k z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin 5, 1 := Finset.sum_le_sum (fun k _ => haxis_le1 k)
      _ = 5 := by simp
  -- Step 2: Prove S_off.card ≤ 3
  have hS_off_le : S_off.card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have hne_off : S_off.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z0, hz0⟩ := hne_off
    have hz0S : z0 ∈ S := (Finset.mem_filter.mp hz0).1
    have hz0off : ∀ k : Fin 5, ¬ onAxis k z0 := by
      have := (Finset.mem_filter.mp hz0).2; push Not at this; exact this
    -- Pick a temporary frame to prove z0 has all 5 distances distinct, hence one equals a
    obtain ⟨e1_0, e2_0, he1_0, he2_0, h12_0, hq0⟩ := mk_frame 0 false
    have hdist_coord : ∀ (e1 e2 : ℝ²), ⟪e1, e1⟫_ℝ = 1 → ⟪e2, e2⟫_ℝ = 1 → ⟪e1, e2⟫_ℝ = 0 →
        ∀ z1 z2 : ℝ²,
          s * dist z1 z2 ^ 2 * diag2 =
            (⟪z1 - O, e1⟫_ℝ / R - ⟪z2 - O, e1⟫_ℝ / R) ^ 2 +
            (⟪z1 - O, e2⟫_ℝ / R - ⟪z2 - O, e2⟫_ℝ / R) ^ 2 := by
      intro e1 e2 he1 he2 h12 z1 z2
      have h1 := r2_orthonormal_expand he1 he2 h12 (z1 - O)
      have h2 := r2_orthonormal_expand he1 he2 h12 (z2 - O)
      have hdiff : z1 - z2 = (⟪z1 - O, e1⟫_ℝ - ⟪z2 - O, e1⟫_ℝ) • e1 +
          (⟪z1 - O, e2⟫_ℝ - ⟪z2 - O, e2⟫_ℝ) • e2 := by
        have hsub : z1 - z2 = (z1 - O) - (z2 - O) := by abel
        conv_lhs => rw [hsub, h1, h2]
        module
      have hnsq : dist z1 z2 ^ 2 = (⟪z1 - O, e1⟫_ℝ - ⟪z2 - O, e1⟫_ℝ) ^ 2 +
          (⟪z1 - O, e2⟫_ℝ - ⟪z2 - O, e2⟫_ℝ) ^ 2 := by
        have hn1 : ‖e1‖ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq] at he1; exact he1
        have hn2 : ‖e2‖ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq] at he2; exact he2
        rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_smul, norm_smul,
          real_inner_smul_left, real_inner_smul_right, h12, mul_zero, mul_zero,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hn1, hn2]
        ring
      rw [hnsq]
      have hsR : s * diag2 = 1 / R ^ 2 := by rw [hR_sq]; field_simp [hs.ne', diag2_pos.ne']
      calc s * ((⟪z1 - O, e1⟫_ℝ - ⟪z2 - O, e1⟫_ℝ) ^ 2 + (⟪z1 - O, e2⟫_ℝ - ⟪z2 - O, e2⟫_ℝ) ^ 2) * diag2
          = (s * diag2) * ((⟪z1 - O, e1⟫_ℝ - ⟪z2 - O, e1⟫_ℝ) ^ 2 + (⟪z1 - O, e2⟫_ℝ - ⟪z2 - O, e2⟫_ℝ) ^ 2) := by ring
        _ = _ := by rw [hsR]; field_simp [hR_pos.ne']
    have honAxis_iff : ∀ (k0 : Fin 5) (flip : Bool) (e1 e2 : ℝ²),
        ⟪e1, e1⟫_ℝ = 1 → ⟪e2, e2⟫_ℝ = 1 → ⟪e1, e2⟫_ℝ = 0 →
        (∀ k : Fin 5, let qk := if flip then q (k0 - k) else q (k0 + k)
          ⟪qk - O, e1⟫_ℝ = R * ux k ∧ ⟪qk - O, e2⟫_ℝ = R * uy k) →
        ∀ k : Fin 5, ∀ z : ℝ²,
          onAxisCoord k (⟪z - O, e1⟫_ℝ / R, ⟪z - O, e2⟫_ℝ / R) ↔
          onAxis (if flip then k0 - k else k0 + k) z := by
      intro k0 flip e1 e2 he1 he2 h12 hq k z
      set qk := if flip then q (k0 - k) else q (k0 + k)
      have hqk_eq : q (if flip then k0 - k else k0 + k) = qk := by cases flip <;> rfl
      have hqke1 := (hq k).1
      have hqke2 := (hq k).2
      have hqk_exp := r2_orthonormal_expand he1 he2 h12 (qk - O)
      rw [hqke1, hqke2] at hqk_exp
      have hz_exp := r2_orthonormal_expand he1 he2 h12 (z - O)
      set x := ⟪z - O, e1⟫_ℝ / R
      set y := ⟪z - O, e2⟫_ℝ / R
      have hx' : ⟪z - O, e1⟫_ℝ = R * x := by simp [x]; field_simp [hR_pos.ne']
      have hy' : ⟪z - O, e2⟫_ℝ = R * y := by simp [y]; field_simp [hR_pos.ne']
      constructor
      · intro hon
        unfold onAxisCoord at hon
        refine ⟨ux k * x + uy k * y, ?_⟩
        rw [hqk_eq, hz_exp, hqk_exp, hx', hy']
        have hu := u_unit k
        have h1 : R * x = (ux k * x + uy k * y) * (R * ux k) := by
          linear_combination -R * x * hu - R * uy k * hon
        have h2 : R * y = (ux k * x + uy k * y) * (R * uy k) := by
          linear_combination -R * y * hu + R * ux k * hon
        rw [smul_add, smul_smul, smul_smul, ← h1, ← h2]
      · rintro ⟨t, ht⟩
        unfold onAxisCoord
        rw [hqk_eq] at ht
        have h1 : ⟪z - O, e1⟫_ℝ = t * (R * ux k) := by
          rw [ht, real_inner_smul_left, hqke1]
        have h2 : ⟪z - O, e2⟫_ℝ = t * (R * uy k) := by
          rw [ht, real_inner_smul_left, hqke2]
        have hx1 : x = t * ux k := by simp [x, h1]; field_simp [hR_pos.ne']
        have hy1 : y = t * uy k := by simp [y, h2]; field_simp [hR_pos.ne']
        rw [hx1, hy1]; ring
    -- First show ∃ k0, s * dist (q k0) z0 ^ 2 = a
    have hex_k0 : ∃ k0 : Fin 5, s * dist (q k0) z0 ^ 2 = a := by
      have hoff0 : ∀ k : Fin 5, ¬ onAxisCoord k (⟪z0 - O, e1_0⟫_ℝ / R, ⟪z0 - O, e2_0⟫_ℝ / R) := by
        intro k hk
        have := (honAxis_iff 0 false e1_0 e2_0 he1_0 he2_0 h12_0 hq0 k z0).mp hk
        exact hz0off _ this
      have hinj0 := offAxis_dk_injective hoff0
      have hdk_eq : ∀ k : Fin 5, dk (⟪z0 - O, e1_0⟫_ℝ / R) (⟪z0 - O, e2_0⟫_ℝ / R) k =
          s * dist (q k) z0 ^ 2 * diag2 := by
        intro k
        have hd := hdist_coord e1_0 e2_0 he1_0 he2_0 h12_0 z0 (q k)
        have hqk := hq0 k
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hqk
        rw [hqk.1, hqk.2, mul_div_cancel_left₀ _ hR_pos.ne', mul_div_cancel_left₀ _ hR_pos.ne',
          dist_comm] at hd
        exact hd.symm
      have hinj_dist : Function.Injective (fun k : Fin 5 => s * dist (q k) z0 ^ 2) := by
        intro i j hij
        dsimp only at hij
        apply hinj0
        rw [hdk_eq i, hdk_eq j, hij]
      have hsub : (Finset.univ.image (fun k : Fin 5 => s * dist (q k) z0 ^ 2)) ⊆ D := by
        intro d hd
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
        exact hSp z0 hz0S (k + k)
      have hcard5 : (Finset.univ.image (fun k : Fin 5 => s * dist (q k) z0 ^ 2)).card = 5 := by
        rw [Finset.card_image_of_injective _ hinj_dist, Finset.card_univ, Fintype.card_fin]
      have heqD : Finset.univ.image (fun k : Fin 5 => s * dist (q k) z0 ^ 2) = D :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have ha_mem : a ∈ Finset.univ.image (fun k : Fin 5 => s * dist (q k) z0 ^ 2) := heqD ▸ haD
      obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp ha_mem
      exact ⟨k0, hk0⟩
    obtain ⟨k0, hk0⟩ := hex_k0
    -- Choose frame with vertex 0 = q k0 and y0 > 0
    obtain ⟨e1_a, e2_a, he1_a, he2_a, h12_a, hqa⟩ := mk_frame k0 false
    have hy0_ne : ⟪z0 - O, e2_a⟫_ℝ ≠ 0 := by
      intro hy0
      have hon : onAxisCoord 0 (⟪z0 - O, e1_a⟫_ℝ / R, ⟪z0 - O, e2_a⟫_ℝ / R) := by
        simp [onAxisCoord, ux, uy, hy0]
      exact hz0off _ ((honAxis_iff k0 false e1_a e2_a he1_a he2_a h12_a hqa 0 z0).mp hon)
    obtain ⟨flip, e1, e2, he1, he2, h12, hqf, hy0_pos⟩ :
        ∃ (flip : Bool) (e1 e2 : ℝ²), ⟪e1, e1⟫_ℝ = 1 ∧ ⟪e2, e2⟫_ℝ = 1 ∧ ⟪e1, e2⟫_ℝ = 0 ∧
          (∀ k : Fin 5, let qk := if flip then q (k0 - k) else q (k0 + k)
            ⟪qk - O, e1⟫_ℝ = R * ux k ∧ ⟪qk - O, e2⟫_ℝ = R * uy k) ∧
          0 < ⟪z0 - O, e2⟫_ℝ / R := by
      rcases lt_or_gt_of_ne hy0_ne with hneg | hpos
      · obtain ⟨e1_b, e2_b, he1_b, he2_b, h12_b, hqb⟩ := mk_frame k0 true
        have he1_eq : e1_b = e1_a := by
          have h1 := r2_orthonormal_expand he1_a he2_a h12_a e1_b
          have hq0a := hqa 0; have hq0b := hqb 0
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero, ux, uy, mul_one, mul_zero] at hq0a hq0b
          have hv0a := r2_orthonormal_expand he1_a he2_a h12_a (q k0 - O)
          have hv0b := r2_orthonormal_expand he1_b he2_b h12_b (q k0 - O)
          rw [hq0a.1, hq0a.2, zero_smul, add_zero] at hv0a
          rw [hq0b.1, hq0b.2, zero_smul, add_zero] at hv0b
          have hsm : R • e1_b = R • e1_a := by rw [← hv0b, ← hv0a]
          exact smul_right_injective ℝ² hR_pos.ne' hsm
        have he2_eq : e2_b = -e2_a := by
          have hq1a := hqa 4; have hq1b := hqb 1
          simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte, ux, uy] at hq1a hq1b
          have hidx : k0 + 4 = k0 - 1 := by fin_cases k0 <;> decide
          rw [hidx] at hq1a
          have hv1a := r2_orthonormal_expand he1_a he2_a h12_a (q (k0 - 1) - O)
          have hv1b := r2_orthonormal_expand he1_b he2_b h12_b (q (k0 - 1) - O)
          rw [hq1a.1, hq1a.2] at hv1a
          rw [hq1b.1, hq1b.2, he1_eq] at hv1b
          have hdiff : (R * s1) • e2_b = (R * (-s1)) • e2_a := by
            have := hv1b.symm.trans hv1a
            exact add_left_cancel this
          have hdiff' : (R * s1) • e2_b = (R * s1) • (-e2_a) := by
            rw [hdiff, smul_neg, ← neg_smul]; ring_nf
          exact smul_right_injective ℝ² (mul_ne_zero hR_pos.ne' s1_pos.ne') hdiff'
        refine ⟨true, e1_b, e2_b, he1_b, he2_b, h12_b, hqb, ?_⟩
        rw [he2_eq, inner_neg_right]
        exact div_pos (neg_pos.mpr hneg) hR_pos
      · exact ⟨false, e1_a, e2_a, he1_a, he2_a, h12_a, hqa, div_pos hpos hR_pos⟩
    -- Coordinate map in the chosen frame (e1, e2)
    let coord : ℝ² → ℝ × ℝ := fun z => (⟪z - O, e1⟫_ℝ / R, ⟪z - O, e2⟫_ℝ / R)
    have hcoord_inj : Function.Injective coord := by
      intro z1 z2 h
      simp only [coord, Prod.mk.injEq] at h
      have h1 : ⟪z1 - O, e1⟫_ℝ = ⟪z2 - O, e1⟫_ℝ := (div_left_inj' hR_pos.ne').mp h.1
      have h2 : ⟪z1 - O, e2⟫_ℝ = ⟪z2 - O, e2⟫_ℝ := (div_left_inj' hR_pos.ne').mp h.2
      have hz1 := r2_orthonormal_expand he1 he2 h12 (z1 - O)
      have hz2 := r2_orthonormal_expand he1 he2 h12 (z2 - O)
      have : z1 - O = z2 - O := by rw [hz1, hz2, h1, h2]
      exact sub_left_injective this
    have hcoord_dk : ∀ z : ℝ², ∀ k : Fin 5,
        let qk := if flip then q (k0 - k) else q (k0 + k)
        dk (coord z).1 (coord z).2 k = s * dist qk z ^ 2 * diag2 := by
      intro z k
      have hd := hdist_coord e1 e2 he1 he2 h12 z (if flip then q (k0 - k) else q (k0 + k))
      have hqk := hqf k
      rw [hqk.1, hqk.2, mul_div_cancel_left₀ _ hR_pos.ne', mul_div_cancel_left₀ _ hR_pos.ne',
        dist_comm] at hd
      exact hd.symm
    let D' := D.image (· * diag2)
    have hD'_card : D'.card ≤ 5 := Finset.card_image_le.trans hDcard
    have hD'_mem_dk : ∀ z ∈ S, ∀ k : Fin 5, dk (coord z).1 (coord z).2 k ∈ D' := by
      intro z hz k
      rw [hcoord_dk z k]
      refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
      cases flip
      · exact hSp z hz ((k0 + k) + (k0 + k))
      · exact hSp z hz ((k0 - k) + (k0 - k))
    have hD'_mem_pair : ∀ z1 ∈ S, ∀ z2 ∈ S, z1 ≠ z2 →
        ((coord z1).1 - (coord z2).1) ^ 2 + ((coord z1).2 - (coord z2).2) ^ 2 ∈ D' := by
      intro z1 hz1 z2 hz2 hne
      rw [← hdist_coord e1 e2 he1 he2 h12 z1 z2]
      exact Finset.mem_image.mpr ⟨_, hSS z1 hz1 z2 hz2 hne, rfl⟩
    -- For every z ∈ S_off, its 5 distances dk form all of D'
    have hD'_eq_off : ∀ z ∈ S_off, Finset.univ.image (dk (coord z).1 (coord z).2) = D' := by
      intro z hz
      have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
      have hzoff : ∀ k : Fin 5, ¬ onAxis k z := by
        have := (Finset.mem_filter.mp hz).2; push Not at this; exact this
      have hoff_c : ∀ k : Fin 5, ¬ onAxisCoord k (coord z) := by
        intro k hk
        exact hzoff _ ((honAxis_iff k0 flip e1 e2 he1 he2 h12 hqf k z).mp hk)
      have hinj := offAxis_dk_injective hoff_c
      have hsub : Finset.univ.image (dk (coord z).1 (coord z).2) ⊆ D' := by
        intro d hd
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
        exact hD'_mem_dk z hzS k
      have hcard5 : (Finset.univ.image (dk (coord z).1 (coord z).2)).card = 5 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    set x0 := (coord z0).1
    set y0 := (coord z0).2
    have hz0_circ : (x0 - 1) ^ 2 + y0 ^ 2 = side2 := by
      have h0 := hcoord_dk z0 0
      dsimp only at h0
      have hq0_eq : (if flip then q (k0 - 0) else q (k0 + 0)) = q k0 := by
        cases flip <;> simp
      rw [hq0_eq, hk0, ha_diag] at h0
      simpa [dk, ux, uy, x0, y0] using h0
    have hz0_off_c : ∀ k : Fin 5, ¬ onAxisCoord k (x0, y0) := by
      intro k hk
      exact hz0off _ ((honAxis_iff k0 flip e1 e2 he1 he2 h12 hqf k z0).mp hk)
    have hz0_inj : Function.Injective (dk x0 y0) := offAxis_dk_injective hz0_off_c
    have hD'_eq0 : Finset.univ.image (dk x0 y0) = D' := hD'_eq_off z0 hz0
    have hz0_lo : ∀ k : Fin 5, 0 < dk x0 y0 k := by
      intro k
      have hmem : dk x0 y0 k ∈ D' := hD'_eq0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
      obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hmem
      rw [← hdeq]
      exact mul_pos (hD01 d hd).1 diag2_pos
    have hz0_hi : ∀ k : Fin 5, dk x0 y0 k < diag2 := by
      intro k
      have hmem : dk x0 y0 k ∈ D' := hD'_eq0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
      obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hmem
      rw [← hdeq]
      nlinarith [(hD01 d hd).2, diag2_pos]
    -- Every z ∈ S_off lies in the 10-point D_5 orbit of (x0, y0)!
    have horbit : ∀ z ∈ S_off, ∃ (sg : Bool) (k : Fin 5), coord z = orbitPt x0 y0 sg k := by
      intro z hz
      have hDz := hD'_eq_off z hz
      have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
      have hzoff : ∀ k : Fin 5, ¬ onAxisCoord k (coord z) := by
        intro k hk
        have hnot := (Finset.mem_filter.mp hz).2; push Not at hnot
        exact hnot _ ((honAxis_iff k0 flip e1 e2 he1 he2 h12 hqf k z).mp hk)
      have hinj_z := offAxis_dk_injective hzoff
      -- Same sum of dk => same radius squared!
      have hsum_eq : ∑ k : Fin 5, dk (coord z).1 (coord z).2 k = ∑ k : Fin 5, dk x0 y0 k := by
        calc ∑ k : Fin 5, dk (coord z).1 (coord z).2 k
            = ∑ d ∈ Finset.univ.image (dk (coord z).1 (coord z).2), d :=
              (Finset.sum_image (f := id) (fun i _ j _ h => hinj_z h)).symm
          _ = ∑ d ∈ D', d := by rw [hDz]
          _ = ∑ d ∈ Finset.univ.image (dk x0 y0), d := by rw [hD'_eq0]
          _ = ∑ k : Fin 5, dk x0 y0 k := Finset.sum_image (f := id) (fun i _ j _ h => hz0_inj h)
      rw [sum_dk, sum_dk] at hsum_eq
      set xz := (coord z).1; set yz := (coord z).2
      have hrad : xz ^ 2 + yz ^ 2 = x0 ^ 2 + y0 ^ 2 := by linarith
      -- Since dk x0 y0 0 = side2 ∈ D', some k has dk (coord z) k = dk x0 y0 0
      have hmem0 : dk x0 y0 0 ∈ Finset.univ.image (dk xz yz) := by
        rw [hDz, ← hD'_eq0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hmem0
      have hdot : ux k * xz + uy k * yz = x0 := by
        have hk' : (xz - ux k) ^ 2 + (yz - uy k) ^ 2 = (x0 - 1) ^ 2 + y0 ^ 2 := by
          simpa [dk, ux, uy] using hk_eq
        have huk := u_unit k
        linear_combination (hrad + huk - hk') / 2
      have hperp_sq : (-uy k * xz + ux k * yz) ^ 2 = y0 ^ 2 := by
        have huk := u_unit k
        have : (ux k * xz + uy k * yz) ^ 2 + (-uy k * xz + ux k * yz) ^ 2 =
            (ux k ^ 2 + uy k ^ 2) * (xz ^ 2 + yz ^ 2) := by ring
        rw [huk, one_mul, hrad, hdot] at this
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hperp_sq with hpos | hneg
      · refine ⟨true, k, ?_⟩
        apply Prod.ext <;> simp only [orbitPt, ↓reduceIte]
        · have huk := u_unit k
          linear_combination -xz * huk + ux k * hdot - uy k * hpos
        · have huk := u_unit k
          linear_combination -yz * huk + uy k * hdot + ux k * hpos
      · refine ⟨false, k, ?_⟩
        apply Prod.ext <;> simp only [orbitPt, Bool.false_eq_true, ↓reduceIte]
        · have huk := u_unit k
          linear_combination -xz * huk + ux k * hdot - uy k * hneg
        · have huk := u_unit k
          linear_combination -yz * huk + uy k * hdot + ux k * hneg
    -- Split S_off by chirality: T_pos and T_neg ⊆ Fin 5
    let T_pos : Finset (Fin 5) := Finset.univ.filter (fun k => ∃ z ∈ S_off, coord z = orbitPt x0 y0 true k)
    let T_neg : Finset (Fin 5) := Finset.univ.filter (fun k => ∃ z ∈ S_off, coord z = orbitPt x0 y0 false k)
    have hcard_sum : S_off.card ≤ T_pos.card + T_neg.card := by
      have hsub : S_off.image coord ⊆
          T_pos.image (orbitPt x0 y0 true) ∪ T_neg.image (orbitPt x0 y0 false) := by
        intro c hc
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨sg, k, hzk⟩ := horbit z hz
        rw [Finset.mem_union]
        cases sg
        · right; exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, z, hz, hzk⟩, hzk.symm⟩
        · left; exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, z, hz, hzk⟩, hzk.symm⟩
      calc S_off.card = (S_off.image coord).card := (Finset.card_image_of_injective _ hcoord_inj).symm
        _ ≤ (T_pos.image (orbitPt x0 y0 true) ∪ T_neg.image (orbitPt x0 y0 false)).card :=
          Finset.card_le_card hsub
        _ ≤ (T_pos.image (orbitPt x0 y0 true)).card + (T_neg.image (orbitPt x0 y0 false)).card :=
          Finset.card_union_le _ _
        _ ≤ T_pos.card + T_neg.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    -- Since S_off.card ≥ 4, at least one chirality has ≥ 2 points -> same-chirality edge in D'!
    have hsame_edge : (∃ k : Fin 5, (x0 ^ 2 + y0 ^ 2) * side2 = dk x0 y0 k) ∨
        (∃ k : Fin 5, (x0 ^ 2 + y0 ^ 2) * diag2 = dk x0 y0 k) := by
      have h2 : 2 ≤ T_pos.card ∨ 2 ≤ T_neg.card := by omega
      have extract_pair : ∀ (sg : Bool) (T : Finset (Fin 5)),
          (∀ k ∈ T, ∃ z ∈ S_off, coord z = orbitPt x0 y0 sg k) → 2 ≤ T.card →
          (∃ k : Fin 5, (x0 ^ 2 + y0 ^ 2) * side2 = dk x0 y0 k) ∨
          (∃ k : Fin 5, (x0 ^ 2 + y0 ^ 2) * diag2 = dk x0 y0 k) := by
        intro sg T hT hcard2
        obtain ⟨k1, hk1, k2, hk2, hkne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        obtain ⟨z1, hz1, hcz1⟩ := hT k1 hk1
        obtain ⟨z2, hz2, hcz2⟩ := hT k2 hk2
        have hzne : z1 ≠ z2 := by
          intro heq; subst heq
          have horb_eq : orbitPt x0 y0 sg k1 = orbitPt x0 y0 sg k2 := hcz1.symm.trans hcz2
          have hdist0 : (orbitPt x0 y0 sg k1).1 - (orbitPt x0 y0 sg k2).1 = 0 ∧
              (orbitPt x0 y0 sg k1).2 - (orbitPt x0 y0 sg k2).2 = 0 := by
            rw [horb_eq]; simp
          have hr_pos : 0 < x0 ^ 2 + y0 ^ 2 := by nlinarith [sq_nonneg x0, hy0_pos]
          rcases same_chirality_dist2 x0 y0 sg k1 k2 hkne with h | h
          · rw [hdist0.1, hdist0.2] at h; nlinarith [side2_pos, hr_pos]
          · rw [hdist0.1, hdist0.2] at h; nlinarith [diag2_pos, hr_pos]
        have hmemD' := hD'_mem_pair z1 (Finset.mem_filter.mp hz1).1 z2 (Finset.mem_filter.mp hz2).1 hzne
        rw [hcz1, hcz2, ← hD'_eq0] at hmemD'
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemD'
        rcases same_chirality_dist2 x0 y0 sg k1 k2 hkne with h | h
        · left; exact ⟨j, h.symm.trans hj.symm⟩
        · right; exact ⟨j, h.symm.trans hj.symm⟩
      rcases h2 with hp | hn
      · exact extract_pair true T_pos (fun k hk => (Finset.mem_filter.mp hk).2) hp
      · exact extract_pair false T_neg (fun k hk => (Finset.mem_filter.mp hk).2) hn
    -- Apply our core algebraic analysis lemma!
    have ⟨hnot_both, hno_opp⟩ := circle_same_chirality_analysis hz0_circ hy0_pos hz0_lo hz0_hi hz0_inj hsame_edge
    -- Neither chirality can have ≥ 3 points (since 3 points force BOTH side2 and diag2 edges!)
    have hchir_le2 : ∀ (sg : Bool) (T : Finset (Fin 5)),
        (∀ k ∈ T, ∃ z ∈ S_off, coord z = orbitPt x0 y0 sg k) → T.card ≤ 2 := by
      intro sg T hT
      by_contra hge3; push Not at hge3
      obtain ⟨⟨k1, hk1, l1, hl1, hstep1⟩, ⟨k2, hk2, l2, hl2, hstep2⟩⟩ := fin5_three_has_both T hge3
      have hhas_side : ∃ j : Fin 5, (x0 ^ 2 + y0 ^ 2) * side2 = dk x0 y0 j := by
        obtain ⟨z1, hz1, hcz1⟩ := hT k1 hk1
        obtain ⟨z2, hz2, hcz2⟩ := hT l1 hl1
        have hzne : z1 ≠ z2 := by
          intro heq; subst heq
          have horb := (same_chirality_step_dist2 x0 y0 sg k1 l1).1 hstep1
          rw [← hcz1, ← hcz2] at horb
          have hr_pos : 0 < x0 ^ 2 + y0 ^ 2 := by nlinarith [sq_nonneg x0, hy0_pos]
          nlinarith [side2_pos, hr_pos]
        have hmemD' := hD'_mem_pair z1 (Finset.mem_filter.mp hz1).1 z2 (Finset.mem_filter.mp hz2).1 hzne
        rw [hcz1, hcz2, ← hD'_eq0] at hmemD'
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemD'
        exact ⟨j, ((same_chirality_step_dist2 x0 y0 sg k1 l1).1 hstep1).symm.trans hj.symm⟩
      have hhas_diag : ∃ j : Fin 5, (x0 ^ 2 + y0 ^ 2) * diag2 = dk x0 y0 j := by
        obtain ⟨z1, hz1, hcz1⟩ := hT k2 hk2
        obtain ⟨z2, hz2, hcz2⟩ := hT l2 hl2
        have hzne : z1 ≠ z2 := by
          intro heq; subst heq
          have horb := (same_chirality_step_dist2 x0 y0 sg k2 l2).2 hstep2
          rw [← hcz1, ← hcz2] at horb
          have hr_pos : 0 < x0 ^ 2 + y0 ^ 2 := by nlinarith [sq_nonneg x0, hy0_pos]
          nlinarith [diag2_pos, hr_pos]
        have hmemD' := hD'_mem_pair z1 (Finset.mem_filter.mp hz1).1 z2 (Finset.mem_filter.mp hz2).1 hzne
        rw [hcz1, hcz2, ← hD'_eq0] at hmemD'
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemD'
        exact ⟨j, ((same_chirality_step_dist2 x0 y0 sg k2 l2).2 hstep2).symm.trans hj.symm⟩
      rcases hnot_both with hns | hnd
      · exact hns hhas_side
      · exact hnd hhas_diag
    have hp_le2 : T_pos.card ≤ 2 := hchir_le2 true T_pos (fun k hk => (Finset.mem_filter.mp hk).2)
    have hn_le2 : T_neg.card ≤ 2 := hchir_le2 false T_neg (fun k hk => (Finset.mem_filter.mp hk).2)
    -- Therefore BOTH T_pos and T_neg are nonempty!
    have hp_ne : T_pos.Nonempty := Finset.card_pos.mp (by omega)
    have hn_ne : T_neg.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨kp, hkp⟩ := hp_ne
    obtain ⟨kn, hkn⟩ := hn_ne
    obtain ⟨zp, hzp, hczp⟩ := (Finset.mem_filter.mp hkp).2
    obtain ⟨zn, hzn, hczn⟩ := (Finset.mem_filter.mp hkn).2
    have hzne : zp ≠ zn := by
      intro heq; subst heq
      have horb_eq : orbitPt x0 y0 true kp = orbitPt x0 y0 false kn := hczp.symm.trans hczn
      obtain ⟨m, hm⟩ := opp_chirality_dist2 x0 y0 kp kn
      rw [horb_eq] at hm
      have h0 : 2 * (1 - ux m) * x0 ^ 2 + 2 * (1 + ux m) * y0 ^ 2 + 4 * uy m * x0 * y0 = 0 := by
        linarith
      have h4s2 : 4 * s2 ^ 2 = 2 * (1 - c1) := by rw [s2_sq]; unfold c1; ring
      have h4c2 : 4 * c2 ^ 2 = 2 * (1 + c1) := by unfold c1 c2; ring_nf; rw [s5_sq]; ring
      have h4s1 : 4 * s1 ^ 2 = 2 * (1 - c2) := by rw [s1_sq]; unfold c2; ring
      have h4c1 : 4 * c1 ^ 2 = 2 * (1 + c2) := by unfold c1 c2; ring_nf; rw [s5_sq]; ring
      have h8c2s2 : 8 * c2 * s2 = -4 * s1 := by unfold c2; linarith only [s1_eq_phi_s2]
      have h8c1s1 : 8 * c1 * s1 = 4 * s2 := by
        unfold c1; linear_combination (s5 - 1) * s1_eq_phi_s2 + s2 * s5_sq
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · simp only [ux, uy] at h0; nlinarith only [h0, hy0_pos]
      · simp only [ux, uy] at h0
        exact hz0_off_c 2 (by
          unfold onAxisCoord; simp only [ux, uy]
          have hsq : 4 * (-s2 * x0 + c2 * y0) ^ 2 = 0 := by
            linear_combination x0 ^ 2 * h4s2 + y0 ^ 2 * h4c2 - x0 * y0 * h8c2s2 + h0
          nlinarith only [hsq])
      · simp only [ux, uy] at h0
        exact hz0_off_c 4 (by
          unfold onAxisCoord; simp only [ux, uy]
          have hsq : 4 * (-(-s1) * x0 + c1 * y0) ^ 2 = 0 := by
            linear_combination x0 ^ 2 * h4s1 + y0 ^ 2 * h4c1 + x0 * y0 * h8c1s1 + h0
          nlinarith only [hsq])
      · simp only [ux, uy] at h0
        exact hz0_off_c 1 (by
          unfold onAxisCoord; simp only [ux, uy]
          have hsq : 4 * (-s1 * x0 + c1 * y0) ^ 2 = 0 := by
            linear_combination x0 ^ 2 * h4s1 + y0 ^ 2 * h4c1 - x0 * y0 * h8c1s1 + h0
          nlinarith only [hsq])
      · simp only [ux, uy] at h0
        exact hz0_off_c 3 (by
          unfold onAxisCoord; simp only [ux, uy]
          have hsq : 4 * (-(-s2) * x0 + c2 * y0) ^ 2 = 0 := by
            linear_combination x0 ^ 2 * h4s2 + y0 ^ 2 * h4c2 + x0 * y0 * h8c2s2 + h0
          nlinarith only [hsq])
    have hmemD' := hD'_mem_pair zp (Finset.mem_filter.mp hzp).1 zn (Finset.mem_filter.mp hzn).1 hzne
    rw [hczp, hczn, ← hD'_eq0] at hmemD'
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemD'
    obtain ⟨m, hm⟩ := opp_chirality_dist2 x0 y0 kp kn
    exact hno_opp m j (hm.symm.trans hj.symm)
  omega

end OMA.E1082RegPent

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.E1082RegPent.main_reg_pent
