import OMAStatements.S_mo_333567
import Mathlib

/-!
In the sup metric on `Fin d → ℝ`, balls are boxes.

* **Part 1.** If `‖v i - v j‖ ≤ r i + r j` for all `i, j`, then in every coordinate
  `max_i (v_i - r_i) ≤ v_k + r_k`. So the coordinatewise maximum of the lower ends lies in every box.
  The converse is the triangle inequality.
* **Part 2.** The radii `r_a = (ab + ac - bc)/2`, … satisfy `r_a + r_b = ab`, etc., so Part 1 puts
  `center3` within `r_a, r_b, r_c` of `a, b, c`. Its cost is therefore at most `(ab + ac + bc)/2`.
  Every point costs at least that, by summing three triangle inequalities. Finally `a` is a
  minimiser iff `ab + ac ≤ (ab + ac + bc)/2`, i.e. iff `bc = ab + ac`.
-/

namespace OMA.P333567

open OMA.S_mo_333567

theorem part1 (m d : ℕ) (v : Fin (m + 1) → Fin d → ℝ) (r : Fin (m + 1) → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    (∀ i j, dist (v i) (v j) ≤ r i + r j) ↔ (∀ i, dist (boxCenter v r) (v i) ≤ r i) := by
  constructor
  · intro h k
    rw [dist_pi_le_iff (hr k)]
    intro j
    rw [Real.dist_eq, abs_le]
    have hlo : v k j - r k ≤ boxCenter v r j :=
      Finset.le_sup' (fun i => v i j - r i) (Finset.mem_univ k)
    have hhi : boxCenter v r j ≤ v k j + r k := by
      unfold boxCenter
      apply Finset.sup'_le
      intro i _
      have h1 := dist_le_pi_dist (v i) (v k) j
      rw [Real.dist_eq] at h1
      have h2 := h i k
      have h3 := le_abs_self (v i j - v k j)
      linarith
    constructor <;> linarith
  · intro h i j
    calc dist (v i) (v j) ≤ dist (v i) (boxCenter v r) + dist (boxCenter v r) (v j) :=
          dist_triangle _ _ _
      _ ≤ r i + r j := by
          rw [dist_comm (v i)]
          exact add_le_add (h i) (h j)

theorem part2 (d : ℕ) (a b c : Fin d → ℝ) :
    cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
    (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
    ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c) := by
  have t1 := dist_triangle a b c
  have t2 := dist_triangle b a c
  have t3 := dist_triangle a c b
  have cab := dist_comm a b
  have cac := dist_comm a c
  have cbc := dist_comm b c
  have hlow : ∀ x, (dist a b + dist a c + dist b c) / 2 ≤ cost3 a b c x := by
    intro x
    unfold cost3
    have s1 := dist_triangle a x b
    have s2 := dist_triangle a x c
    have s3 := dist_triangle b x c
    have e1 := dist_comm a x
    have e2 := dist_comm b x
    linarith
  have hcen : cost3 a b c (center3 a b c) ≤ (dist a b + dist a c + dist b c) / 2 := by
    have hr : ∀ i, 0 ≤ (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) i := by
      intro i
      fin_cases i <;> simp [radius] <;> linarith
    have hp : ∀ i j, dist ((![a, b, c] : Fin 3 → Fin d → ℝ) i) ((![a, b, c] : Fin 3 → Fin d → ℝ) j)
        ≤ (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) i +
          (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [radius] <;> linarith
    have hb := (part1 2 d ![a, b, c] ![radius a b c, radius b c a, radius c a b] hr).mp hp
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    unfold cost3 center3
    generalize boxCenter ![a, b, c] ![radius a b c, radius b c a, radius c a b] = x0 at h0 h1 h2 ⊢
    unfold radius at h0 h1 h2
    linarith
  have heq : cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 :=
    le_antisymm hcen (hlow _)
  have hca : cost3 a b c a = dist a b + dist a c := by
    unfold cost3
    rw [dist_self, zero_add]
  refine ⟨heq, fun x => heq ▸ hlow x, ?_⟩
  constructor
  · intro h
    have := h (center3 a b c)
    rw [hca, heq] at this
    linarith
  · intro h x
    rw [hca]
    have := hlow x
    linarith

end OMA.P333567

theorem OMA.solution : type_of% @OMA.S_mo_333567.main :=
  ⟨OMA.P333567.part1, OMA.P333567.part2⟩
