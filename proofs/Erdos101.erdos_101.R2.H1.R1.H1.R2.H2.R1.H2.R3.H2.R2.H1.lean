import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2

/-! Count pairs of neighbors at each second coordinate, then remove the diagonal pairs. -/

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped BigOperators Finset

private theorem large_common_neighborhood {α : Type} [Fintype α]
    (edge : α → α → Prop) [DecidableRel edge] (ρ : ℝ) (hρ : 0 < ρ)
    (hsize : 4 ≤ ρ * (Fintype.card α : ℝ))
    (hdense : (ρ / 2) * (Fintype.card α : ℝ) ^ 2 ≤
      (((univ : Finset α) ×ˢ univ).filter (fun p => edge p.1 p.2)).card) :
    ∃ x z : α, x ≠ z ∧ (ρ ^ 2 / 8) * (Fintype.card α : ℝ) ≤
      (univ.filter (fun y => edge x y ∧ edge z y)).card := by
  classical
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by
    change 4 ≤ ρ * n at hsize
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le h]
  let w (x y : α) : ℝ := if edge x y then 1 else 0
  let d (y : α) : ℝ := ∑ x, w x y
  let c (x z : α) : ℝ := ∑ y, w x y * w z y
  let total : ℝ := ∑ y, d y
  let bound : ℝ := (ρ ^ 2 / 8) * n
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have htotal_card : total =
      ((((univ : Finset α) ×ˢ univ).filter (fun p => edge p.1 p.2)).card : ℝ) := by
    calc
      total = ∑ p ∈ ((univ : Finset α) ×ˢ univ), if edge p.1 p.2 then (1 : ℝ) else 0 := by
        rw [Finset.sum_product]
        exact Finset.sum_comm
      _ = _ := by simp
  have hc (x z : α) : c x z =
      ((univ.filter (fun y => edge x y ∧ edge z y)).card : ℝ) := by
    have hw (y : α) : w x y * w z y = if edge x y ∧ edge z y then (1 : ℝ) else 0 := by
      by_cases hx : edge x y <;> by_cases hz : edge z y <;> simp [w, hx, hz]
    simp only [c, hw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsquares : (∑ x, ∑ z, c x z) = ∑ y, d y ^ 2 := by
    calc
      (∑ x, ∑ z, c x z) = ∑ x, ∑ y, ∑ z, w x y * w z y := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ y, ∑ x, ∑ z, w x y * w z y := Finset.sum_comm
      _ = ∑ y, d y ^ 2 := by simp [d, pow_two, Finset.sum_mul_sum]
  have hdiag : (∑ x, c x x) = total := by
    have hw (x y : α) : w x y * w x y = w x y := by
      by_cases h : edge x y <;> simp [w, h]
    simp only [c, hw]
    exact Finset.sum_comm
  let off (x z : α) : ℝ := if x = z then 0 else c x z
  have hoff_sum : (∑ x, ∑ z, off x z) + total = ∑ y, d y ^ 2 := by
    rw [← hsquares, ← hdiag, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hx : (∑ z : α, if x = z then c x x else 0) = c x x := by simp
    rw [← hx, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : x = z
    · subst z
      simp [off]
    · simp [off, h]
  have hcs : total ^ 2 ≤ n * ∑ y, d y ^ 2 := by
    simpa [total, n] using
      (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α) (fun _ => (1 : ℝ)) d)
  have hd : (ρ / 2) * n ^ 2 ≤ total := by simpa only [n, ← htotal_card] using hdense
  have hmin : 2 * n ≤ total := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hsize hn.le]
  have htotal_pos : 0 < total := by linarith
  have hhalf : n * total ≤ total ^ 2 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hmin htotal_pos.le]
  have hbound_sq : n * (n * (n * bound)) ≤ total ^ 2 / 2 := by
    calc
      n * (n * (n * bound)) = ((ρ / 2) * n ^ 2) ^ 2 / 2 := by dsimp [bound]; ring
      _ ≤ total ^ 2 / 2 := by gcongr
  by_contra! h
  have hα : Nonempty α := Fintype.card_pos_iff.mp (by
    change (0 : ℝ) < (Fintype.card α : ℝ) at hn
    exact_mod_cast hn)
  have hrow (x : α) : (∑ z, off x z) < n * bound := by
    calc
      (∑ z, off x z) < ∑ _z : α, bound := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro z _
        by_cases hEq : x = z
        · simpa [off, hEq] using hbound
        · simpa [off, hEq, hc, bound, n] using h x z hEq
      _ = _ := by simp [n]
  have hoff : (∑ x, ∑ z, off x z) < n * (n * bound) := by
    calc
      (∑ x, ∑ z, off x z) < ∑ _x : α, n * bound :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hrow x)
      _ = _ := by simp [n]
  have hupper : n * (∑ y, d y ^ 2) < n * (n * (n * bound)) + n * total := by
    rw [← hoff_sum, mul_add]
    linarith only [mul_lt_mul_of_pos_left hoff hn]
  linarith only [hcs, hhalf, hbound_sq, hupper]

set_option maxHeartbeats 600000 in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro ρ hρ
  refine ⟨⌈(4 : ℝ) / ρ⌉₊, ?_⟩
  intro S T hS hdis hdense
  let edge (x y : S) : Prop := ∃ w, (x, y, w) ∈ T
  let project (p : S × S × S) : S × S := (p.1, p.2.1)
  have hproject : T.image project = ((univ : Finset S) ×ˢ univ).filter
      (fun p => edge p.1 p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, b, w⟩, hp, hxy⟩
      change (a, b) = (x, y) at hxy
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact ⟨w, hp⟩
    · rintro ⟨w, hp⟩
      exact ⟨(x, y, w), hp, rfl⟩
  have hcard : (T.image project).card = T.card := by
    apply Finset.card_image_iff.mpr
    rintro ⟨x, y, w⟩ hx ⟨a, b, v⟩ hy hxy
    change (x, y) = (a, b) at hxy
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    rw [hdis.inj₂ hx hy]
  have hsize : 4 ≤ ρ * (Fintype.card (↥S) : ℝ) := by
    rw [Fintype.card_coe, mul_comm]
    exact (div_le_iff₀ hρ).mp ((Nat.le_ceil _).trans (by exact_mod_cast hS))
  have hd : (ρ / 2) * (Fintype.card (↥S) : ℝ) ^ 2 ≤
      (((univ : Finset S) ×ˢ univ).filter (fun p => edge p.1 p.2)).card := by
    rw [← hproject, hcard, Fintype.card_coe]
    exact hdense
  simpa only [Fintype.card_coe, Finset.univ_eq_attach, edge] using
    (large_common_neighborhood edge ρ hρ hsize hd)
