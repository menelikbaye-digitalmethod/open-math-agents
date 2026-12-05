import OMAStatements.S_mo_470509
import Mathlib

-- Disproof for n = 4: the diagonal point y = (1, 1, 0, 0), the meet of the lines P0 P1 and P2 P3,
-- has a symmetry group containing the Klein four-group V of double transpositions, while no
-- construction has symmetry group exactly V (three affine involutions force y to be constant).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_470509
open OMA.S_mo_470509 Equiv

/-- The symmetries of a coefficient vector form a subgroup. -/
def symSubgroup (y : Fin 4 → ℂ) : Subgroup (Perm (Fin 4)) where
  carrier := {σ | IsSymmetry y σ}
  one_mem' := ⟨1, 0, one_ne_zero, fun i => by rw [show (1 : Perm (Fin 4)).symm = 1 from rfl]; simp⟩
  mul_mem' := by
    rintro σ τ ⟨c, t, hc, h⟩ ⟨c', t', hc', h'⟩
    refine ⟨c' * c, c' * t + t', mul_ne_zero hc' hc, fun i => ?_⟩
    rw [Perm.mul_def, Equiv.symm_trans_apply, h', h]
    ring
  inv_mem' := by
    rintro σ ⟨c, t, hc, h⟩
    refine ⟨c⁻¹, -c⁻¹ * t, inv_ne_zero hc, fun i => ?_⟩
    have e := h (σ i)
    simp only [Equiv.symm_apply_apply] at e
    simp only [Perm.inv_def, Equiv.symm_symm]
    rw [e]
    field_simp
    ring

/-- The diagonal point: the meet of the lines `P0 P1` and `P2 P3`. -/
def y0 : Fin 4 → ℂ := ![1, 1, 0, 0]

/-- The double transposition `(0 1)(2 3)`. -/
def a : Perm (Fin 4) := swap 0 1 * swap 2 3
/-- The double transposition `(0 2)(1 3)`. -/
def b : Perm (Fin 4) := swap 0 2 * swap 1 3
/-- The double transposition `(0 3)(1 2)`. -/
def d : Perm (Fin 4) := swap 0 3 * swap 1 2

/-- The Klein four-group of double transpositions. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {1, a, b, d}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x z hx hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> decide

lemma mem_V (σ : Perm (Fin 4)) : σ ∈ V ↔ σ = 1 ∨ σ = a ∨ σ = b ∨ σ = d := Iff.rfl

lemma V_le : V ≤ symSubgroup y0 := by
  intro σ hσ
  rcases (mem_V σ).mp hσ with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, one_ne_zero, fun i => by rw [show (1 : Perm (Fin 4)).symm = 1 from rfl]; simp⟩
  · refine ⟨1, 0, one_ne_zero, fun i => ?_⟩
    have ha : ∀ j, a.symm j = ![1, 0, 3, 2] j := by decide
    rw [ha]
    fin_cases i <;> simp [y0]
  · refine ⟨-1, 1, by norm_num, fun i => ?_⟩
    have hb : ∀ j, b.symm j = ![2, 3, 0, 1] j := by decide
    rw [hb]
    fin_cases i <;> simp [y0]
  · refine ⟨-1, 1, by norm_num, fun i => ?_⟩
    have hd : ∀ j, d.symm j = ![3, 2, 1, 0] j := by decide
    rw [hd]
    fin_cases i <;> simp [y0]

lemma pair_eq {p q c t : ℂ} (h1 : q = c * p + t) (h2 : p = c * q + t) (hc : c ≠ -1) :
    p = q := by
  have hm : (q - p) * (1 + c) = 0 := by linear_combination h1 - h2
  have h' : (1 + c) ≠ 0 := fun h => hc (by linear_combination h)
  have := (mul_eq_zero.mp hm).resolve_right h'
  linear_combination -this

lemma not_V : ¬ IsSymmetryGroup V := by
  rintro ⟨y, ⟨i, j, hij⟩, hy⟩
  obtain ⟨c1, t1, -, h1⟩ := (hy a).mp ((mem_V a).mpr (by decide))
  obtain ⟨c2, t2, -, h2⟩ := (hy b).mp ((mem_V b).mpr (by decide))
  obtain ⟨c3, t3, -, h3⟩ := (hy d).mp ((mem_V d).mpr (by decide))
  have ha : ∀ k, a.symm k = ![1, 0, 3, 2] k := by decide
  have hb : ∀ k, b.symm k = ![2, 3, 0, 1] k := by decide
  have hd : ∀ k, d.symm k = ![3, 2, 1, 0] k := by decide
  have e10 := h1 0
  have e11 := h1 1
  have e12 := h1 2
  have e20 := h2 0
  have e22 := h2 2
  have e21 := h2 1
  have e30 := h3 0
  have e33 := h3 3
  have e31 := h3 1
  simp only [ha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at e10 e11 e12
  simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at e20 e22 e21
  simp only [hd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three] at e30 e33 e31
  -- a transposition that fixes `y` would lie in `V`
  have swap_sym : ∀ p q : Fin 4, y p = y q → swap p q ∈ V := by
    intro p q hpq
    refine (hy _).mpr ⟨1, 0, one_ne_zero, fun k => ?_⟩
    rw [Equiv.symm_swap]
    rcases eq_or_ne k p with rfl | hkp
    · rw [swap_apply_left]; simp [hpq]
    rcases eq_or_ne k q with rfl | hkq
    · rw [swap_apply_right]; simp [hpq]
    rw [swap_apply_of_ne_of_ne hkp hkq]; simp
  have hc1 : c1 = -1 := by
    by_contra hne
    exact absurd ((mem_V _).mp (swap_sym 0 1 (pair_eq e10 e11 hne))) (by decide)
  have hc2 : c2 = -1 := by
    by_contra hne
    exact absurd ((mem_V _).mp (swap_sym 0 2 (pair_eq e20 e22 hne))) (by decide)
  have hc3 : c3 = -1 := by
    by_contra hne
    exact absurd ((mem_V _).mp (swap_sym 0 3 (pair_eq e30 e33 hne))) (by decide)
  subst hc1 hc2 hc3
  have A : y 0 + y 1 = y 2 + y 3 := by linear_combination e10 - e12
  have B : y 0 + y 2 = y 1 + y 3 := by linear_combination e20 - e21
  have C : y 0 + y 3 = y 1 + y 2 := by linear_combination e30 - e31
  have hall : ∀ k, y k = y 0 := by
    intro k
    fin_cases k
    · rfl
    · show y 1 = y 0
      linear_combination (-1 / 2 : ℂ) * (B + C)
    · show y 2 = y 0
      linear_combination (-1 / 2 : ℂ) * (A + C)
    · show y 3 = y 0
      linear_combination (-1 / 2 : ℂ) * (A + B)
  exact hij (by rw [hall i, hall j])

theorem solution : ¬ (∀ H H' : Subgroup (Perm (Fin 4)), H' ≤ H →
    IsSymmetryGroup H → IsSymmetryGroup H') := by
  intro h
  exact not_V (h (symSubgroup y0) V V_le ⟨y0, ⟨0, 2, by simp [y0]⟩, fun σ => Iff.rfl⟩)

end OMA.P_mo_470509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470509.main) := OMA.P_mo_470509.solution
