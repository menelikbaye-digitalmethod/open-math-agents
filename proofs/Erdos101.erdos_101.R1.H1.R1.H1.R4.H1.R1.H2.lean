import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1
import Mathlib

/-! Replace the identity rows by sample rows one at a time. At a nonsingular
intermediate matrix, all replacements that make its determinant vanish lie
in the hyperplane cut out by a single nonzero cofactor row. -/

-- Credit: @ledester
namespace Hyperplane101

open Finset Matrix
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- Count a set of samples by fixing all coordinates other than i. -/
private theorem split_count (i : I) (P : (I → X) → Prop) :
    (univ.filter P).card =
      ∑ g : {j : I // j ≠ i} → X,
        (univ.filter (fun x : X => P ((Equiv.funSplitAt i X).symm (x,g)))).card := by
  classical
  let e := Equiv.funSplitAt i X
  calc
    _ = ∑ z : X × ({j : I // j ≠ i} → X), if P (e.symm z) then 1 else 0 := by
      rw [Finset.card_filter]
      exact (e.symm.sum_comp (fun u => if P u then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [Fintype.sum_prod_type_right, Finset.card_filter, e]

private def hybrid (v : X → I → ℝ) (s : Finset I) (u : I → X) : Matrix I I ℝ :=
  Matrix.of (fun j => if j ∈ s then v (u j) else (1 : Matrix I I ℝ) j)

private theorem row_functional (B : Matrix I I ℝ) (i : I) (y : I → ℝ) :
    (B.updateRow i y).det = ∑ j, B.transpose.adjugate i j * y j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

private theorem change_bound (v : X → I → ℝ) (k : ℕ)
    (hmax : ∀ w : I → ℝ, w ≠ 0 →
      (univ.filter (fun x : X => ∑ j, w j * v x j = 0)).card ≤ k)
    (s : Finset I) (i : I) (hi : i ∉ s) :
    (univ.filter (fun u : I → X => (hybrid v (insert i s) u).det = 0)).card ≤
      (univ.filter (fun u : I → X => (hybrid v s u).det = 0)).card +
        Fintype.card ({j : I // j ≠ i} → X) * k := by
  classical
  rw [split_count i, split_count i]
  rw [← Finset.card_univ (α := {j : I // j ≠ i} → X), ← Nat.nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  let fill (x : X) := (Equiv.funSplitAt i X).symm (x,g)
  let B : Matrix I I ℝ := Matrix.of (fun j => if h : j = i then (1 : Matrix I I ℝ) j
    else if j ∈ s then v (g ⟨j,h⟩) else (1 : Matrix I I ℝ) j)
  have old (x : X) : hybrid v s (fill x) = B := by
    ext j l
    by_cases h : j = i
    · subst j; simp [hybrid, B, hi]
    · simp [hybrid, B, fill, Equiv.funSplitAt, Equiv.piSplitAt, h]
  have new (x : X) : hybrid v (insert i s) (fill x) = B.updateRow i (v x) := by
    ext j l
    by_cases h : j = i
    · subst j; simp [hybrid, fill, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [hybrid, B, Matrix.updateRow, Function.update, fill,
        Equiv.funSplitAt, Equiv.piSplitAt, h]
  change (univ.filter (fun x => (hybrid v (insert i s) (fill x)).det = 0)).card ≤
    (univ.filter (fun x => (hybrid v s (fill x)).det = 0)).card + k
  simp only [old, new]
  by_cases hz : B.det = 0
  · simpa [hz] using (Finset.card_filter_le univ (fun x : X => (B.updateRow i (v x)).det = 0)).trans
        (Nat.le_add_right _ k)
  · have hw : B.transpose.adjugate i ≠ 0 := by
      intro h
      have ht := row_functional B i (B i)
      rw [Matrix.updateRow_eq_self, h] at ht
      exact hz (by simpa using ht)
    simpa [hz, row_functional] using hmax (B.transpose.adjugate i) hw

private theorem singular_bound (v : X → I → ℝ) (k : ℕ)
    (hmax : ∀ w : I → ℝ, w ≠ 0 →
      (univ.filter (fun x : X => ∑ j, w j * v x j = 0)).card ≤ k)
    (s : Finset I) :
    (univ.filter (fun u : I → X => (hybrid v s u).det = 0)).card * Fintype.card X ≤
      s.card * k * Fintype.card (I → X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (u : I → X) : hybrid v ∅ u = 1 := by ext j l; simp [hybrid]
    simp [h]
  | @insert i s hi ih =>
    have hstep := Nat.mul_le_mul_right (Fintype.card X) (change_bound v k hmax s i hi)
    have hcard := Fintype.card_congr (Equiv.funSplitAt i X)
    rw [Fintype.card_prod] at hcard
    rw [Finset.card_insert_of_notMem hi]
    calc
      _ ≤ _ := hstep
      _ = _ + k * Fintype.card (I → X) := by rw [hcard, Nat.add_mul]; ring
      _ ≤ s.card * k * Fintype.card (I → X) + k * Fintype.card (I → X) := Nat.add_le_add_right ih _
      _ = _ := by ring

end Hyperplane101

open Hyperplane101 Finset Matrix in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1.H2 := by
  classical
  intro I X _ _ _ _ v α _ h
  let hits (w : I → ℝ) := (univ.filter (fun x : X => ∑ j, w j * v x j = 0)).card
  let P (n : ℕ) := ∃ w : I → ℝ, w ≠ 0 ∧ hits w = n
  let k := Nat.findGreatest P (Fintype.card X)
  have hb (w) : hits w ≤ Fintype.card X := Finset.card_le_univ _
  have hone : (1 : I → ℝ) ≠ 0 := one_ne_zero
  have hk : P k := Nat.findGreatest_spec (hb 1) (show P (hits 1) from ⟨1, hone, rfl⟩)
  obtain ⟨w, hw, heq⟩ := hk
  refine ⟨w, hw, ?_⟩
  change _ ≤ (hits w : ℝ)
  rw [heq]
  by_cases hx : Fintype.card X = 0
  · simp [hx]
  have hx' : (0 : ℝ) < Fintype.card X := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hall (u : I → X) : hybrid v univ u = Matrix.of (fun i => v (u i)) := by
    ext j l; simp [hybrid]
  have hbnd := singular_bound v k (fun z hz =>
    Nat.le_findGreatest (hb z) (show P (hits z) from ⟨z, hz, rfl⟩)) univ
  simp only [hall, Finset.card_univ, Fintype.card_fun] at hbnd
  have bound : ((univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)).card : ℝ) *
      Fintype.card X ≤ (Fintype.card I : ℝ) * k * (Fintype.card X : ℝ)^Fintype.card I := by
    exact_mod_cast hbnd
  have hmul := (mul_le_mul_of_nonneg_right h hx'.le).trans bound
  have hv : α * Fintype.card X ≤ (Fintype.card I : ℝ) * k := by
    apply le_of_mul_le_mul_right _ (pow_pos hx' (Fintype.card I))
    linarith only [hmul]
  rw [div_mul_eq_mul_div, div_le_iff₀ hi]
  linarith only [hv]
