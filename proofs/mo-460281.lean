import OMAStatements.S_mo_460281

open Set
open scoped ContDiff

namespace Counterexample460281

open OMA.S_mo_460281

noncomputable def saddle (z : Space 2) : ℝ := z 0 * z 1

lemma grad_saddle_zero (z : Space 2) : grad saddle z 0 = z 1 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simpa only [grad, saddle, Function.update_self, Function.update_of_ne h, id_eq, one_mul]
    using ((hasDerivAt_id (z 0)).mul_const (z 1)).deriv

lemma grad_saddle_one (z : Space 2) : grad saddle z 1 = z 0 := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  simpa only [grad, saddle, Function.update_self, Function.update_of_ne h, id_eq, mul_one]
    using ((hasDerivAt_id (z 1)).const_mul (z 0)).deriv

lemma grad_neg_saddle (z : Space 2) (i : Fin 2) :
    grad (fun x => -saddle x) z i = -(grad saddle z i) := by
  simp [grad]

lemma horizontal_mem (z : Space 2) :
    z ∈ Icc ![-1, 0] ![1, 0] ↔ -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0 := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
    exact ⟨h₀, h₂, le_antisymm h₃ h₁⟩
  · rintro ⟨h₀, h₁, h₂⟩
    simp [h₀, h₁, h₂]

lemma vertical_mem (z : Space 2) :
    z ∈ Icc ![0, -1] ![0, 1] ↔ z 0 = 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
    exact ⟨le_antisymm h₂ h₀, h₁, h₃⟩
  · rintro ⟨h₀, h₁, h₂⟩
    simp [h₀, h₁, h₂]

end Counterexample460281

open OMA.S_mo_460281 Counterexample460281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460281.main) := by
  intro conjecture
  let C : Set (Space 2) := Icc ![-1, 0] ![1, 0]
  let D : Set (Space 2) := Icc ![0, -1] ![0, 1]
  have hc : Convex ℝ C := convex_Icc _ _
  have hd : Convex ℝ D := convex_Icc _ _
  have hs : ContDiff ℝ ∞ saddle :=
    (contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1)
  have hu_zero (x : Space 2) (hx : x ∈ C) : saddle x = 0 := by
    simp [saddle, ((horizontal_mem x).1 hx).2.2]
  have hu : ConvexOn ℝ C saddle := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [hu_zero x hx, hu_zero y hy, hu_zero _ (hc hx hy ha hb hab)]
    simp
  have hv : ConvexOn ℝ C (fun x => -saddle x) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    simp [hu_zero x hx, hu_zero y hy, hu_zero _ (hc hx hy ha hb hab)]
  have hu_image : grad saddle '' C = D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h₀, h₁, h₂⟩ := (horizontal_mem x).1 hx
      exact (vertical_mem _).2 (by simpa [grad_saddle_zero, grad_saddle_one] using
        (show x 1 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1 from ⟨h₂, h₀, h₁⟩))
    · intro hz
      obtain ⟨h₀, h₁, h₂⟩ := (vertical_mem z).1 hz
      refine ⟨![z 1, 0], (horizontal_mem _).2 ?_, ?_⟩
      · simpa using (show -1 ≤ z 1 ∧ z 1 ≤ 1 from ⟨h₁, h₂⟩)
      · apply funext
        exact Fin.forall_fin_two.2 (by simp [grad_saddle_zero, grad_saddle_one, h₀])
  have hv_image : grad (fun x => -saddle x) '' C = D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h₀, h₁, h₂⟩ := (horizontal_mem x).1 hx
      apply (vertical_mem _).2
      rw [grad_neg_saddle, grad_neg_saddle, grad_saddle_zero, grad_saddle_one, h₂, neg_zero]
      exact ⟨rfl, by linarith, by linarith⟩
    · intro hz
      obtain ⟨h₀, h₁, h₂⟩ := (vertical_mem z).1 hz
      refine ⟨![-z 1, 0], (horizontal_mem _).2 ?_, ?_⟩
      · exact ⟨by simpa using (show -1 ≤ -z 1 by linarith),
          by simpa using (show -z 1 ≤ 1 by linarith), rfl⟩
      · apply funext
        exact Fin.forall_fin_two.2 (by
          simp [grad_neg_saddle, grad_saddle_zero, grad_saddle_one, h₀])
  have heq := conjecture 2 C D saddle (fun x => -saddle x) isCompact_Icc hc hs hs.neg
    hu hv hu_image hv_image hd (1/2) (by constructor <;> norm_num)
  have hpoint : (![0, 1] : Space 2) ∈ D := (vertical_mem _).2 (by norm_num)
  rw [← heq] at hpoint
  obtain ⟨x, _, hx⟩ := hpoint
  have hcoord := congrArg (fun z : Space 2 => z 1) hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad_neg_saddle, grad_saddle_one,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
  linarith only [hcoord]
