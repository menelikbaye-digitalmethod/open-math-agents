import OMAStatements.S_mo_150684
import Mathlib

namespace MO150684

open MeasureTheory
open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def mk (a b : ℝ) : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] lemma mk0 (a b : ℝ) : mk a b 0 = a := by simp [mk]
@[simp] lemma mk1 (a b : ℝ) : mk a b 1 = b := by simp [mk]

lemma ext2 (x y : E) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

noncomputable def f0 (v : E) : E := mk (v 0 ^ 2) (v 1)

lemma f0_smooth : ContDiff ℝ ∞ f0 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff

lemma fiber_finite (y : E) : (f0 ⁻¹' {y}).Finite := by
  apply Set.Finite.subset (Set.toFinite ({mk (Real.sqrt (y 0)) (y 1),
    mk (-Real.sqrt (y 0)) (y 1)} : Set E))
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  have e0 : x 0 ^ 2 = y 0 := by rw [← hx]; simp [f0]
  have e1 : x 1 = y 1 := by rw [← hx]; simp [f0]
  have coord := (sq_eq_sq_iff_eq_or_eq_neg).mp (e0.trans (Real.sq_sqrt (e0 ▸ sq_nonneg _)).symm)
  rcases coord with h | h
  · left; apply ext2 <;> simp [h, e1]
  · right; apply ext2 <;> simp [h, e1]

lemma fiber_null (y : E) : μH[1] (f0 ⁻¹' {y}) = 0 := by
  haveI := Measure.noAtoms_hausdorff (X := E) (d := 1) one_pos
  exact (fiber_finite y).measure_zero _

lemma not_open : ¬ IsOpenMap f0 := by
  intro h
  have ho := h.isOpen_range
  have h0 : (0 : E) ∈ Set.range f0 := ⟨0, by apply ext2 <;> simp [f0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
  have hp : mk (-(ε / 2)) 0 ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨v, hv⟩ := hball hp
  have := congrArg (fun w : E => w 0) hv
  simp [f0] at this
  have : 0 ≤ v 0 ^ 2 := sq_nonneg _
  linarith

end MO150684

open MO150684 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150684.main) :=
  fun h => not_open (h f0 f0_smooth fiber_null)
