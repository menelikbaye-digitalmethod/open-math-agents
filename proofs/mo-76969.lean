import OMAStatements.S_mo_76969
import Mathlib

namespace OMA.P_mo_76969

open scoped InnerProductSpace ComplexOrder

abbrev R := C(unitInterval, ℂ)

/-- The continuous functions on the unit interval that vanish at the point 0. -/
noncomputable def S : Submodule ℂ R where
  carrier := {f | f 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp_all
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp_all

lemma S_closed : IsClosed (S : Set R) :=
  isClosed_eq (continuous_eval_const (0 : unitInterval)) continuous_const

noncomputable def idf : R := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

lemma idf_mem : idf ∈ S := by
  show ((((0 : unitInterval) : ℝ)) : ℂ) = 0
  simp

lemma orth (y : R) (hy : ∀ x ∈ S, ⟪x, y⟫_R = 0) : y = 0 := by
  have h := hy idf idf_mem
  rw [WithCStarModule.inner_def] at h
  have hpos : ∀ t : unitInterval, (t : ℝ) ≠ 0 → y t = 0 := by
    intro t ht
    have := congrArg (fun f : R => f t) h
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply] at this
    have h2 : star (idf t) ≠ 0 := by
      simp [idf, ht]
    exact (mul_eq_zero.mp this).resolve_right h2
  ext t
  by_cases ht : (t : ℝ) = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst ht0
    let u : ℕ → unitInterval := fun n => ⟨1 / ((n : ℝ) + 2), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith⟩
    have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
      rw [tendsto_subtype_rng]
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
      refine h2.congr ?_
      intro n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, u]
      ring_nf
    have hyu : Filter.Tendsto (fun n => y (u n)) Filter.atTop (nhds (y 0)) :=
      (y.continuous.tendsto 0).comp hu
    have hz : (fun n => y (u n)) = fun _ => (0 : ℂ) := by
      funext n
      apply hpos
      show 1 / ((n : ℝ) + 2) ≠ 0
      positivity
    rw [hz] at hyu
    simpa using (tendsto_nhds_unique hyu tendsto_const_nhds)
  · simpa using hpos t ht

lemma one_not_mem : (1 : R) ∉ S := by
  intro h
  have : (1 : R) 0 = 0 := h
  simp at this

end OMA.P_mo_76969

open scoped ComplexOrder

open OMA.P_mo_76969 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76969.main) := by
  intro h
  have hd := h R R S (by
    intro c x hx
    show (c * x) 0 = 0
    have : x 0 = 0 := hx
    simp [this]) orth
  have hc : closure (S : Set R) = Set.univ := hd.closure_eq
  rw [S_closed.closure_eq] at hc
  apply one_not_mem
  have : (1 : R) ∈ (Set.univ : Set R) := Set.mem_univ _
  rw [← hc] at this
  exact this
