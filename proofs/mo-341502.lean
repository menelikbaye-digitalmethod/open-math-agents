import OMAStatements.S_mo_341502

namespace Mo341502Counterexample
open Set Function MeasureTheory TopologicalSpace
open OMA.S_mo_341502

private def shear (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2 ^ 2, z.2)
private def line (x : ℝ) : ℝ × ℝ := (x, 0)
private def offAxis : Set (ℝ × ℝ) := {z | z.2 ≠ 0}
private noncomputable def mu : Measure (ℝ × ℝ) := volume + Measure.map line volume

private theorem shear_injective : Injective shear := by
  intro a b e
  have es := congrArg (fun z : ℝ × ℝ => z.2) e
  have ef := congrArg (fun z : ℝ × ℝ => z.1) e
  change a.2 = b.2 at es
  change a.1 + a.2 ^ 2 = b.1 + b.2 ^ 2 at ef
  have e₂ := es
  have e₁ := ef
  rw [e₂] at e₁
  exact Prod.ext (add_right_cancel e₁) e₂

private theorem shear_continuous : Continuous shear := by
  unfold shear
  fun_prop

private theorem shear_nonaffine : ¬ ∃ g : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), ∀ x, shear x = g x := by
  rintro ⟨g, hg⟩
  let a : ℝ × ℝ := (0, 0)
  let b : ℝ × ℝ := (0, 2)
  have hm := g.map_midpoint (R := ℝ) a b
  rw [← hg, ← hg, ← hg] at hm
  have hf := congrArg Prod.fst hm
  norm_num [a, b, shear, midpoint_eq_smul_add, invOf_eq_inv] at hf

private theorem offAxis_dense : Dense offAxis := by
  have h : Dense ((univ : Set ℝ) ×ˢ ({(0 : ℝ)}ᶜ : Set ℝ)) :=
    dense_univ.prod (dense_compl_singleton (0 : ℝ))
  exact h.mono (by intro z hz; exact hz.2)

private theorem offAxis_open : IsOpen offAxis := by
  have h : IsOpen ({(0 : ℝ)}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  exact h.preimage continuous_snd

private theorem line_measurable : Measurable line := measurable_id.prodMk measurable_const

private theorem mu_no_atoms (z : ℝ × ℝ) : mu {z} = 0 := by
  have hz : line ⁻¹' {z} ⊆ ({z.1} : Set ℝ) := by
    intro t ht
    exact congrArg Prod.fst (mem_singleton_iff.mp ht)
  have hle : (volume : Measure ℝ) (line ⁻¹' {z}) ≤ 0 := by
    simpa only [measure_singleton] using (measure_mono (μ := (volume : Measure ℝ)) hz)
  rw [mu, Measure.add_apply, Measure.map_apply line_measurable (measurableSet_singleton _),
      measure_singleton, zero_add]
  exact le_antisymm hle bot_le

private theorem mu_open_pos (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hne : U.Nonempty) : 0 < mu U := by
  rw [mu, Measure.add_apply]
  exact lt_of_lt_of_le (hU.measure_pos (volume : Measure (ℝ × ℝ)) hne) le_self_add

private theorem iterate_snd (n : ℕ) (z : ℝ × ℝ) : ((shear^[n]) z).2 = z.2 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

private theorem axis_missed : {z : ℝ × ℝ | z.2 = 0} ⊆ (orb shear offAxis)ᶜ := by
  intro z hz horb
  simp only [orb, mem_iUnion, mem_range] at horb
  obtain ⟨w, hw, n, rfl⟩ := horb
  exact hw ((iterate_snd n w) ▸ hz)

private theorem mu_orbit_compl_ne_zero : mu (orb shear offAxis)ᶜ ≠ 0 := by
  let S : Set (ℝ × ℝ) := {z | z.2 = 0}
  have hS : MeasurableSet S := (isClosed_eq continuous_snd continuous_const).measurableSet
  have hpre : line ⁻¹' S = univ := by ext x; simp [S, line]
  have hlt : 0 < mu S := by
    rw [mu, Measure.add_apply, Measure.map_apply line_measurable hS, hpre]
    exact lt_of_lt_of_le (isOpen_univ.measure_pos (volume : Measure ℝ) Set.univ_nonempty) le_add_self
  exact (lt_of_lt_of_le hlt (measure_mono axis_missed)).ne'

end Mo341502Counterexample

open Mo341502Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro h
  exact mu_orbit_compl_ne_zero
    (h (ℝ × ℝ) shear shear_injective shear_continuous shear_nonaffine
      offAxis offAxis_dense offAxis_open.isGδ mu mu_no_atoms mu_open_pos)
