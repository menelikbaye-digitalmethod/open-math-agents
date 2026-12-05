import OMAStatements.S_oeis_a397443
import Mathlib

/-!
Every `expansion A` is asymptotic to `n log n`. With `y = log n → ∞`,
`expansion A n / (n log n) = 1 + (log y - 1)/y + (log y - A)/y² → 1`, because `log y / y → 0`.
So all the `expansion A` are mutually equivalent (third clause). Hence no target sequence `a` can
be equivalent to `expansion A` exactly when `A = 2`: `expansion 3 ~ expansion 2 ~ a` would force
`3 = 2`. This gives the second clause, and the first clause is its special case
`a = source c`. The last clause is the identity
`expansion A n - expansion B n = n (B - A) / log n`.
-/

namespace OMA.P397443

open OMA.S_oeis_a397443 Filter Asymptotics Topology

lemma tend_h (A : ℝ) :
    Tendsto (fun y : ℝ => 1 + (Real.log y / y - y⁻¹) + (Real.log y / y * y⁻¹ - A * (y⁻¹ * y⁻¹)))
      atTop (𝓝 1) := by
  have t1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have t2 : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add (t1.sub t2)).add
    ((t1.mul t2).sub ((t2.mul t2).const_mul A))
  convert this using 2
  simp

lemma equiv_nlogn (A : ℝ) :
    expansion A ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  apply isEquivalent_of_tendsto_one
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((tend_h A).comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < Real.log n := Real.log_pos hn'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, Pi.div_apply, expansion]
  field_simp
  ring

lemma part3 (A B : ℝ) : expansion A ~[atTop] expansion B :=
  (equiv_nlogn A).trans (equiv_nlogn B).symm

lemma part2 (a : ℕ → ℝ) : ¬ (∀ A : ℝ, (expansion A ~[atTop] a) ↔ A = 2) := by
  intro h
  have h2 := (h 2).mpr rfl
  have h3 := (h 3).mp ((part3 3 2).trans h2)
  norm_num at h3

lemma part4 (A B : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (expansion A n - expansion B n) / ((n : ℝ) / Real.log n) = B - A := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < Real.log n := Real.log_pos hn'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [expansion]
  field_simp
  ring

end OMA.P397443

theorem OMA.solution : type_of% @OMA.S_oeis_a397443.main :=
  ⟨fun _ => OMA.P397443.part2 _, OMA.P397443.part2, OMA.P397443.part3, OMA.P397443.part4⟩
