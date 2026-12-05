import OMAStatements.S_mo_368060
import Mathlib

open Filter Topology

private theorem coeff_vanish {m : ℕ} (α : Fin m → ℂ)
    (ha : Function.Injective α) (hn : ∀ i, ‖α i‖ = 1)
    (s : Finset (Fin m)) (c : Fin m → ℂ)
    (h : Tendsto (fun n : ℕ => ∑ j ∈ s, c j * α j ^ n) atTop (𝓝 0)) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s has ih =>
    let d : Fin m → ℂ := fun j => c j * (α j - α a)
    have hshift : Tendsto (fun n : ℕ => ∑ j ∈ insert a s, c j * α j ^ (n + 1)) atTop (𝓝 0) :=
      h.comp (tendsto_add_atTop_nat 1)
    have hmul := tendsto_const_nhds (x := α a) |>.mul h
    have hdiff : Tendsto (fun n : ℕ => ∑ j ∈ s, d j * α j ^ n) atTop (𝓝 0) := by
      have ht := hshift.sub hmul
      rw [mul_zero, sub_zero] at ht
      convert ht using 1
      ext n
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has]
      have hzero : c a * α a ^ (n + 1) - α a * (c a * α a ^ n) = 0 := by
        rw [pow_succ]
        ring
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      simp only [d, pow_succ]
      ring
    have hc : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hja : α j ≠ α a := fun he => has ((ha he) ▸ hj)
      rcases mul_eq_zero.mp (ih d hdiff j hj) with hz | hz
      · exact hz
      · exact (hja (sub_eq_zero.mp hz)).elim
    have hsingle : Tendsto (fun n : ℕ => c a * α a ^ n) atTop (𝓝 0) := by
      convert h using 1
      ext n
      rw [Finset.sum_insert has, Finset.sum_eq_zero (fun j hj => by rw [hc j hj, zero_mul]), add_zero]
    have hnorm : Tendsto (fun _ : ℕ => ‖c a‖) atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow, hn] using hsingle.norm
    have haz : c a = 0 := by
      have hcst : Tendsto (fun _ : ℕ => ‖c a‖) atTop (𝓝 ‖c a‖) := tendsto_const_nhds
      exact norm_eq_zero.mp (tendsto_nhds_unique hcst hnorm)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact haz
    · exact hc i hi

theorem OMA.solution : type_of% @OMA.S_mo_368060.main := by
  intro m c α ha hn hne h
  obtain ⟨i, hi⟩ := hne
  exact hi (coeff_vanish α ha hn Finset.univ c h i (Finset.mem_univ i))