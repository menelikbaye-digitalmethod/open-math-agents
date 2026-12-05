import OMAStatements.S_mo_212946
import Mathlib
open OMA.S_mo_212946 Filter MeasureTheory
open scoped Topology
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private def c (r : ℕ) (m : ℤ) : ℂ := (if m = r then 1 else 0) - (if (m : ℤ) + 2 = r ∧ 0 ≤ m then 1 else 0)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212946.main) := by
 intro h
 have hs : ∀ r m, m ∉ modes r → c r m = 0 := by
  intro r m hm
  simp [modes] at hm
  simp only [c]; split_ifs <;> first | simp | omega
  all_goals omega
 have ht : ∀ m : ℤ, Tendsto (fun N => ∑ r ∈ Finset.range N, c r m) atTop (𝓝 0) := by
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (m.toNat + 3)] with N hN
  by_cases hm : 0 ≤ m
  · have he : ∀ r : ℕ, (m = r) = (r = m.toNat) := by intro r; apply propext; omega
    have hf : ∀ r : ℕ, (m + 2 = r ∧ 0 ≤ m) = (r = m.toNat + 2) := by intro r; apply propext; omega
    simp [c, Finset.sum_sub_distrib, he, hf, show m.toNat < N by omega, show m.toNat + 2 < N by omega]
  · simp [c, hm, show ∀ r : ℕ, m ≠ r by intro r; omega]
 obtain ⟨k,hk,-⟩ := h c 0 hs ht (by simp)
 have hz := (hk.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)).sub hk
 have hz' : Tendsto (row c) atTop (𝓝 0) := by simpa [Function.comp_def, Finset.sum_range_succ] using hz
 have hr : ∀ r, 2 ≤ r → row c r = fourierLp 2 (r : ℤ) - fourierLp 2 ((r : ℤ)-2) := by
  intro r hr
  have ha : (r : ℤ) ∈ modes r := by simp [modes]
  have hb : (r : ℤ)-2 ∈ modes r := by simp [modes]; omega
  have he : ∀ m : ℤ, (m + 2 = r ∧ 0 ≤ m) = (m = (r : ℤ)-2) := by intro m; apply propext; omega
  simp [row, c, sub_smul, Finset.sum_sub_distrib, he, ite_smul, ha, hb]
 have hn := hz'.norm
 have hev := hn.eventually (gt_mem_nhds (show ‖(0 : H)‖ < 1 by simp))
 obtain ⟨r,hr2,hlt⟩ := (hev.and (eventually_ge_atTop 2)).exists
 rw [hr r hlt] at hr2
 have ho := orthonormal_fourier (T := 2 * Real.pi)
 have hne : (r : ℤ) ≠ (r : ℤ)-2 := by omega
 have hp := norm_sub_sq (𝕜 := ℂ) (fourierLp (T := 2 * Real.pi) 2 (r : ℤ)) (fourierLp 2 ((r : ℤ)-2))
 rw [ho.1 _, ho.1 _, ho.2 hne] at hp
 simp at hp
 nlinarith [norm_nonneg (fourierLp (T := 2 * Real.pi) 2 (r : ℤ) - fourierLp 2 ((r : ℤ)-2))]
