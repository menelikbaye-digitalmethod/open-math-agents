import OMAStatements.S_arxiv_2410_07261

/-!
The list `resistances n` has `2 ^ n` positive entries and is invariant, up to permutation, under
`r ↦ r⁻¹`, because `(series r)⁻¹ = parallel r⁻¹` and `(parallel r)⁻¹ = series r⁻¹`. Since
`parallel r + parallel r⁻¹ = 1`, the parallel values sum to half the length; the other two averages
follow by induction.
-/

namespace A241007261

open OMA.S_arxiv_2410_07261

theorem pos : ∀ n : ℕ, ∀ r ∈ resistances n, (0 : ℚ) < r := by
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [resistances, List.mem_singleton] at hr
    rw [hr]
    norm_num
  | succ n ih =>
    intro r hr
    rw [resistances, List.mem_append, List.mem_map, List.mem_map] at hr
    rcases hr with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have h := ih s hs
      unfold series
      linarith
    · have h := ih s hs
      unfold parallel
      exact div_pos h (by linarith)

theorem len : ∀ n : ℕ, (resistances n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resistances, List.length_append, List.length_map, List.length_map, ih]
    ring

theorem e1 (r : ℚ) (hr : 0 < r) : (series r)⁻¹ = parallel r⁻¹ := by
  have h1 : r ≠ 0 := hr.ne'
  have h2 : r + 1 ≠ 0 := by linarith
  unfold series parallel
  field_simp
  ring

theorem e2 (r : ℚ) (hr : 0 < r) : (parallel r)⁻¹ = series r⁻¹ := by
  have h1 : r ≠ 0 := hr.ne'
  have h2 : r + 1 ≠ 0 := by linarith
  unfold series parallel
  field_simp
  ring

theorem e3 (r : ℚ) (hr : 0 < r) : parallel r + parallel r⁻¹ = 1 := by
  have h1 : r ≠ 0 := hr.ne'
  have h2 : r + 1 ≠ 0 := by linarith
  unfold parallel
  field_simp
  ring

theorem inv_perm : ∀ n : ℕ, ((resistances n).map fun r => r⁻¹).Perm (resistances n) := by
  intro n
  induction n with
  | zero => simp [resistances]
  | succ n ih =>
    have h1 : ((resistances n).map series).map (fun r => r⁻¹)
        = ((resistances n).map fun r => r⁻¹).map parallel := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun r hr => e1 r (pos n r hr)
    have h2 : ((resistances n).map parallel).map (fun r => r⁻¹)
        = ((resistances n).map fun r => r⁻¹).map series := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun r hr => e2 r (pos n r hr)
    rw [resistances, List.map_append, h1, h2]
    exact ((ih.map parallel).append (ih.map series)).trans List.perm_append_comm

theorem par_sum (n : ℕ) :
    ((resistances n).map parallel).sum = ((resistances n).length : ℚ) / 2 := by
  have hperm := ((inv_perm n).map parallel).sum_eq
  have hadd : ((resistances n).map parallel).sum
      + (((resistances n).map fun r => r⁻¹).map parallel).sum = ((resistances n).length : ℚ) := by
    rw [List.map_map, ← List.sum_map_add]
    have h : (resistances n).map (fun r => parallel r + (parallel ∘ fun r => r⁻¹) r)
        = (resistances n).map (fun _ => (1 : ℚ)) :=
      List.map_congr_left fun r hr => e3 r (pos n r hr)
    rw [h]
    simp
  rw [hperm] at hadd
  linarith

theorem ser_sum (n : ℕ) :
    ((resistances n).map series).sum = (resistances n).sum + ((resistances n).length : ℚ) := by
  have h : (resistances n).map series = (resistances n).map (fun r => r + (1 : ℚ)) := rfl
  rw [h, List.sum_map_add]
  simp

theorem res_sum : ∀ n : ℕ, (resistances n).sum = 3 * 2 ^ n / 2 - 1 / 2 := by
  intro n
  induction n with
  | zero =>
    rw [resistances]
    norm_num
  | succ n ih =>
    rw [resistances, List.sum_append, ser_sum, par_sum, ih, len]
    push_cast
    ring

end A241007261

open OMA.S_arxiv_2410_07261 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_07261.main := by
  intro n
  have hp : (0 : ℚ) < 2 ^ n := by positivity
  have hne : (2 : ℚ) ^ n ≠ 0 := hp.ne'
  rw [A241007261.ser_sum, A241007261.par_sum, A241007261.res_sum, A241007261.len]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
