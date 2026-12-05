import OMAStatements.S_mo_159561

namespace OMA.S_mo_159561

private def admits {m n : ℕ} (A : Rows m n) (b : Fin m → ℝ) (z : Fin n → ℤ) : Prop :=
  feasible A b (fun j => (z j : ℝ)) ∧ ∀ j, z j = 0 ∨ z j = 1

private theorem bound {m n : ℕ} {A : Rows m n} {b : Fin m → ℝ} {z : Fin n → ℤ}
    (h : admits A b z) (i : Fin m) : b i ≤ ∑ j, max 0 (A i j) := by
  apply (h.1 i).trans (Finset.sum_le_sum _)
  intro j _
  rcases h.2 j with e | e <;> simp [e]

private theorem extend {m n : ℕ} (A : Rows m (n+1)) (b : Fin m → ℝ)
    (a : ℤ) (ha : a = 0 ∨ a = 1) (z : Fin n → ℤ) :
    admits A b (Fin.cons a z) ↔
      admits (fun i j => A i j.succ) (fun i => b i - A i 0 * (a : ℝ)) z := by
  have hf : feasible A b (fun j => ((Fin.cons (α := fun _ => ℤ) a z j : ℤ) : ℝ)) ↔
      feasible (fun i j => A i j.succ) (fun i => b i - A i 0 * (a : ℝ)) (fun j => (z j : ℝ)) := by
    simp only [feasible, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_le_iff_le_add']
  refine and_congr hf ⟨fun h j => ?_, fun h j => ?_⟩
  · exact h j.succ
  · exact Fin.cases ha h j

private theorem enumSpec {m : ℕ} (n : ℕ) (A : Rows m n) (b : Fin m → ℝ) (z : Fin n → ℤ) :
    z ∈ points n A b ↔ admits A b z := by
  induction n generalizing b with
  | zero =>
    have eqz : z = Fin.elim0 := funext fun j => j.elim0
    by_cases h : ∀ i, b i ≤ 0 <;> simp [points, admits, feasible, eqz, h]
  | succ n ih =>
    by_cases h : ∀ i, b i ≤ ∑ j, max 0 (A i j)
    · rw [points, if_pos h, List.mem_append]
      constructor
      · rintro (hz | hz)
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
          apply (extend A b 0 (Or.inl rfl) w).mpr
          simpa using (ih _ _ w).mp hw
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
          apply (extend A b 1 (Or.inr rfl) w).mpr
          simpa using (ih _ _ w).mp hw
      · intro hz
        have hh := hz.2 0
        let w := Fin.tail z
        have eqw : Fin.cons (z 0) w = z := Fin.cons_self_tail z
        have ht := (extend A b (z 0) hh w).mp (eqw.symm ▸ hz)
        rcases hh with e | e
        · left
          apply List.mem_map.mpr
          refine ⟨w, (ih _ _ w).mpr ?_, e ▸ eqw⟩
          simpa [e] using ht
        · right
          apply List.mem_map.mpr
          refine ⟨w, (ih _ _ w).mpr ?_, e ▸ eqw⟩
          simpa [e] using ht
    · rw [points, if_neg h]
      exact ⟨by simp, fun hz => False.elim (h (bound hz))⟩

end OMA.S_mo_159561

open OMA.S_mo_159561 in
theorem OMA.solution : type_of% @OMA.S_mo_159561.main := by
  intro m n A b _ cube _ z
  rw [enumSpec]
  refine ⟨And.left, fun hf => ⟨hf, fun j => ?_⟩⟩
  obtain ⟨h0,h1⟩ := cube _ hf j
  have lo : 0 ≤ z j := by exact_mod_cast h0
  have hi : z j ≤ 1 := by exact_mod_cast h1
  omega
