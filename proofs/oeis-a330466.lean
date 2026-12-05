import OMAStatements.S_oeis_a330466

open Finset OMA.S_oeis_a330466

/- The closed form k(a+k) identifies the admissible k directly with the
smaller factors of n. These already lie in range (n+1). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a330466.main := by
  classical
  intro n hn
  have total (a k : ℕ) : partitionTotal a k = k*(a+k) := by
    unfold partitionTotal
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  let D := n.divisors.filter (· ≤ n.sqrt)
  have occurs (k : ℕ) : (∃ a, partitionTotal a k = n) ↔ k ∈ D := by
    simp only [D, total, mem_filter, Nat.mem_divisors, Nat.le_sqrt]
    constructor
    · aesop
    · rintro ⟨⟨⟨b,rfl⟩, _⟩, h⟩
      have hk : 0 < k := Nat.pos_of_mul_pos_right hn
      exact ⟨b-k, by rw [Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left h hk)]⟩
  have hsub : D ⊆ range (n+1) := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)))
  simp only [rowEntry, occurs, sum_ite_mem, inter_eq_right.mpr hsub]
  rfl
