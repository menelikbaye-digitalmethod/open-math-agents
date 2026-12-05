import FormalConjectures.ErdosProblems.«441»

/-!
Shorter version of the merged proof (#546, #13914): the same argument (the elements up to sqrt N
inject into Icc 1 (sqrt N), and N / a is injective on the larger ones because lcm a b ≤ N),
with the real-number step done by Real.le_sqrt.
-/

open Nat Finset

lemma L (N a b : ℕ) (ha : 0 < a) (hab : a < b) (hl : a.lcm b ≤ N) : N / b < N / a := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  have h := Nat.dvd_sub (Nat.gcd_dvd_right a (a + c)) (Nat.gcd_dvd_left a (a + c))
  rw [Nat.add_sub_cancel_left] at h
  have := Nat.mul_le_mul (le_of_dvd (by omega) h) hl
  refine (le_div_iff_mul_le ha).2 (Nat.le_of_mul_le_mul_right (?_ : _ * (a + c) ≤ N * _) (by omega))
  nlinarith [Nat.gcd_mul_lcm a (a + c), Nat.mul_le_mul_right a (div_mul_le_self N (a + c))]

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.erdos_upper_bound := by
  refine ⟨0, fun N => ?_⟩
  have : Erdos441.g N ≤ 2 * sqrt N := csSup_le' fun _ ⟨A, hA, hl, e⟩ => e ▸ by
    rw [← card_filter_add_card_filter_not (fun a => a * a ≤ N)]
    have := (card_le_card fun a ha => mem_Icc.2 ⟨(mem_Icc.1 (hA (mem_filter.1 ha).1)).1,
      le_sqrt.2 (mem_filter.1 ha).2⟩).trans (card_Icc 1 (sqrt N)).le
    have : #(A.filter fun a => ¬ a * a ≤ N) ≤ #(Icc 1 (sqrt N)) := by
      refine card_le_card_of_injOn (N / ·) (fun a ha => ?_) fun a ha b hb e => ?_ <;>
        simp only [coe_filter, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc] at *
      · have h := mem_Icc.1 (hA ha.1)
        have : N / a < a := (div_lt_iff_lt_mul (by omega)).2 (by omega)
        exact ⟨div_pos h.2 (by omega), le_sqrt.2 ((Nat.mul_le_mul_left _ this.le).trans (div_mul_le_self N a))⟩
      · have := mem_Icc.1 (hA ha.1); have := mem_Icc.1 (hA hb.1)
        rcases lt_trichotomy a b with h | h | h
        · exact absurd e (L N a b (by omega) h (hl a ha.1 b hb.1)).ne'
        · exact h
        · exact absurd e (L N b a (by omega) h (hl b hb.1 a ha.1)).ne
    simp at *
    omega
  rw [add_zero, Real.le_sqrt (by positivity) (by positivity)]
  have : (Erdos441.g N : ℝ) ≤ 2 * sqrt N := by exact_mod_cast this
  have : ((sqrt N : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast sqrt_le' N
  nlinarith [(Erdos441.g N).cast_nonneg (α := ℝ)]
