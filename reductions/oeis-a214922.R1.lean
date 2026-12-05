import OMAStatements.S_oeis_a214922

namespace OMA.R_oeis_a214922_R1

/-- Every n other than 23 is x^2 + y^2 + z^3 + w^3 (the open core). -/
def H1 : Prop := ∀ n : ℕ, n ≠ 23 → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3

/-- 23 is not of that form (a finite check). -/
def H2 : Prop := ¬ ∃ x y z w : ℕ, 23 = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3

lemma h2_true : H2 := by
  rintro ⟨x, y, z, w, h⟩
  have hx : x ≤ 4 := by nlinarith [sq_nonneg y, Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hy : y ≤ 4 := by nlinarith [sq_nonneg x, Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hz : z ≤ 2 := by
    by_contra hc
    have : 27 ≤ z ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ z ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hw : w ≤ 2 := by
    by_contra hc
    have : 27 ≤ w ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ w ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214922.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    exact h (h1 n hn)
  · rintro rfl
    exact h2

end OMA.R_oeis_a214922_R1
