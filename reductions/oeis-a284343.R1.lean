import OMAStatements.S_oeis_a284343

-- Credit: @gblacher2

namespace OMA.R_oeis_a284343_R1

/-- The finite range covers all coefficients. The remaining cases only need integers
outside that range which are indivisible by four. -/
def H1 : Prop :=
  ∀ c : ℕ, c = 1 ∨ c = 2 ∨ c = 4 → ∀ n : ℕ, n ≤ 150 → ∃ x y z w : ℕ, y ≤ z ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j)

def H2 : Prop :=
  ∀ c : ℕ, c = 1 ∨ c = 2 ∨ c = 4 → ∀ n : ℕ, 150 < n → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j)

/-- Doubling the witnesses multiplies their squared sum by four. The coefficient
cycles through 2, 4 and 1 when choosing the corresponding smaller case. -/
lemma scale_two (c c' : ℕ) (k : ℕ) (hcc : (2 : ℤ) * c = 8 ^ k * c')
    {n : ℕ}
    (h : ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c' : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c' : ℤ) * (2 * x + y - z) = 8 ^ j)) :
    ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 4 * n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j) := by
  obtain ⟨x, y, z, w, hyz, hn, hlin⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by omega, ?_, ?_⟩
  · rw [← hn]
    ring
  · have heq :
        (c : ℤ) * (2 * (↑(2 * x) : ℤ) + ↑(2 * y) - ↑(2 * z)) =
          8 ^ k * ((c' : ℤ) * (2 * x + y - z)) := by
      push_cast
      calc
        _ = ((2 : ℤ) * c) * (2 * x + y - z) := by ring
        _ = _ := by rw [hcc, mul_assoc]
    rw [heq]
    rcases hlin with hzero | ⟨j, hj⟩
    · exact Or.inl (by rw [hzero, mul_zero])
    · exact Or.inr ⟨k + j, by rw [hj, pow_add]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284343.main := by
  intro h1 h2 c hc n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n ≤ 150
    · exact h1 c hc n hn
    · by_cases hd : 4 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm : m < 4 * m := by omega
        rcases hc with rfl | rfl | rfl
        · exact scale_two 1 2 0 (by norm_num) (ih m hm 2 (Or.inr (Or.inl rfl)))
        · exact scale_two 2 4 0 (by norm_num) (ih m hm 4 (Or.inr (Or.inr rfl)))
        · exact scale_two 4 1 1 (by norm_num) (ih m hm 1 (Or.inl rfl))
      · exact h2 c hc n (by omega) hd

end OMA.R_oeis_a284343_R1
