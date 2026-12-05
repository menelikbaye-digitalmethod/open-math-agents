import OMAStatements.S_oeis_a291635

-- Credit: @gblacher2

namespace OMA.R_oeis_a291635_R1

theorem primes_of_mem (p : ℕ) (hp : p ∈ ([7, 13, 19, 43, 103, 229, 349] : List ℕ)) :
    Nat.Prime p ∧ Nat.Prime (p - 2) ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 10) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The finite range consists of the eligible integers up to 4095. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4095 → 1 < n → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

/-- In the tail it suffices to treat integers for which all four-square
representations miss the listed prime patterns. -/
def H2 : Prop :=
  ∀ n : ℕ, 4095 < n → ¬ 4 ∣ n →
    (∀ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n →
      x + 2 * y + 5 * z ∉ ([7, 13, 19, 43, 103, 229, 349] : List ℕ)) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291635.main := by
  intro h1 h2 n hn h4
  by_cases hbound : n ≤ 4095
  · exact h1 n hbound hn h4
  by_cases hseed : ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      x + 2 * y + 5 * z ∈ ([7, 13, 19, 43, 103, 229, 349] : List ℕ)
  · obtain ⟨x, y, z, w, heq, hp⟩ := hseed
    exact ⟨x, y, z, w, heq, primes_of_mem _ hp⟩
  exact h2 n (by omega) h4 (fun x y z w heq hp => hseed ⟨x, y, z, w, heq, hp⟩)

end OMA.R_oeis_a291635_R1
