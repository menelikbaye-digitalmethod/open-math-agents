import OMAStatements.S_oeis_a360209

-- Reduction oeis-a360209.R1 of A360209: Lexicographically earliest infinite sequence of distinct positive numbers such that, for n > 2, a(n) shares a factor with a(n-2) +
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a360209_R1

open OMA.S_oeis_a360209

/-- The open core (Shannon's conjecture): every positive integer occurs in the sequence. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- The step structure: every new term is positive and has not occurred before. The candidate set
is never empty, because some prime divides `a(n-2) + a(n-1)` but not `a(n-2)` (this holds at the
start and is carried forward by the extra criterion), and its large powers qualify. -/
def H2 : Prop := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

lemma a_one : a 1 = 1 := by
  simp [a]

lemma a_two : a 2 = 2 := by
  simp [a, terms]

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  unfold a
  rw [if_neg (by omega), show k + 3 - 2 = k + 1 by omega]
  rfl

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) : a i ∈ terms k := by
  induction k generalizing i with
  | zero =>
    interval_cases i
    · rw [a_one]
      simp [terms]
    · rw [a_two]
      simp [terms]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact List.mem_cons_of_mem _ (ih i hi (by omega))
    · obtain rfl : i = k + 3 := by omega
      rw [a_add_three]
      exact List.mem_cons_self

lemma ne_of_lt (h2 : H2) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    rw [a_one, a_two]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_add_three]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h2 k).2 hmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360209.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [a_add_three]
      exact (h2 k).1
  · intro i hi j hj hij
    simp only [Set.mem_setOf_eq] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt h2 i j hi h hij
    · exact ne_of_lt h2 j i hj h hij.symm
  · intro k hk
    obtain ⟨n, hn, hnk⟩ := h1 k hk
    exact ⟨n, hn, hnk⟩

end OMA.R_oeis_a360209_R1
