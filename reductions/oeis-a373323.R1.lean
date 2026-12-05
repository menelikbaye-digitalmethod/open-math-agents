import OMAStatements.S_oeis_a373323

-- Reduction oeis-a373323.R1 of A373323: a(1,2) = 1,2; i = a(n-2), j = a(n-1). For n > 2 a(n) is least novel k (with A001221(k) != w if A001221(i) = A001221(j) = w), such
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373323_R1

open OMA.S_oeis_a373323

/-- The open core: every positive integer occurs, and the primes occur in increasing order. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    ∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n

/-- The step structure: every new term is positive and has not occurred before. The candidate set
is never empty: with a prime `q > max(2, i*j)` and `e` large, `2^e * primorial (q-1)` and
`2^e * primorial (q-1) * q` both give a primorial kernel, and their omegas differ by one. -/
def H2 : Prop := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma rev_terms_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 2) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [rev_terms_succ, List.getD_append _ _ _ _ (by simp [length_terms]; omega), ih]

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) :
    a i = (terms k).reverse.getD (i - 1) 0 := by
  unfold a
  rcases le_total i k with h | h
  · exact (stable i k (i - 1) h (by omega)).symm
  · exact stable k i (i - 1) h (by omega)

lemma a_one : a 1 = 1 := by
  rw [a_eq 0 1 le_rfl (by omega)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [a_eq 0 2 (by omega) (by omega)]
  rfl

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [a_eq (k + 1) (k + 3) (by omega) (by omega), rev_terms_succ,
    List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by simp [length_terms]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373323.main := by
  intro h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, h1.2⟩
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
  · intro m hm
    obtain ⟨n, hn, hnm⟩ := h1.1 m hm
    exact ⟨n, hn, hnm⟩

end OMA.R_oeis_a373323_R1
