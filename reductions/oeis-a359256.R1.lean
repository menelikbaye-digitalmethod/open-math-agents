import OMAStatements.S_oeis_a359256

-- Reduction oeis-a359256.R1 of A359256: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number which has not appeared such that all the distinct prime factor
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A359256: step structure and the open surjectivity core

* `H1` (provable, the step structure): every new term is positive and unused. The last term `x`
  is at least `2`, because `1 = a(1)` is used. For `K` above the sum of the terms so far,
  `m = x ^ (K + 1) - x` is unused, and `x + m = x ^ (K + 1)` has only prime factors of `x`, which
  divide `m`. So the `sInf` set is nonempty.
* `H2` (open core): every positive integer occurs.

`main`: `MapsTo` from `H1` and `a(1) = 1`, `a(2) = 2`. `InjOn` holds because `a i ∈ terms k` for
`i ≤ k + 2` while `a (k + 3) = next (terms k) ∉ terms k`. `SurjOn` is `H2`. This follows fleet
worker 1's reduction of `oeis-a373323` (PR #144173).
-/

namespace OMA.R_oeis_a359256_R1

open OMA.S_oeis_a359256

/-- The step structure: every new term is positive and has not occurred before. -/
def H1 : Prop := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

/-- The open core: every positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 2) :
    (terms m).getD i 0 = (terms k).getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [terms_succ, List.getD_append _ _ _ _ (by rw [length_terms]; omega), ih]

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) : a i = (terms k).getD (i - 1) 0 := by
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
  rw [a_eq (k + 1) (k + 3) (by omega) (by omega), terms_succ,
    List.getD_append_right _ _ _ _ (by rw [length_terms]; omega)]
  simp [length_terms]

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by rw [length_terms]; omega)]
  exact List.getElem_mem _

lemma ne_of_lt' (h1 : H1) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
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
    exact (h1 k).2 hmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359256.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [a_add_three]
      exact (h1 k).1
  · intro i hi j hj hij
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt' h1 i j hi' h hij
    · exact ne_of_lt' h1 j i hj' h hij.symm
  · intro m hm
    obtain ⟨n, hn, e⟩ := h2 m hm
    exact ⟨n, hn, e⟩

end OMA.R_oeis_a359256_R1
