import OMAStatements.S_oeis_a352968

-- Reduction oeis-a352968.R1 of A352968: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not appeared that shares a factor with min(a(n-2),a(n
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A352968: step structure and the open surjectivity core

* `H1` (provable, the step structure): every new term is positive and unused. The two newest
  terms stay at least `2` (they start as `3, 2`, and every new term is positive and differs from
  the used value `1`). So `c = min` of them is at least `2`, and `c * (sum + 1)` is unused and
  shares the factor `c`. The `sInf` set is nonempty.
* `H2` (open core, see notes #435376 and #557399): every positive integer occurs.

`main`: `MapsTo` from `H1` and `a 1, a 2, a 3 = 1, 2, 3`. `InjOn` holds because `a i ∈ terms k` for
`1 ≤ i ≤ k + 3` while `a (k + 4) = next (terms k) ∉ terms k`. `SurjOn` is `H2`. This follows fleet
worker 1's reduction of `oeis-a373323` (PR #144173).
-/

namespace OMA.R_oeis_a352968_R1

open OMA.S_oeis_a352968

/-- The step structure: every new term is positive and has not occurred before. -/
def H1 : Prop := ∀ j : ℕ, 0 < next (terms j) ∧ next (terms j) ∉ terms j

/-- The open core: every positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

lemma length_terms (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

lemma rev_terms_succ (j : ℕ) :
    (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 3) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [rev_terms_succ, List.getD_append _ _ _ _ (by simp [length_terms]; omega), ih]

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i = (terms k).reverse.getD (i - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total i k with h | h
  · exact (stable i k (i - 1) h (by omega)).symm
  · exact stable k i (i - 1) h (by omega)

lemma a_one : a 1 = 1 := by
  rw [a_eq 0 1 le_rfl (by omega)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [a_eq 0 2 (by omega) (by omega)]
  rfl

lemma a_three : a 3 = 3 := by
  rw [a_eq 0 3 (by omega) (by omega)]
  rfl

lemma a_add_four (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq (k + 1) (k + 4) (by omega) (by omega), rev_terms_succ,
    List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by simp [length_terms]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

lemma ne_of_lt' (h1 : H1) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 4 with h | h
  · interval_cases j <;> interval_cases i <;> simp [a_one, a_two, a_three]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    rw [a_add_four]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h1 k).2 hmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352968.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]
        omega
      · rw [a_three]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [a_add_four]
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

end OMA.R_oeis_a352968_R1
