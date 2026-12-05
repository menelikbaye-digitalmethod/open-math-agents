import OMAStatements.S_oeis_a204137

-- Reduction oeis-a204137.R1 of A204137: Triangle T(r+1,c) = |T(r,c) - T(r,c+1)| of positive integers such that T(r,c) is prime iff r=1 and no number occurs twice.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a204137_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

/-- Every finite greedy prefix admits a valid prime extension. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ Valid (rowList n ++ [p])

/-- A prime that never occurs is admissible arbitrarily late. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ c : ℕ, row c ≠ p) →
    ∀ threshold : ℕ, ∃ n : ℕ, threshold ≤ n ∧ Valid (rowList n ++ [p])

/-- Every positive even nonprime appears in the interior. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ m.Prime → Even m →
    ∃ r c : ℕ, 0 < r ∧ 0 < c ∧ T r c = m

/-- Every positive odd nonprime appears on the left edge. -/
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ m.Prime → Odd m → ∃ r : ℕ, 0 < r ∧ T r 0 = m

lemma rowList_length (n : ℕ) : (rowList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rowList, ih]

lemma rowList_getD {n i : ℕ} (hi : i < n) : (rowList n).getD i 0 = row i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [rowList, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa [rowList_length] using h),
        ← List.getD_eq_getElem?_getD]
      exact ih h
    · have e : i = n := by omega
      subst i
      rw [row, rowList, List.getLastD_concat, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [rowList_length])]
      simp [rowList_length]

lemma row_injective (extensions : H1) : Function.Injective row := by
  intro a b equal
  let n := max a b
  have ha : a < n + 1 := Nat.lt_succ_of_le (le_max_left a b)
  have hb : b < n + 1 := Nat.lt_succ_of_le (le_max_right a b)
  obtain ⟨p, hp, valid⟩ := extensions n
  have nonempty : Set.Nonempty {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} :=
    ⟨p, hp, valid⟩
  have prefixValid : Valid (rowList (n + 1)) := by
    rw [rowList]
    exact (Nat.sInf_mem nonempty).2
  have sameIndex := prefixValid.2 0 a 0 b
    (by simpa only [rowList_length, zero_add] using ha)
    (by simpa only [rowList_length, zero_add] using hb)
  exact (sameIndex (by simpa only [tab, rowList_getD ha, rowList_getD hb] using equal)).2

lemma primes_in_row (extensions : H1) (frequent : H2) (p : ℕ) (hp : p.Prime) :
    ∃ c : ℕ, row c = p := by
  by_contra! missing
  have finiteSmall : {c : ℕ | row c ≤ p}.Finite :=
    (Set.finite_le_nat p).preimage (row_injective extensions).injOn
  obtain ⟨bound, hbound⟩ := finiteSmall.bddAbove
  obtain ⟨n, hn, allowed⟩ := frequent p hp missing (bound + 1)
  have small : row n ≤ p := by
    rw [row, rowList, List.getLastD_concat]
    exact Nat.sInf_le (show p ∈ {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} from ⟨hp, allowed⟩)
  have tooSmall : n ≤ bound := hbound small
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a204137.main := by
  intro extensions frequent evenInterior oddEdge
  refine ⟨primes_in_row extensions frequent, ?_⟩
  intro m positive
  by_cases prime : m.Prime
  · obtain ⟨c, hc⟩ := primes_in_row extensions frequent m prime
    exact ⟨0, c, hc⟩
  rcases Nat.even_or_odd m with even | odd
  · obtain ⟨r, c, _, _, h⟩ := evenInterior m positive prime even
    exact ⟨r, c, h⟩
  · obtain ⟨r, _, h⟩ := oddEdge m positive prime odd
    exact ⟨r, 0, h⟩

end OMA.R_oeis_a204137_R1
