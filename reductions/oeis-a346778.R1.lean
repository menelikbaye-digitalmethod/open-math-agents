import OMAStatements.S_oeis_a346778

-- Reduction oeis-a346778.R1 of A346778: Least k >= 1 such that {b(1), b(2), ..., b(k)} = {n, n-1, ..., n-k+1} and b(k+1) = n-k where b(1..n) is row n of A088643, or k = 0
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: (a) if 2n-1 is prime then row n starts n, n-1 and k = 1 is admissible;
-- (b) every 2 <= n <= 40 by computing the first k+1 terms of row n for an explicit k.
-- Left open: n > 40 with 2n-1 composite, split by whether 2n-3 is prime
-- (equivalently whether row n starts n, n-2 or goes further down).

namespace OMA.R_oeis_a346778_R1

open OMA.S_oeis_a346778

/-- For `n > 40` with `2n-1` composite but `2n-3` prime (row `n` starts `n, n-2`),
an admissible `k` exists. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → ¬ (2 * n - 1).Prime → (2 * n - 3).Prime → a n ≠ 0

/-- For `n > 40` with both `2n-1` and `2n-3` composite, an admissible `k` exists. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime → a n ≠ 0

theorem ne_of_good {n k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ n - 1)
    (h : ((row n).take k).toFinset = Finset.Icc (n - k + 1) n ∧ (row n)[k]? = some (n - k)) :
    a n ≠ 0 := by
  have hk : k ∈ goodK n := by
    unfold goodK
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h⟩
  unfold a
  have hc : (goodK n).card ≠ 0 := Finset.card_ne_zero.mpr ⟨k, hk⟩
  rw [dif_neg hc]
  have := Finset.min'_mem (goodK n) (Finset.card_pos.mp (Nat.pos_of_ne_zero hc))
  have h1 := (Finset.mem_filter.mp this).1
  rw [Finset.mem_Icc] at h1
  omega

theorem next_top (n : ℕ) (hn : 2 ≤ n) (hp : (2 * n - 1).Prime) :
    nextTerm n {n} n = some (n - 1) := by
  have hmem : n - 1 ∈ candidates n n {n} := by
    unfold candidates
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨by omega, ?_, by omega⟩
    have : n - 1 + n = 2 * n - 1 := by omega
    rw [this]; exact hp
  unfold nextTerm
  rw [dif_pos ⟨_, hmem⟩]
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    unfold candidates at hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    omega
  · exact Finset.le_max' _ _ hmem

theorem prime_case (n : ℕ) (hn : 2 ≤ n) (hp : (2 * n - 1).Prime) : a n ≠ 0 := by
  apply ne_of_good (k := 1) le_rfl (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrow : row (m + 1) = (m + 1) :: (m + 1 - 1) ::
      rowAux (m + 1) m (insert (m + 1 - 1) {m + 1}) (m + 1 - 1) := by
    unfold row
    rw [rowAux, next_top (m + 1) hn hp]
  rw [hrow]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_Icc, Finset.notMem_empty, or_false]
    omega
  · simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346778.main := by
  intro h1 h2 n hn
  by_cases hp : (2 * n - 1).Prime
  · exact prime_case n hn hp
  by_cases hN : 40 < n
  · by_cases hq : (2 * n - 3).Prime
    · exact h1 n hN hp hq
    · exact h2 n hN hp hq
  interval_cases n
  · exact ne_of_good (n := 2) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 3) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 4) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 5) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 6) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 7) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 8) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 9) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 10) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 11) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 12) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 13) (k := 6) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 14) (k := 12) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 15) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 16) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 17) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 18) (k := 6) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 19) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 20) (k := 8) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 21) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 22) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 23) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 24) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 25) (k := 6) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 26) (k := 22) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 27) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 28) (k := 9) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 29) (k := 10) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 30) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 31) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 32) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 33) (k := 6) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 34) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 35) (k := 8) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 36) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 37) (k := 1) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 38) (k := 4) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 39) (k := 6) (by norm_num) (by norm_num) (by decide)
  · exact ne_of_good (n := 40) (k := 1) (by norm_num) (by norm_num) (by decide)

end OMA.R_oeis_a346778_R1
