import OMAStatements.S_oeis_a094339

-- Reduction oeis-a094339.R1 of A094339: Beginning with 2, least number not occurring earlier that divides the sum of all previous terms.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- main proves the permutation property from two statements. H2 is the step structure of the
-- definition: each new term is the least unused positive divisor of the running sum. H1 says that
-- every m >= 1 divides the running sum infinitely often. The argument is a mex induction: once
-- every number below m has appeared, the next time m divides the running sum, m is the least
-- unused divisor, so it is the next term. Uniqueness is injectivity, since a new term is unused.

namespace OMA.R_oeis_a094339_R1

open OMA.S_oeis_a094339

/-- The open core: every `m ≥ 1` divides the sum of the first `n` terms for infinitely many `n`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n, N ≤ n ∧ m ∣ (prefixList n).sum

/-- The step structure (provable from the definition): for `n ≥ 1` the prefix grows by `a (n+1)`,
which is positive, unused, divides the running sum, and is the least such number. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    prefixList (n + 1) = prefixList n ++ [a (n + 1)] ∧ a (n + 1) ∉ prefixList n ∧
      1 ≤ a (n + 1) ∧ a (n + 1) ∣ (prefixList n).sum ∧
      ∀ m : ℕ, 1 ≤ m → m ∉ prefixList n → m ∣ (prefixList n).sum → a (n + 1) ≤ m

/-- Under `H2`, the prefix of length `n` holds exactly the terms `a 1, ..., a n`. -/
theorem mem_prefixList (h2 : H2) (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    x ∈ prefixList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    have ha : a 1 = 2 := rfl
    simp only [prefixList, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, ha⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      obtain rfl : i = 1 := by omega
      exact ha
  | succ n hn ih =>
    rw [(h2 n hn).1, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi1, hin, rfl⟩ | rfl)
      · exact ⟨i, hi1, by omega, rfl⟩
      · exact ⟨n + 1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hin, rfl⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact Or.inl ⟨i, hi1, by omega, rfl⟩
      · obtain rfl : i = n + 1 := by omega
        exact Or.inr rfl

theorem mem_prefixList_mono (h2 : H2) {N n x : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n)
    (hx : x ∈ prefixList N) : x ∈ prefixList n := by
  obtain ⟨i, hi1, hiN, hi⟩ := (mem_prefixList h2 N hN x).mp hx
  exact (mem_prefixList h2 n (le_trans hN hNn) x).mpr ⟨i, hi1, le_trans hiN hNn, hi⟩

/-- The terms are pairwise distinct. -/
theorem a_injective (h2 : H2) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro he
  have hj1 : 1 ≤ j - 1 := by omega
  have hnot := (h2 (j - 1) hj1).2.1
  rw [show j - 1 + 1 = j by omega] at hnot
  exact hnot ((mem_prefixList h2 (j - 1) hj1 (a j)).mpr ⟨i, hi, by omega, he⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094339.main := by
  intro h1 h2
  -- every `m ≥ 1` occurs, by strong induction on `m`
  have hsurj : ∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      -- a time `N` by which every number in `[1, m)` has occurred
      have hN : ∀ k, k ≤ m → ∃ N, 1 ≤ N ∧ ∀ y, 1 ≤ y → y < k → y ∈ prefixList N := by
        intro k
        induction k with
        | zero => exact fun _ => ⟨1, le_rfl, fun y _ hy => absurd hy (Nat.not_lt_zero y)⟩
        | succ k ihk =>
          intro hk
          obtain ⟨N, hN1, hNall⟩ := ihk (by omega)
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0
            exact ⟨N, hN1, fun y hy1 hy => absurd hy (by omega)⟩
          · obtain ⟨i, hi1, hi⟩ := ih k (by omega) hk0
            refine ⟨max N i, le_trans hN1 (le_max_left N i), fun y hy1 hy => ?_⟩
            rcases Nat.lt_or_ge y k with hyk | hyk
            · exact mem_prefixList_mono h2 hN1 (le_max_left N i) (hNall y hy1 hyk)
            · obtain rfl : y = k := by omega
              exact (mem_prefixList h2 (max N i) (le_trans hN1 (le_max_left N i)) y).mpr
                ⟨i, hi1, le_max_right N i, hi⟩
      obtain ⟨N, hN1, hNall⟩ := hN m le_rfl
      obtain ⟨n, hNn, hdiv⟩ := h1 m hm N
      have hn1 : 1 ≤ n := le_trans hN1 hNn
      by_cases hin : m ∈ prefixList n
      · obtain ⟨i, hi1, -, hi⟩ := (mem_prefixList h2 n hn1 m).mp hin
        exact ⟨i, hi1, hi⟩
      · refine ⟨n + 1, by omega, ?_⟩
        obtain ⟨-, hnot, hpos, -, hmin⟩ := h2 n hn1
        have hle : a (n + 1) ≤ m := hmin m hm hin hdiv
        by_contra hne
        exact hnot (mem_prefixList_mono h2 hN1 hNn
          (hNall (a (n + 1)) hpos (lt_of_le_of_ne hle hne)))
  intro m hm
  obtain ⟨n, hn1, hn⟩ := hsurj m hm
  refine ⟨n, ⟨hn1, hn⟩, ?_⟩
  rintro j ⟨hj1, hj⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact a_injective h2 hj1 h (hj.trans hn.symm)
  · exact a_injective h2 hn1 h (hn.trans hj.symm)

end OMA.R_oeis_a094339_R1
