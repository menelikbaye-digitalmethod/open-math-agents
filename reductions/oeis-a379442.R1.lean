import OMAStatements.S_oeis_a379442

-- Reduction oeis-a379442.R1 of A379442: neighbours whose prime exponents differ by exactly one
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A379442: the permutation property from recurring compatible terms

Call a term `x` *compatible* with `m` when `m` and `x` share a factor and, for every prime
dividing `x` or `m`, the exponents in `x` and `m` differ by exactly one. This is the condition
under which `m` may follow `x` in the sequence.

* `H1`: for every prime `p`, terms compatible with `p` occur at arbitrarily large indices.
* `H2`: the same for every composite `m ≥ 4` (stated as `2 ≤ m`, `m` not prime).

The reduction proves the rest:
* injectivity on `n ≥ 1`, with no hypothesis: a term of index `≥ 3` differs from all earlier
  terms by the defining rule, and `a 1 = 1 ≠ 2 = a 2`;
* surjectivity by strong induction on `m`: `1 = a 1`; for `m ≥ 2` choose `K` beyond the first
  occurrences of all smaller positive values and a term `a n` with `n ≥ K + 2` compatible with
  `m`; if `m` has not occurred up to index `n`, it is a candidate for `a (n + 1)`, so
  `a (n + 1) ≤ m` by minimality, while `a (n + 1)` is positive and differs from all earlier terms,
  which include every positive value below `m`; so `a (n + 1) = m`.
-/

namespace OMA.R_oeis_a379442_R1

open OMA.S_oeis_a379442

/-- Terms compatible with a prime recur. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ p : ℕ, p.Prime → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime p (a n) ∧ ExpDiffOne (a n) p

/-- Terms compatible with a composite number recur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379442.main := by
  intro h1 h2 a ha
  have elig : ∀ m : ℕ, 2 ≤ m → ∀ K : ℕ,
      ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m := by
    intro m hm K
    by_cases hp : m.Prime
    · exact h1 a ha m hp K
    · exact h2 a ha m hm hp K
  obtain ⟨ha1, ha2, hrec⟩ := ha
  -- a later term differs from every earlier one
  have key : ∀ i j : ℕ, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    by_cases hj3 : 3 ≤ j
    · obtain ⟨⟨_, hfresh, _, _⟩, _⟩ := hrec j hj3
      exact hfresh i hi hij
    · have ei : i = 1 := by omega
      have ej : j = 2 := by omega
      rw [ei, ej, ha1, ha2]
      norm_num
  constructor
  · intro i hi j hj hij
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j hi' h hij
    · exact key j i hj' h hij.symm
  · intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm1 : m = 1
      · exact ⟨1, le_refl 1, by rw [ha1, hm1]⟩
      have hK : ∃ K : ℕ, ∀ m' : ℕ, 0 < m' → m' < m → ∃ i : ℕ, 1 ≤ i ∧ i < K ∧ a i = m' := by
        choose! idx hidx using ih
        refine ⟨(Finset.range m).sup idx + 1, ?_⟩
        intro m' hm' hlt
        obtain ⟨hi1, hi2⟩ := hidx m' hlt hm'
        refine ⟨idx m', hi1, ?_, hi2⟩
        have := Finset.le_sup (f := idx) (Finset.mem_range.mpr hlt)
        omega
      obtain ⟨K, hK⟩ := hK
      obtain ⟨n, hn, hcop, hexp⟩ := elig m (by omega) (K + 2)
      by_cases hused : ∃ j : ℕ, 1 ≤ j ∧ j < n + 1 ∧ a j = m
      · obtain ⟨j, hj1, _, hj⟩ := hused
        exact ⟨j, hj1, hj⟩
      · refine ⟨n + 1, by omega, ?_⟩
        obtain ⟨⟨hpos', hfresh, _, _⟩, hlb⟩ := hrec (n + 1) (by omega)
        have hmem : m ∈ {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n + 1 → a j ≠ m) ∧
            ¬ Nat.Coprime m (a (n + 1 - 1)) ∧ ExpDiffOne (a (n + 1 - 1)) m} := by
          refine ⟨hm, ?_, ?_, ?_⟩
          · intro j hj1 hj2 hj
            exact hused ⟨j, hj1, hj2, hj⟩
          · rw [Nat.add_sub_cancel]
            exact hcop
          · rw [Nat.add_sub_cancel]
            exact hexp
        have hle : a (n + 1) ≤ m := hlb hmem
        by_contra hne
        have hlt : a (n + 1) < m := by omega
        obtain ⟨i, hi1, hiK, hi⟩ := hK (a (n + 1)) hpos' hlt
        exact hfresh i hi1 (by omega) hi

end OMA.R_oeis_a379442_R1
