import OMAStatements.S_oeis_a035026

-- Reduction oeis-a035026.R2 of OEIS A035026: Number of times that i and 2n-i are both prime, for i = 1, ..., 2n-1.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a035026: a kernel-checkable initial range, and the open rest

* `H1`: the whole tabulated data, restricted to `n <= 496`, stated over explicit finsets. This is a
  finite, decidable claim; it says that `a n` for `n` in `1..496` reproduces every entry of
  `lastIndices` as a last occurrence and every entry of `counts` as an occurrence count.
* `H2`: the open part. Every `a n` with `n > 496` is at least `31`, i.e. no value occurring in the
  tables occurs again past the checked range. This implies Goldbach for every even `2n` with `n > 496`.

`main` derives the unrestricted statement from `H1` and `H2`: `H2` cuts the fibres
`occurrences k` down to the finite set `{1, ..., 496}`, where `H1` already contains the maximum
and the cardinality.
-/

namespace OMA.R_oeis_a035026_R2

open OMA.S_oeis_a035026

/-- The finite part: over `1..496` the values of `a` reproduce the whole of both tables. -/
def H1 : Prop :=
  (∀ i : Fin lastIndices.length,
      lastIndices[i] ∈ (Finset.Ico 1 497).filter (fun n => a n = i.val) ∧
      ∀ n ∈ (Finset.Ico 1 497).filter (fun n => a n = i.val), n ≤ lastIndices[i]) ∧
  (∀ i : Fin counts.length,
      ((Finset.Ico 1 497).filter (fun n => a n = i.val)).card = counts[i])

/-- The open part: past `496`, every value of `a` exceeds every tabulated value. -/
def H2 : Prop :=
  ∀ n : ℕ, 496 < n → 30 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035026.main := by
  intro h1 h2
  obtain ⟨h1last, h1cnt⟩ := h1
  constructor
  · intro i
    obtain ⟨hmem, hmax⟩ := h1last i
    have hk26 : i.val < 26 := by simpa [lastIndices] using i.isLt
    have hmemI : lastIndices[i] ∈ Finset.Ico 1 497 := (Finset.mem_filter.mp hmem).1
    have haeq : a lastIndices[i] = i.val := (Finset.mem_filter.mp hmem).2
    have hpos : 0 < lastIndices[i] := by
      have := (Finset.mem_Ico.mp hmemI).1
      omega
    refine ⟨?_, ?_⟩
    · simp only [occurrences, Set.mem_setOf_eq]
      exact ⟨hpos, haeq⟩
    · intro b hb
      simp only [occurrences, Set.mem_setOf_eq] at hb
      obtain ⟨hbpos, hba⟩ := hb
      by_cases hble : b ≤ 496
      · apply hmax
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hba⟩
      · exfalso
        have hbgt : 496 < b := by omega
        have h30 := h2 b hbgt
        omega
  · intro i
    have hk31 : i.val < 31 := by simpa [counts] using i.isLt
    have hset : occurrences i.val = ((Finset.Ico 1 497).filter (fun n => a n = i.val) : Set ℕ) := by
      ext n
      simp only [occurrences, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hn0, hna⟩
        have hnle : n ≤ 496 := by
          by_contra h
          have hnlt : 496 < n := by omega
          have h30 := h2 n hnlt
          omega
        exact ⟨⟨by omega, by omega⟩, hna⟩
      · rintro ⟨⟨hn1, _⟩, hna⟩
        exact ⟨by omega, hna⟩
    rw [hset, Set.ncard_coe_finset]
    exact h1cnt i

end OMA.R_oeis_a035026_R2
