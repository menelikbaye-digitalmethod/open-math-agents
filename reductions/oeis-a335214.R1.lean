import OMAStatements.S_oeis_a335214

-- Reduction oeis-a335214.R1 of A335214: remainders of adjacent pairs rebuild the digits of the sequence
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A335214: the permutation property from existence and an extension property

`a` is the lexicographically earliest valid sequence: `a n` is the infimum of the values `f n` of
the valid sequences `f` that agree with `a` below `n`.

* `H1`: some valid sequence exists.
* `H2`: if every finite prefix of `a` extends to a valid sequence, then for every `m > 0` and
  every bound `K` there is `n ≥ K` such that `m` already occurs among `a 0, …, a (n - 1)` or the
  prefix `a 0, …, a (n - 1)` followed by `m` extends to a valid sequence.

The reduction proves the rest:
* by induction on `n`, the first `n` terms of `a` extend to a valid sequence: the infimum
  defining `a n` is over a nonempty set of naturals (by the induction hypothesis), so it is
  attained;
* hence `a` is injective and positive, because every valid sequence is;
* surjectivity by strong induction on `m`: choose `K` beyond the first occurrences of all smaller
  positive values and take `n ≥ K` from `H2`; if `m` is admissible at position `n`, then
  `a n ≤ m` (infimum), while `a n` is positive and differs from all earlier terms, which include
  every positive value below `m`; so `a n = m`.
-/

namespace OMA.R_oeis_a335214_R1

open OMA.S_oeis_a335214

/-- A valid sequence exists. -/
def H1 : Prop := ∃ f : ℕ → ℕ, Valid f

/-- Every positive `m` is, beyond any bound, already used or admissible as the next term. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → (∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i) →
    ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
      ((∃ i < n, a i = m) ∨ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m)

/-- Every prefix of the lexicographically earliest sequence extends to a valid sequence. -/
lemma prefix_ext (h1 : H1) (a : ℕ → ℕ) (ha : IsLexEarliest a) :
    ∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i := by
  intro n
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hne : {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}.Nonempty :=
      ⟨f n, f, hf, hfa, rfl⟩
    have hmem := Nat.sInf_mem hne
    rw [← ha n] at hmem
    obtain ⟨g, hg, hga, hgn⟩ := hmem
    refine ⟨g, hg, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact hga i h
    · rw [h]
      exact hgn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335214.main := by
  intro h1 h2 a ha
  have ext := prefix_ext h1 a ha
  refine ⟨?_, ?_, ?_⟩
  · -- injective
    intro i j hij
    obtain ⟨f, hf, hfa⟩ := ext (max i j + 1)
    obtain ⟨_, hinj, _⟩ := hf
    have hi := hfa i (by omega)
    have hj := hfa j (by omega)
    apply hinj
    rw [hi, hj, hij]
  · -- positive
    intro n
    obtain ⟨f, hf, hfa⟩ := ext (n + 1)
    obtain ⟨hpos, _, _⟩ := hf
    rw [← hfa n (by omega)]
    exact hpos n
  · -- surjective onto the positive integers
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hK : ∃ K : ℕ, ∀ m' : ℕ, 0 < m' → m' < m → ∃ i < K, a i = m' := by
        choose! idx hidx using ih
        refine ⟨(Finset.range m).sup idx + 1, ?_⟩
        intro m' hm' hlt
        refine ⟨idx m', ?_, hidx m' hlt hm'⟩
        have := Finset.le_sup (f := idx) (Finset.mem_range.mpr hlt)
        omega
      obtain ⟨K, hK⟩ := hK
      obtain ⟨n, hKn, hcase⟩ := h2 a ha ext m hm K
      rcases hcase with ⟨i, _, hi⟩ | ⟨f, hf, hfa, hfn⟩
      · exact ⟨i, hi⟩
      · refine ⟨n, ?_⟩
        have hne : {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}.Nonempty :=
          ⟨m, f, hf, hfa, hfn⟩
        have hle : a n ≤ m := (ha n).le.trans (Nat.sInf_le ⟨f, hf, hfa, hfn⟩)
        have hmem := Nat.sInf_mem hne
        rw [← ha n] at hmem
        obtain ⟨g, hg, hga, hgn⟩ := hmem
        obtain ⟨hpos, hinj, _⟩ := hg
        have hpos' : 0 < a n := by
          rw [← hgn]
          exact hpos n
        by_contra hne'
        have hlt : a n < m := by omega
        obtain ⟨i, hiK, hi⟩ := hK (a n) hpos' hlt
        have hgi : g i = g n := by
          rw [hga i (by omega), hi, hgn]
        have := hinj hgi
        omega

end OMA.R_oeis_a335214_R1
