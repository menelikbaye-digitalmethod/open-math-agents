import OMAStatements.S_oeis_a289194

-- Reduction oeis-a289194.R2 of A289194: Lexicographically earliest sequence of distinct positive terms such that the product of two consecutive terms has no isolated 1 in
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: if m is the least value that never occurs, every smaller value occurs by some index N.
-- At any n ≥ N with NoIsolatedOne (a n * m), the IsLeast condition forces a (n + 1) = m.
-- Multiplying by 2 does not change the isolated-one property, so a power-of-two term is a
-- witness for every m whose odd part has no isolated one (H1), and only odd m with an
-- isolated one need other witnesses (H2).

namespace OMA.R_oeis_a289194_R2

open OMA.S_oeis_a289194

/-- Infinitely many terms of the sequence are powers of two. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsSeq a → ∀ N : ℕ, ∃ n s : ℕ, N ≤ n ∧ a n = 2 ^ s

/-- Every odd number with an isolated one in base 2 has admissible partners among
infinitely many terms of the sequence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsSeq a → ∀ m : ℕ, Odd m → ¬ NoIsolatedOne m →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ NoIsolatedOne (a n * m)

theorem nio_two_mul (x : ℕ) : NoIsolatedOne (2 * x) ↔ NoIsolatedOne x := by
  have hs : ∀ i, (2 * x).testBit (i + 1) = x.testBit i := fun i => by
    rw [Nat.testBit_succ]; congr 1; omega
  have h0 : (2 * x).testBit 0 = false := by simp [Nat.testBit_zero]
  constructor
  · intro h i hi
    rcases h (i + 1) (by rw [hs]; exact hi) with h1 | ⟨_, h2⟩
    · left; rwa [hs] at h1
    · cases i with
      | zero => simp [h0] at h2
      | succ j =>
        right
        refine ⟨by omega, ?_⟩
        rw [show j + 1 + 1 - 1 = j + 1 by omega, hs] at h2
        simpa using h2
  · intro h i hi
    cases i with
    | zero => rw [h0] at hi; exact absurd hi (by decide)
    | succ j =>
      rw [hs] at hi
      rcases h j hi with h1 | ⟨hj, h2⟩
      · left; rw [hs]; exact h1
      · right
        refine ⟨by omega, ?_⟩
        rw [show j + 1 - 1 = (j - 1) + 1 by omega, hs]
        exact h2

theorem nio_mul_two_pow (x e : ℕ) : NoIsolatedOne (x * 2 ^ e) ↔ NoIsolatedOne x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, show x * (2 ^ e * 2) = 2 * (x * 2 ^ e) by ring, nio_two_mul, ih]

theorem witness (h1 : H1) (h2 : H2) (a : ℕ → ℕ) (ha : IsSeq a) (m : ℕ) (hm : 0 < m)
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ NoIsolatedOne (a n * m) := by
  obtain ⟨e, m', hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hm)
  by_cases hg : NoIsolatedOne m'
  · obtain ⟨n, s, hn, hs⟩ := h1 a ha N
    refine ⟨n, hn, ?_⟩
    rw [hs, show 2 ^ s * (2 ^ e * m') = m' * 2 ^ (s + e) by ring, nio_mul_two_pow]
    exact hg
  · obtain ⟨n, hn, hw⟩ := h2 a ha m' hodd hg N
    refine ⟨n, hn, ?_⟩
    rw [show a n * (2 ^ e * m') = a n * m' * 2 ^ e by ring, nio_mul_two_pow]
    exact hw

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289194.main := by
  intro h1 h2 a ha m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  classical
  have idx : ∀ j, ∃ n, (0 < j ∧ j < m) → a n = j := fun j => by
    by_cases hj : 0 < j ∧ j < m
    · obtain ⟨n, hn⟩ := ih j hj.2 hj.1
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using idx
  have hN : ∀ j, 0 < j → j < m → f j ≤ (Finset.range m).sup f := fun j _ hj =>
    Finset.le_sup (f := f) (Finset.mem_range.2 hj)
  obtain ⟨n, hNn, hgood⟩ := witness h1 h2 a ha m hm ((Finset.range m).sup f)
  by_cases hex : ∃ k ≤ n, a k = m
  · obtain ⟨k, -, hk⟩ := hex
    exact ⟨k, hk⟩
  · push_neg at hex
    refine ⟨n + 1, ?_⟩
    have hmem : m ∈ {m' : ℕ | 0 < m' ∧ (∀ k ≤ n, a k ≠ m') ∧ NoIsolatedOne (a n * m')} :=
      ⟨hm, hex, hgood⟩
    have hle := (ha.2 n).2 hmem
    obtain ⟨hpos, hnew, -⟩ := (ha.2 n).1
    by_contra hne
    have hlt : a (n + 1) < m := lt_of_le_of_ne hle hne
    exact hnew (f (a (n + 1))) (le_trans (hN _ hpos hlt) hNn) (hf (a (n + 1)) ⟨hpos, hlt⟩)

end OMA.R_oeis_a289194_R2
