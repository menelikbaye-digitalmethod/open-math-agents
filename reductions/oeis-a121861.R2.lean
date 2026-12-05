/-
A121861: existence and shape of the greedy listing, with the even-value surjectivity
split by residue class modulo 4.

main builds a greedy listing `a` outright (it always exists: a prime beyond the sum and
all used values gives an eligible unused `m`), proves `a 1 = 1`, `a 2 = 3`, `a 3 = 2`,
that every later `a n` is even, and hence that the image is contained in
`{1, 3} ∪ {positive evens}`, with 1 and 3 attained.
H1 and H2 are the remaining open content: every positive even number of residue 2 (resp. 0)
modulo 4 occurs in every greedy listing.
-/

import OMAStatements.S_oeis_a121861
import Mathlib

namespace OMA.R_oeis_a121861_R2

open OMA.S_oeis_a121861

lemma exist_eligible (u : Finset ℕ) (S : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∉ u ∧ (S + m + 1).Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (S + 1 + u.sup id + 1)
  refine ⟨p - (S + 1), ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have hle : p - (S + 1) ≤ u.sup id := Finset.le_sup (f := id) hmem
    omega
  · have hps : p - (S + 1) + (S + 1) = p := by omega
    have : S + (p - (S + 1)) + 1 = p := by omega
    rw [this]
    exact hpp

private noncomputable def nx (u : Finset ℕ) (S : ℕ) : ℕ := Nat.find (exist_eligible u S)

lemma nx_spec (u : Finset ℕ) (S : ℕ) :
    0 < nx u S ∧ nx u S ∉ u ∧ (S + nx u S + 1).Prime :=
  Nat.find_spec (exist_eligible u S)

lemma nx_min (u : Finset ℕ) (S m : ℕ) (hm : 0 < m ∧ m ∉ u ∧ (S + m + 1).Prime) :
    nx u S ≤ m := Nat.find_min' (exist_eligible u S) hm

private noncomputable def st : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 => (insert (nx (st n).1 (st n).2) (st n).1, (st n).2 + nx (st n).1 (st n).2)

private noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => nx (st n).1 (st n).2

lemma Icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

lemma st_used (n : ℕ) : (st n).1 = used a n := by
  induction n with
  | zero => simp [st, used]
  | succ n ih =>
    show insert (nx (st n).1 (st n).2) (st n).1 = used a (n + 1)
    unfold used
    rw [Icc_succ, Finset.image_insert]
    rw [a]
    rw [ih]
    rfl

lemma st_sum (n : ℕ) : (st n).2 = partialSum a n := by
  induction n with
  | zero => simp [st, partialSum]
  | succ n ih =>
    show (st n).2 + nx (st n).1 (st n).2 = partialSum a (n + 1)
    unfold partialSum
    rw [Icc_succ, Finset.sum_insert (by simp [Finset.mem_Icc])]
    rw [a]
    rw [ih]
    simp only [partialSum]
    omega

lemma a_succ (n : ℕ) : a (n + 1) = nx (used a n) (partialSum a n) := by
  simp only [a, st_used, st_sum]

lemma isGreedy_a : IsGreedy a := by
  intro n
  have hspec := nx_spec (used a n) (partialSum a n)
  constructor
  · rw [eligible, a_succ]
    exact hspec
  · intro m hm
    rw [a_succ]
    exact nx_min _ _ _ hm


lemma partial_succ (n : ℕ) : partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  rw [partialSum, partialSum, Icc_succ, Finset.sum_insert (by simp [Finset.mem_Icc])]
  omega

lemma Icc_zero : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
  ext k
  simp [Finset.mem_Icc]

lemma Icc_one : Finset.Icc 1 1 = ({1} : Finset ℕ) := by
  ext k
  simp [Finset.mem_Icc]

lemma Icc_two : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
  ext k
  simp [Finset.mem_Icc]
  omega

lemma partial_one : partialSum a 1 = a 1 := by
  rw [partialSum, Icc_one]
  simp

lemma partial_two : partialSum a 2 = a 1 + a 2 := by
  rw [partialSum, Icc_two]
  simp

lemma used_one : used a 1 = {a 1} := by
  rw [used, Icc_one]
  simp

lemma used_two : used a 2 = {a 1, a 2} := by
  rw [used, Icc_two]
  simp

lemma a_one : a 1 = 1 := by
  have h := (isGreedy_a 0).1
  rw [eligible] at h
  have hle : a (0 + 1) ≤ 1 := (isGreedy_a 0).2 1 (by
    rw [eligible]
    refine ⟨by norm_num, ?_, ?_⟩
    · simp [used]
    · norm_num [partialSum])
  change a (0 + 1) = 1
  omega

lemma a_two : a 2 = 3 := by
  have h1 : a 1 = 1 := a_one
  have hS : partialSum a 1 = 1 := by rw [partial_one, h1]
  have hu : used a 1 = {1} := by rw [used_one, h1]
  have h := (isGreedy_a 1).1
  rw [eligible, hS, hu] at h
  have hle : a 2 ≤ 3 := (isGreedy_a 1).2 3 (by
    rw [eligible, hS, hu]
    norm_num)
  interval_cases h2 : a 2
  · omega
  · exact absurd h2 (by simpa using h.2.1)
  · norm_num at h
  · rfl

lemma a_three : a 3 = 2 := by
  have h1 : a 1 = 1 := a_one
  have h2 : a 2 = 3 := a_two
  have hS : partialSum a 2 = 4 := by rw [partial_two, h1, h2]
  have hu : used a 2 = {1, 3} := by rw [used_two, h1, h2]
  have h := (isGreedy_a 2).1
  rw [eligible, hS, hu] at h
  have hle : a 3 ≤ 2 := (isGreedy_a 2).2 2 (by
    rw [eligible, hS, hu]
    norm_num)
  interval_cases h3 : a 3
  · omega
  · exact absurd h3 (by simpa using h.2.1)
  · rfl

lemma four_le_partial (n : ℕ) (hn : 2 ≤ n) : 4 ≤ partialSum a n := by
  induction n, hn using Nat.le_induction with
  | base => rw [partial_two, a_one, a_two]
  | succ m hm ih => rw [partial_succ]; omega

lemma even_prime_eq_two (p : ℕ) (hp : p.Prime) (he : Even p) : p = 2 := by
  rcases Nat.Prime.eq_two_or_odd hp with h | ho
  · exact h
  · obtain ⟨s, hs⟩ := he
    omega

lemma a_even_of_partial_even (n : ℕ) (hn : 2 ≤ n) (hS : Even (partialSum a n)) :
    Even (a (n + 1)) := by
  by_contra hne
  have hm : Odd (a (n + 1)) := Nat.not_even_iff_odd.mp hne
  have h := (isGreedy_a n).1
  rw [eligible] at h
  have hp : (partialSum a n + a (n + 1) + 1).Prime := h.2.2
  have he : Even (partialSum a n + a (n + 1) + 1) := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hm
    exact ⟨s + t + 1, by omega⟩
  have hp2 : partialSum a n + a (n + 1) + 1 = 2 := even_prime_eq_two _ hp he
  have h4 : 4 ≤ partialSum a n := four_le_partial n hn
  have hpos : 0 < a (n + 1) := h.1
  omega

lemma even_ge (m : ℕ) : Even (partialSum a (m + 2)) ∧ Even (a (m + 3)) := by
  induction m with
  | zero =>
    constructor
    · rw [partial_two, a_one, a_two]
      norm_num
    · rw [a_three]
      norm_num
  | succ m ih =>
    have hS : Even (partialSum a (m + 3)) := by
      rw [partial_succ]
      exact Even.add ih.1 ih.2
    exact ⟨hS, a_even_of_partial_even (m + 3) (by omega) hS⟩

lemma shape_of_mem (k : ℕ) (hk : ∃ n : ℕ, 1 ≤ n ∧ a n = k) :
    k = 1 ∨ k = 3 ∨ (Even k ∧ 0 < k) := by
  obtain ⟨n, hn, rfl⟩ := hk
  by_cases h1 : n = 1
  · subst n
    rw [a_one]
    exact Or.inl rfl
  by_cases h2 : n = 2
  · subst n
    rw [a_two]
    exact Or.inr (Or.inl rfl)
  · right
    right
    have hn3 : 3 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    constructor
    · exact (even_ge m).2
    · have h := (isGreedy_a (m + 2)).1
      rw [eligible] at h
      simpa using h.1

def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, k % 4 = 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → k % 4 = 0 → 0 < k →
  ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121861.main := by
  intro h1 h2
  refine ⟨a, isGreedy_a, ?_⟩
  intro k
  constructor
  · rintro (rfl | rfl | ⟨hev, hpos⟩)
    · exact ⟨1, le_rfl, a_one⟩
    · exact ⟨2, by norm_num, a_two⟩
    · have h4 : k % 4 = 2 ∨ k % 4 = 0 := by
        obtain ⟨r, rfl⟩ := hev
        omega
      rcases h4 with h | h
      · exact h1 a isGreedy_a k h
      · exact h2 a isGreedy_a k hev h hpos
  · rintro ⟨n, hn, hk⟩
    subst hk
    exact shape_of_mem (a n) ⟨n, hn, rfl⟩

end OMA.R_oeis_a121861_R2
