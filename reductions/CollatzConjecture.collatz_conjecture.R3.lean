import FormalConjectures.Wikipedia.CollatzConjecture

-- Reduction CollatzConjecture.collatz_conjecture.R3 of Collatz conjecture
-- Credit: @lukmon15

/-!
# Collatz from a nearly universal target and positive predecessor density

If a positive start fails to reach one, its orbit contains a target prime
to three that also fails to reach one. The predecessor sets of this target
and of one are disjoint. Positive lower density of both sets rules out
arbitrarily large intervals in which almost every start reaches one common
target, even when the common target can vary.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3

open CollatzConjecture
open Classical

/-- Arbitrarily large initial intervals have a positive target reached by
all but a proportion strictly less than `1 / d` of the starts. -/
def H1 : Prop :=
  ∀ d N : ℕ, 0 < d → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    d * ((Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a)).card < X

/-- Every positive target prime to three has positive lower natural density
of predecessors. This is the fixed-target predecessor theorem of Lech Mazur,
expressed with a reciprocal integer lower bound. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
    X ≤ d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card

lemma reaches_one_after_step {n : ℕ} (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1 := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    have hn : n = 1 := by simpa using ht
    rw [hn]
    exact ⟨2, by decide⟩
  | succ t =>
    exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩

lemma reaches_one_after_iterate {n : ℕ} (i : ℕ)
    (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep^[i] n) = 1 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact reaches_one_after_step ih

lemma reaches_one_before_iterate {n a i : ℕ} (h : collatzStep^[i] n = a)
    (ha : ∃ t : ℕ, collatzStep^[t] a = 1) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t + i, by rw [Function.iterate_add_apply, h, ht]⟩

lemma exists_odd_iterate (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, Odd (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · have hm : n % 2 = 0 := Nat.even_iff.mp he
      obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, show collatzStep n = n / 2 by simp [collatzStep, he]]
      exact hi
    · exact ⟨0, by simpa using (Nat.not_even_iff_odd.mp he)⟩

lemma exists_bad_unit {n : ℕ} (hn : 0 < n)
    (hbad : ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ b : ℕ, 0 < b ∧ ¬ 3 ∣ b ∧ ¬ ∃ t : ℕ, collatzStep^[t] b = 1 := by
  obtain ⟨i, hi⟩ := exists_odd_iterate n hn
  let b := 3 * collatzStep^[i] n + 1
  have hb : collatzStep^[i + 1] n = b := by
    rw [Function.iterate_succ_apply']
    simp [collatzStep, b, Nat.not_even_iff_odd.mpr hi]
  refine ⟨b, by dsimp [b]; omega, by dsimp [b]; omega, ?_⟩
  intro h
  exact hbad (reaches_one_before_iterate hb h)

lemma density_conflict {X a b d db : ℕ} (hdb : db ≤ d)
    (hs : X ≤ db * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card)
    (hf : d * ((Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a)).card < X)
    (hdisjoint : ∀ n, (∃ t : ℕ, collatzStep^[t] n = b) → ¬ ∃ t : ℕ, collatzStep^[t] n = a) :
    False := by
  have hsubset : (Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) ⊆
      (Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a) := by
    intro n hn
    obtain ⟨hnX, hnb⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnX, hdisjoint n hnb⟩
  exact (Nat.not_lt_of_ge (hs.trans (Nat.mul_le_mul hdb (Finset.card_le_card hsubset)))) hf

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2 n hn
  by_contra hbad
  obtain ⟨b, hbpos, hbunit, hbnc⟩ := exists_bad_unit hn hbad
  obtain ⟨d1, N1, hd1, hden1⟩ := h2 1 (by decide) (by decide)
  obtain ⟨db, Nb, _, hdenb⟩ := h2 b hbpos hbunit
  obtain ⟨X, a, hX, _, hf⟩ := h1 (max d1 db) (max N1 Nb) (lt_of_lt_of_le hd1 (le_max_left _ _))
  by_cases ha : ∃ t : ℕ, collatzStep^[t] a = 1
  · apply density_conflict (le_max_right d1 db) (hdenb X ((le_max_right N1 Nb).trans hX)) hf
    intro m hmb hma
    obtain ⟨s, hs⟩ := hmb
    obtain ⟨t, ht⟩ := hma
    have hm : ∃ k : ℕ, collatzStep^[k] m = 1 := reaches_one_before_iterate ht ha
    exact hbnc (hs ▸ reaches_one_after_iterate s hm)
  · apply density_conflict (le_max_left d1 db) (hden1 X ((le_max_left N1 Nb).trans hX)) hf
    intro m hm hma
    obtain ⟨t, ht⟩ := hma
    exact ha (ht ▸ reaches_one_after_iterate t hm)


end OMA.R_CollatzConjecture_collatz_conjecture_R3
