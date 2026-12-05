import OMAStatements.S_arxiv_2008_09692

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09692.main := by
  -- count of true entries of row i among the first n columns
  let Q : ℕ → ℕ → Prop := fun m n => ∃ g : ℕ → ℕ → Bool,
    (∀ i < m, ((range n).filter fun j => g i j = true).card % 3 = (2 * n) % 3) ∧
    (∀ j < n, ((range m).filter fun i => g i j = true).card % 3 = (2 * m) % 3)
  have symm : ∀ m n, Q m n → Q n m := by
    rintro m n ⟨g, h1, h2⟩
    exact ⟨fun i j => g j i, h2, h1⟩
  have step : ∀ m n, 2 ≤ n → Q m n → Q (m + 3) n := by
    rintro m n hn ⟨g, h1, h2⟩
    refine ⟨fun i j => if i < m then g i j else decide (j < (2 * n) % 3), ?_, ?_⟩
    · intro i hi
      by_cases him : i < m
      · simp only [him, if_true]
        exact h1 i him
      · simp only [him, if_false, decide_eq_true_eq]
        have : ((range n).filter fun j => j < (2 * n) % 3) = range ((2 * n) % 3) := by
          ext j
          simp only [mem_filter, mem_range]
          omega
        rw [this, card_range]
        omega
    · intro j hj
      have h := h2 j hj
      have e : ∀ k, ((range k).filter fun i =>
          (if i < m then g i j else decide (j < (2 * n) % 3)) = true).card =
          ∑ i ∈ range k, if (if i < m then g i j else decide (j < (2 * n) % 3)) = true
            then 1 else 0 := fun k => card_filter _ _
      have e2 : (∑ i ∈ range m, if (if i < m then g i j else decide (j < (2 * n) % 3)) = true
            then 1 else 0) = ((range m).filter fun i => g i j = true).card := by
        rw [card_filter]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        simp only [hi, if_true]
      rw [e, sum_range_succ, sum_range_succ, sum_range_succ, e2]
      simp only [show ¬ (m < m) by omega, show ¬ (m + 1 < m) by omega,
        show ¬ (m + 2 < m) by omega, if_false, decide_eq_true_eq]
      split_ifs <;> omega
  have base : ∀ a b, 2 ≤ a → a ≤ 4 → 2 ≤ b → b ≤ 4 → Q a b := by
    intro a b ha ha' hb hb'
    interval_cases a <;> interval_cases b
    · exact ⟨fun i j => decide (i = j), by decide, by decide⟩
    · exact ⟨fun i _ => decide (i = 0), by decide, by decide⟩
    · exact ⟨fun i j => decide (i = 0 ↔ j < 2), by decide, by decide⟩
    · exact ⟨fun _ j => decide (j = 0), by decide, by decide⟩
    · exact ⟨fun _ _ => false, by decide, by decide⟩
    · exact ⟨fun _ j => decide (j < 2), by decide, by decide⟩
    · exact ⟨fun i j => decide (j = 0 ↔ i < 2), by decide, by decide⟩
    · exact ⟨fun i _ => decide (i < 2), by decide, by decide⟩
    · exact ⟨fun i j => decide (j = i ∨ j = (i + 1) % 4), by decide, by decide⟩
  have small : ∀ b, 2 ≤ b → b ≤ 4 → ∀ m, 2 ≤ m → Q m b := by
    intro b hb hb' m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases h4 : m ≤ 4
      · exact base m b hm h4 hb hb'
      · have := step (m - 3) b hb (ih (m - 3) (by omega) (by omega))
        rwa [show m - 3 + 3 = m by omega] at this
  have all : ∀ m n, 2 ≤ m → 2 ≤ n → Q m n := by
    intro m n
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hn
      by_cases h4 : m ≤ 4
      · exact symm _ _ (small m hm h4 n hn)
      · have := step (m - 3) n hn (ih (m - 3) (by omega) (by omega) hn)
        rwa [show m - 3 + 3 = m by omega] at this
  intro m n hm hn
  obtain ⟨g, h1, h2⟩ := all m n hm hn
  have key : ∀ (k : ℕ) (p : ℕ → Bool),
      (((univ : Finset (Fin k)).filter fun j : Fin k => p j = true).card =
        ((range k).filter fun j => p j = true).card) ∧
      ((univ : Finset (Fin k)).filter fun j : Fin k => p j = true).card +
        ((univ : Finset (Fin k)).filter fun j : Fin k => p j = false).card = k := by
    intro k p
    constructor
    · rw [card_filter, card_filter]
      exact Fin.sum_univ_eq_sum_range (fun j => if p j = true then 1 else 0) k
    · rw [card_filter, card_filter, ← sum_add_distrib]
      have : ∀ j : Fin k, (if p j = true then 1 else 0) + (if p j = false then 1 else 0) = 1 := by
        intro j
        cases p j <;> simp
      simp [this]
  refine ⟨fun i j => g i j, fun i => ?_, fun j => ?_⟩
  · obtain ⟨k1, k2⟩ := key n (fun j => g i j)
    have := h1 i i.2
    simp only [OMA.S_arxiv_2008_09692.excessLeft]
    omega
  · obtain ⟨k1, k2⟩ := key m (fun i => g i j)
    have := h2 j j.2
    simp only [OMA.S_arxiv_2008_09692.excessRight]
    omega
