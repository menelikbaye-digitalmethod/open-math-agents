import OMAStatements.S_oeis_a337484

-- Problem: A337484: Number of ordered triples of positive integers summing to n that are neither strictly increasing nor strictly decreasing.
-- Upstream: formal-conjectures statements/oeis-a337484.lean:0 (declaration OMA.S_oeis_a337484.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: with comp(m) the number of triples of positive integers summing to m and inc(m), dec(m)
-- the strictly increasing and strictly decreasing ones, a(m) + inc(m) + dec(m) = comp(m), and
-- dec(m) = inc(m) by reversing the triple. Splitting off the triples with first part 1 gives
-- comp(m) = comp(m-1) + (m-2) (subtract 1 from the first part) and inc(m) = inc(m-3) + floor((m-4)/2)
-- (subtract 1 from every part). These facts at the indices n-6, ..., n give the recurrence.

open OMA.S_oeis_a337484 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337484.main := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Finset (ℕ × ℕ × ℕ),
      ∀ m, B m = Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m := ⟨_, fun _ => rfl⟩
  obtain ⟨comp, hcomp⟩ : ∃ f : ℕ → ℕ, ∀ m,
      f m = ((B m).filter (fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨inc, hinc⟩ : ∃ f : ℕ → ℕ, ∀ m,
      f m = ((B m).filter (fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = m ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card := ⟨_, fun _ => rfl⟩
  have L1 : ∀ m, a m + 2 * inc m = comp m := by
    intro m
    have : ((B m).filter (fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = m ∧ t.1 > t.2.1 ∧ t.2.1 > t.2.2)).card = inc m := by
      rw [hinc]
      apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1)) <;>
        intro x hx <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, Finset.mem_product,
          Finset.mem_Icc] at hx ⊢ <;> omega
    rw [hcomp, two_mul]
    nth_rw 2 [← this]
    rw [hinc, hB]
    unfold a
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> omega
  have L3 : ∀ p, comp (p + 2) = comp (p + 1) + p := by
    intro p
    rw [hcomp, hcomp, ← Finset.card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1, t.2.2)) (fun t => (t.1 + 1, t.2.1, t.2.2)) <;>
        intro x hx <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, Finset.mem_product,
          Finset.mem_Icc, Prod.ext_iff, and_true] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (Finset.card_range p)
      symm
      apply Finset.card_nbij' (fun y => (1, y + 1, p - y)) (fun t => t.2.1 - 1) <;>
        intro x hx <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, Finset.mem_product,
          Finset.mem_Icc, Finset.coe_range, Set.mem_Iio, Prod.ext_iff, and_true] at hx ⊢ <;> omega
  have L4 : ∀ p, inc (p + 3) = inc p + (p - 1) / 2 := by
    intro p
    rw [hinc, hinc, ← Finset.card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2 - 1))
        (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) <;>
        intro x hx <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, Finset.mem_product,
          Finset.mem_Icc, Prod.ext_iff, and_true] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (Finset.card_range _)
      symm
      apply Finset.card_nbij' (fun y => (1, y + 2, p - y)) (fun t => t.2.1 - 2) <;>
        intro x hx <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq, hB, Finset.mem_product,
          Finset.mem_Icc, Finset.coe_range, Set.mem_Iio, Prod.ext_iff, and_true] at hx ⊢ <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega,
    show k + 7 - 6 = k + 1 by omega]
  have := L1 (k + 7)
  have := L1 (k + 6)
  have := L1 (k + 5)
  have := L1 (k + 3)
  have := L1 (k + 2)
  have := L1 (k + 1)
  have := L3 (k + 5)
  have := L3 (k + 4)
  have := L3 (k + 3)
  have := L3 (k + 2)
  have := L3 (k + 1)
  have := L3 k
  have := L4 (k + 4)
  have := L4 (k + 3)
  have := L4 (k + 2)
  have := L4 (k + 1)
  simp only [add_assoc, Nat.reduceAdd] at *
  omega
