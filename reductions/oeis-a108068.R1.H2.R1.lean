import OMAReductions.R_oeis_a108068_R1

-- Reduction oeis-a108068.R1.H2.R1 of step oeis-a108068.R1.H2
-- Credit: @John-A-McMahon

namespace OMA.R_oeis_a108068_R1_H2_R1

open OMA.S_oeis_a108068

-- Passing from unordered interior representations to all ordered representations.
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, a n ≤
    2 * (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
        Nat.factorial p.1 * Nat.factorial p.2 = n)).card +
    if ∃ k : ℕ, Nat.factorial k = n then 4 else 0

-- A factorial has at most one unordered representation using two nonunit factorials.
def H2 : Prop :=
  ∀ (k : ℕ) (p q : ℕ × ℕ),
    2 ≤ p.1 → p.1 ≤ p.2 → 2 ≤ q.1 → q.1 ≤ q.2 →
    Nat.factorial p.1 * Nat.factorial p.2 = Nat.factorial k →
    Nat.factorial q.1 * Nat.factorial q.2 = Nat.factorial k → p = q

-- A nonfactorial has at most three unordered interior representations.
def H3 : Prop :=
  ∀ (n : ℕ) (p q r s : ℕ × ℕ),
    (∀ k : ℕ, Nat.factorial k ≠ n) →
    (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.factorial p.1 * Nat.factorial p.2 = n) →
    (2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ Nat.factorial q.1 * Nat.factorial q.2 = n) →
    (2 ≤ r.1 ∧ r.1 ≤ r.2 ∧ Nat.factorial r.1 * Nat.factorial r.2 = n) →
    (2 ≤ s.1 ∧ s.1 ≤ s.2 ∧ Nat.factorial s.1 * Nat.factorial s.2 = n) →
    p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108068_R1.H2 := by
  classical
  intro h1 h2 h3 x hx
  obtain ⟨n, rfl⟩ := hx
  have hb := h1 n
  by_cases hn : ∃ k : ℕ, Nat.factorial k = n
  · obtain ⟨k, rfl⟩ := hn
    have hc :
        (((Finset.range (Nat.factorial k + 1)) ×ˢ
          (Finset.range (Nat.factorial k + 1))).filter
          (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
            Nat.factorial p.1 * Nat.factorial p.2 = Nat.factorial k)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have hp := (Finset.mem_filter.mp hp).2
      have hq := (Finset.mem_filter.mp hq).2
      exact h2 k p q hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 hq.2.2
    simp only [if_pos (show ∃ j : ℕ, Nat.factorial j = Nat.factorial k from ⟨k, rfl⟩)] at hb
    omega
  · have hc :
        (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
          (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
            Nat.factorial p.1 * Nat.factorial p.2 = n)).card ≤ 3 := by
      by_contra hc
      obtain ⟨p, hp, q, hq, r, hr, s, hs, hpq, hpr, hps, hqr, hqs, hrs⟩ :=
        Finset.three_lt_card.mp (Nat.lt_of_not_ge hc)
      have he := h3 n p q r s (by simpa only [not_exists] using hn)
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
      rcases he with he | he | he | he | he | he <;> contradiction
    simp only [if_neg hn] at hb
    omega

end OMA.R_oeis_a108068_R1_H2_R1
