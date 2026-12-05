import OMAReductions.R_oeis_a088910_R1

/-!
For n ≡ 10, 12, or 14 mod 24, at most three prime bases can be ≥ 5 in any
representation by at most five distinct signed prime squares. Every such base
has square 1 mod 24. In those three classes, tabulating the signed appearances
of 2 and 3 leaves the shifts and lengths in H1, H2 and H3, respectively.
The other residue classes constitute H4.
-/

namespace OMA.R_oeis_a088910_R1_H2_R1

open OMA.S_oeis_a088910

private theorem prepend {lower k q : ℕ} {value sign : ℤ}
    (h : ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, lower ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = value)
    (hq : q.Prime) (hlo : q < lower) (hs : sign = 1 ∨ sign = -1) :
    ∃ p : Fin (k + 1) → ℕ, Function.Injective p ∧ (∀ i, q ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin (k + 1) → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
        ∑ i, e i * ((p i : ℤ) ^ 2) = sign * ((q : ℤ) ^ 2) + value := by
  rcases h with ⟨p, inj, bound, e, signs, total⟩
  refine ⟨Fin.cons q p, ?_, ?_, Fin.cons sign e, ?_, ?_⟩
  · intro i j eq
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ] at eq
        have hj := (bound j).1
        omega
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at eq
        have hi := (bound i).1
        omega
      | succ j =>
        simp only [Fin.cons_succ] at eq
        exact congrArg Fin.succ (inj eq)
  · intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using And.intro (le_refl q) hq
    | succ i =>
      simpa only [Fin.cons_succ] using
        And.intro (le_trans (Nat.le_of_lt hlo) (bound i).1) (bound i).2
  · intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hs
    | succ i => simpa only [Fin.cons_succ] using signs i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, total]

private theorem attach3 {k n : ℕ} {value s : ℤ}
    (h : ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, 5 ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = value)
    (hs : s = 1 ∨ s = -1) (hn : s * 9 + value = (n : ℤ)) : Rep n (k + 1) := by
  obtain ⟨p, inj, bound, e, signs, total⟩ := prepend (q := 3) h (by norm_num) (by decide) hs
  refine ⟨p, inj, fun i => (bound i).2, e, signs, total.trans ?_⟩
  linear_combination hn

private theorem attach23 {k n : ℕ} {value s : ℤ}
    (h : ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, 5 ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = value)
    (hs : s = 1 ∨ s = -1) (hn : s * 13 + value = (n : ℤ)) : Rep n (k + 1 + 1) := by
  have hp3 := prepend (q := 3) h (by norm_num) (by decide) hs
  obtain ⟨p, inj, bound, e, signs, total⟩ := prepend (q := 2) hp3 (by norm_num) (by decide) hs
  refine ⟨p, inj, fun i => (bound i).2, e, signs, total.trans ?_⟩
  linear_combination hn

/-- In residue 10, strip the fixed primes from the three possible patterns. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 24 = 10 →
  ∃ (k : ℕ) (c : ℤ), ((k = 1 ∧ c = 9) ∨ (k = 3 ∧ c = 9) ∨ (k = 3 ∧ c = -13)) ∧
    ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, 5 ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = (n : ℤ) - c

/-- In residue 12, the one-variable option has shift −13. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n % 24 = 12 →
  ∃ (k : ℕ) (c : ℤ), ((k = 3 ∧ c = 9) ∨ (k = 1 ∧ c = -13) ∨
      (k = 3 ∧ c = 13) ∨ (k = 3 ∧ c = -13)) ∧
    ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, 5 ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = (n : ℤ) - c

/-- In residue 14, the possible shifts are 13, −9 and −13. -/
def H3 : Prop := ∀ n : ℕ, 100 < n → n % 24 = 14 →
  ∃ (k : ℕ) (c : ℤ), ((k = 1 ∧ c = 13) ∨ (k = 3 ∧ c = -9) ∨
      (k = 3 ∧ c = -13) ∨ (k = 3 ∧ c = 13)) ∧
    ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, 5 ≤ p i ∧ (p i).Prime) ∧
      ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, e i * ((p i : ℤ) ^ 2) = (n : ℤ) - c

/-- The remaining residue classes. -/
def H4 : Prop := ∀ n : ℕ, 100 < n → n % 24 ≠ 10 → n % 24 ≠ 12 → n % 24 ≠ 14 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088910_R1.H2 := by
  intro h10 h12 h14 hOther n hn
  by_cases r10 : n % 24 = 10
  · obtain ⟨k, c, shape, h⟩ := h10 n hn r10
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨2, by decide, by decide, attach3 (s := 1) h (by decide) (by ring)⟩
    · exact ⟨4, by decide, by decide, attach3 (s := 1) h (by decide) (by ring)⟩
    · exact ⟨5, by decide, by decide, attach23 (s := -1) h (by decide) (by ring)⟩
  by_cases r12 : n % 24 = 12
  · obtain ⟨k, c, shape, h⟩ := h12 n hn r12
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨4, by decide, by decide, attach3 (s := 1) h (by decide) (by ring)⟩
    · exact ⟨3, by decide, by decide, attach23 (s := -1) h (by decide) (by ring)⟩
    · exact ⟨5, by decide, by decide, attach23 (s := 1) h (by decide) (by ring)⟩
    · exact ⟨5, by decide, by decide, attach23 (s := -1) h (by decide) (by ring)⟩
  by_cases r14 : n % 24 = 14
  · obtain ⟨k, c, shape, h⟩ := h14 n hn r14
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, by decide, by decide, attach23 (s := 1) h (by decide) (by ring)⟩
    · exact ⟨4, by decide, by decide, attach3 (s := -1) h (by decide) (by ring)⟩
    · exact ⟨5, by decide, by decide, attach23 (s := -1) h (by decide) (by ring)⟩
    · exact ⟨5, by decide, by decide, attach23 (s := 1) h (by decide) (by ring)⟩
  exact hOther n hn r10 r12 r14

end OMA.R_oeis_a088910_R1_H2_R1
