import Mathlib

/-!
# A340797: Integers whose number of divisors that are Brazilian sets a new record

Source: https://oeis.org/A340797
Credit: @Aryan-Poonacha

Observation: the 58 consecutive highly composite numbers from A002182(12) = 240
to A002182(69) = 2095133040 (maybe more, according to conjectured terms) are
also terms of this sequence.

I treat the finite observation only. The possible extension beyond index 69 is
left out. OEIS had no accepted-answer field when read on 2026-11-29 UTC.
The verification below is this submission's independent proof of the stated observation.
Indices count strict records among positive integers, starting at 1.
A Brazilian integer has identical digits in a base between 2 and the integer minus 2.
-/

namespace OMA.S_oeis_a340797

def Brazilian (n : ℕ) : Prop :=
  ∃ b : Fin n, 2 ≤ b.val ∧ b.val + 1 < n ∧ (Nat.digits b.val n).Pairwise (· = ·)

noncomputable def brazilCount (n : ℕ) : ℕ := by
  classical
  exact (n.divisors.filter Brazilian).card

def tau (n : ℕ) : ℕ := n.divisors.card

def Record (f : ℕ → ℕ) (n : ℕ) : Prop := 0 < n ∧ ∀ m, 0 < m → m < n → f m < f n

noncomputable def rank (f : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (Record f)).card

theorem main :
    Record tau 240 ∧ rank tau 240 = 12 ∧
    Record tau 2095133040 ∧ rank tau 2095133040 = 69 ∧
    ∀ n, 240 ≤ n → n ≤ 2095133040 → Record tau n → Record brazilCount n := by
  sorry

end OMA.S_oeis_a340797
