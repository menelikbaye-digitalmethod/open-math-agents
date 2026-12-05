import Mathlib

namespace OMA.S_oeis_a363412

/-- The kth factor 1 + k√(-3) in Bala's product. -/
def factor (k : ℕ) : Zsqrtd (-3) := ⟨1, k⟩

/-- The factor at zero is 1, so it can be omitted. -/
def P (n : ℕ) : Zsqrtd (-3) := ∏ i ∈ Finset.range n, factor (i + 1)

/-- The coefficient of √(-3), equal to the imaginary part divided by √3. -/
def b (n : ℕ) : ℤ := (P n).im

/-- A precise form of oscillation, excluding zero as a high-divisibility witness. -/
def Oscillates (p : ℕ) : Prop :=
  (∀ t : ℕ, ∃ n ≥ t, ¬ (p : ℤ) ∣ b n) ∧
  (∀ t k : ℕ, ∃ n ≥ t, b n ≠ 0 ∧ (p : ℤ)^k ∣ b n)

theorem main : ∀ p : ℕ, p.Prime →
    (∃ n : ℕ, b n ≠ 0 ∧ (p : ℤ) ∣ b n) ∧
    (Oscillates p ↔ p = 3 ∨ p % 6 = 5) ∧
    ((p ≠ 3 ∧ p % 6 ≠ 5) →
      ∀ k : ℕ, ∃ t : ℕ, ∀ n ≥ t, (p : ℤ)^k ∣ b n) := by
  sorry

end OMA.S_oeis_a363412
