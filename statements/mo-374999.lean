import Mathlib

/-! # Explicit constructions of τ-approximable numbers
https://mathoverflow.net/questions/374999 -/

namespace OMA.S_mo_374999

noncomputable section

/-- Successive convergents, starting with 0/1 and 1/2. -/
def convergent (τ : ℝ) : ℕ → ℤ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 2)
  | n + 2 =>
      let u := convergent τ n
      let v := convergent τ (n + 1)
      let a := 1 + ⌈(v.2 : ℝ) ^ (τ - 2)⌉₊
      ((a : ℤ) * v.1 + u.1, a * v.2 + u.2)

def fraction (τ : ℝ) (n : ℕ) : ℝ :=
  ((convergent τ n).1 : ℝ) / ((convergent τ n).2 : ℝ)

/-- The common point of the nested intervals between successive convergents. -/
def constructed (τ : ℝ) : ℝ :=
  sSup (Set.range fun n => min (fraction τ n) (fraction τ (n + 1)))

theorem main : ∀ τ : ℝ, 2 < τ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, ∃ p q : ℤ, (N : ℤ) < q ∧
        |constructed τ - (p : ℝ) / (q : ℝ)| < C * (q : ℝ) ^ (-τ)) ∧
      (∀ p q : ℤ, q ≠ 0 →
        c * |(q : ℝ)| ^ (-τ) < |constructed τ - (p : ℝ) / (q : ℝ)|) := by sorry

end
end OMA.S_mo_374999
