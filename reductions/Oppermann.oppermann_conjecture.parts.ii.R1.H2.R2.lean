import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2. -/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2

open Finset ArithmeticFunction

/-- Each interval contains at least one prime power. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x →
    ∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n

/-- A lower bound for the second moment on intervals containing a proper prime power. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x →
    (∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n ∧ ¬ n.Prime) →
    (Real.log (↑(x * (x + 1)) : ℝ)) ^ 2 / 2 <
      ∑ n ∈ Ioo (x ^ 2) (x * (x + 1)), (vonMangoldt n) ^ 2

/-- An upper bound for the contribution from proper prime powers. -/
def H3 : Prop :=
  ∀ x : ℕ, 1000 < x →
    (∑ n ∈ Ioo (x ^ 2) (x * (x + 1)) with ¬ n.Prime, (vonMangoldt n) ^ 2) ≤
      (Real.log (↑(x * (x + 1)) : ℝ)) ^ 2 / 2

theorem main : H1 → H2 → H3 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1.H2 := by
  intro hPower hLower hUpper x hx
  by_contra hNoPrime
  have hComposite (n : ℕ) (hn : n ∈ Ioo (x ^ 2) (x * (x + 1))) : ¬ n.Prime :=
    fun hp => hNoPrime ⟨n, hn, hp⟩
  obtain ⟨n, hn, hnPower⟩ := hPower x hx
  have hMass := hLower x hx ⟨n, hn, hnPower, hComposite n hn⟩
  have hBound := hUpper x hx
  rw [filter_eq_self.mpr hComposite] at hBound
  exact (not_lt_of_ge hBound) hMass

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2
