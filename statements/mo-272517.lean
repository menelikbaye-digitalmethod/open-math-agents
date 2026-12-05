import Mathlib

/-! # Bombieri–Vinogradov up to smaller moduli?
Source: https://mathoverflow.net/questions/272517
-/
namespace OMA.S_mo_272517
open Filter

noncomputable def psi (y : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n

noncomputable def err (x : ℝ) (q : ℕ) : ℝ :=
  sSup {t | ∃ (y : ℝ) (a : ℕ), 0 ≤ y ∧ y < x ∧ 1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧ t = |psi y q a - y / (q.totient : ℝ)|}

noncomputable def total (x Q : ℝ) : ℝ := ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, err x q

noncomputable def cutoff (x A : ℝ) : ℝ := Real.sqrt x / (Real.log x) ^ A

/-- From the quoted BV theorem, derive uniform logarithmic savings below the cutoff, in particular at every fixed power strictly between zero and one half. -/
theorem main :
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ,
      cutoff x A ≤ Q → Q ≤ Real.sqrt x → total x Q ≤ C * Real.sqrt x * Q * (Real.log x)^5) →
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      (∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, 0 < Q → Q ≤ cutoff x (B+5) → total x Q ≤ C*x/(Real.log x)^B) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ x : ℝ in atTop, total x (x^δ) ≤ C*x/(Real.log x)^B) := by sorry

end OMA.S_mo_272517
