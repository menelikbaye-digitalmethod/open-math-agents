import Mathlib
/-! # Do simplicial toric varieties have lots of base point free linear systems?
https://mathoverflow.net/questions/73518 -/
namespace OMA.S_mo_73518
open scoped BigOperators
/-- Maximal cones are given by sets of primitive ray indices. Uniqueness of
nonnegative coordinates across charts expresses simpliciality and gluing along faces. -/
def FanOK {d r : ℕ} (v : Fin r → Fin d → ℤ) (C : Finset (Fin r) → Prop) : Prop :=
  (∀ i, ∃ s, C s ∧ i ∈ s) ∧ (∀ i, ∃ m : Fin d → ℤ, ∑ k, m k * v i k = 1) ∧
  ∀ s t, C s → C t → ∀ x y : Fin r → ℝ, (∀ i, 0 ≤ x i ∧ (i ∉ s → x i = 0)) →
    (∀ i, 0 ≤ y i ∧ (i ∉ t → y i = 0)) →
    (∀ k, ∑ i, x i * (v i k : ℝ) = ∑ i, y i * (v i k : ℝ)) → x = y

def Cartier {d r : ℕ} (v : Fin r → Fin d → ℤ) (C : Finset (Fin r) → Prop) (a : Fin r → ℤ) : Prop :=
  ∀ s, C s → ∃ m : Fin d → ℤ, ∀ i ∈ s, (∑ k, m k * v i k) + a i = 0

theorem main : ∀ (d r n : ℕ), 0 < n → ∀ (v : Fin r → Fin d → ℤ) (C : Finset (Fin r) → Prop), FanOK v C → ∀ a, Cartier v C a → ∃ b, Cartier v C b ∧ ∀ s, C s → ∃ m : Fin d → ℤ, (∀ i ∈ s, (∑ k, m k * v i k) + a i + n * b i = 0) ∧ ∀ i, 0 ≤ (∑ k, m k * v i k) + a i + n * b i := by sorry
end OMA.S_mo_73518
