import Mathlib

namespace OMA.S_mo_60638

def admissible {n : ℕ} (Q : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 0) ∧
  (∀ i j, Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < Q u v) i j) ∧
  (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∀ j, ∑ i, p i * Q i j = 0)

noncomputable def variance {n N : ℕ} (p : Fin n → ℝ) (F : (Fin N → Fin n) → ℝ) : ℝ :=
  (∑ x, (∏ i, p (x i)) * F x ^ 2) - (∑ x, (∏ i, p (x i)) * F x) ^ 2

noncomputable def energy {n N : ℕ} (Q : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (c : Fin N → ℝ) (F : (Fin N → Fin n) → ℝ) : ℝ :=
  (∑ x, (∏ i, p (x i)) * ∑ i, c i * ∑ y, Q (x i) y *
    (F x - F (Function.update x i y)) ^ 2) / 2

noncomputable def powerTest {n N : ℕ} (f : Fin n → ℝ) (x : Fin N → Fin n) : ℝ :=
  ∏ i, f (x i)

theorem main : ∀ (n N : ℕ), 2 ≤ n → 0 < N →
    ∀ (Q : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (c : Fin N → ℝ),
    admissible Q p → (∀ i, 0 < c i) → ∃ f : Fin n → ℝ,
    0 < variance p (powerTest (N := N) f) ∧
    ∀ F : (Fin N → Fin n) → ℝ, 0 < variance p F →
      energy Q p c (powerTest f) * variance p F ≤ energy Q p c F * variance p (powerTest (N := N) f) := by
  sorry

end OMA.S_mo_60638
