import Mathlib

/-!
# Arbitrary subset sums under rectangle constraints

Source: https://mathoverflow.net/questions/469165

Each admissible grid has sum at most `n` on every subset. In dimension four
this bound is attained, whereas the full diagonal of any admissible grid in that
dimension has sum at most three.
-/

namespace OMA.S_mo_469165

def rectangle {n : ℕ} (f : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, f i j

def admissible {n : ℕ} (f : Fin n → Fin n → ℝ) : Prop :=
  rectangle f Finset.univ Finset.univ = 0 ∧ ∀ S T, |rectangle f S T| ≤ 1

theorem main :
    (∀ (n : ℕ) (f : Fin n → Fin n → ℝ), admissible f →
      ∀ T : Finset (Fin n × Fin n), (∑ p ∈ T, f p.1 p.2) ≤ n) ∧
    (∃ (f : Fin 4 → Fin 4 → ℝ) (T : Finset (Fin 4 × Fin 4)),
      admissible f ∧ (∑ p ∈ T, f p.1 p.2) = 4) ∧
    (∀ f : Fin 4 → Fin 4 → ℝ, admissible f → (∑ i, f i i) ≤ 3) := by
  sorry

end OMA.S_mo_469165
