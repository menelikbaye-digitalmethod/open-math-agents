import Mathlib
/-! # Ordinal minimization problem for computer experiments
https://mathoverflow.net/questions/513979

Weighted vertex cover, with computable Cantor-normal-form codes below ω².
-/
namespace OMA.S_mo_513979
variable {n : ℕ}
def missed (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) := E.filter fun e => e.1 ∉ S ∧ e.2 ∉ S
def code (E : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (S : Finset (Fin n)) : ℕ × ℕ := ((missed E S).card, S.sum w)
noncomputable def value (p : ℕ × ℕ) : Ordinal.{0} := Ordinal.omega0 * (p.1 : Ordinal) + (p.2 : Ordinal)
def Cover (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) := ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S
theorem main : ∀ {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (S : Finset (Fin n)),
  (∀ T, value (code E w S) ≤ value (code E w T)) ↔ Cover E S ∧ ∀ T, Cover E T → S.sum w ≤ T.sum w := by sorry
end OMA.S_mo_513979
