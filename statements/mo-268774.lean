import Mathlib
/-! # Is this generalization bound proof wrong?
https://mathoverflow.net/questions/268774

Uniform one-point training and independent ghost samples. Counts scale the probabilities by n².
-/
namespace OMA.S_mo_268774
open Finset
def mean {n : ℕ} (f : Fin n → ℚ) : ℚ := (∑ s, f s) / n
def lhs {n k : ℕ} (f : Fin k → Fin n → ℚ) (r : Fin k → Fin n → ℚ) : ℕ :=
  n * (univ.filter fun s => ∃ h, r h s < |mean (f h) - f h s|).card

def rhs {n k : ℕ} (f : Fin k → Fin n → ℚ) (r : Fin k → Fin n → ℚ) : ℕ :=
  2 * (univ.filter fun p : Fin n × Fin n => ∃ h, r h p.1 / 2 < |f h p.2 - f h p.1|).card

theorem main : ∀ (n k : ℕ) (_ : 0 < n) (_ : 0 < k) (f : Fin k → Fin n → ℚ),
    (∀ h s, f h s = 0 ∨ f h s = 1) →
    (∀ e : ℚ, 0 < e → lhs f (fun _ _ => e) ≤ rhs f (fun _ _ => e)) →
    ∀ r : Fin k → Fin n → ℚ, (∀ h s, 0 < r h s) → lhs f r ≤ rhs f r := by sorry
end OMA.S_mo_268774
