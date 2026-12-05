import Mathlib

/-!
Affinely Adjustable Robust Linear Complementarity Problems, Section 5, (12).
The two questions are whether the uniqueness guarantee extends to a non-PSD
nominal matrix and whether a mixed-integer linear formulation exists. As in
the paper's formulation for vector uncertainty, a formulation must recover
exactly the feasible policy coefficients by projection. Both questions are
written in their affirmative polarity.

Source: https://arxiv.org/abs/2008.05784
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2008_05784

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Policy (n k : ℕ) := Vec n × (Fin n → Fin k → ℝ)

def policies {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (h : ℕ) :
    Set (Policy n k) := {p |
  (∀ i : Fin n, i.val < h → ∀ l, p.2 i l = 0) ∧
  ∀ ξ : Vec k, (∀ l, |ξ l| ≤ 1) →
    let z := fun i => p.1 i + ∑ l, p.2 i l * ξ l
    let w := fun i => q i + ∑ j, (M i j + ∑ l, ξ l * B l i j) * z j
    ∀ i, 0 ≤ z i ∧ 0 ≤ w i ∧ z i * w i = 0}

def HasMILP {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (a b m : ℕ) (L : Fin m → E →ₗ[ℝ] ℝ) (A : Fin m → Vec a →ₗ[ℝ] ℝ)
    (B : Fin m → Vec b →ₗ[ℝ] ℝ) (c : Vec m), ∀ p, p ∈ S ↔
      ∃ (y : Vec a) (z : Fin b → ℤ), ∀ i,
        L i p + A i y + B i (fun j => (z j : ℝ)) ≤ c i

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∀ (M : Mat n) (B : Fin k → Mat n)
    (q : Vec n) (h : ℕ), h ≤ n → (∃ x : Vec n, (∑ i, x i * ∑ j, M i j * x j) < 0) →
    (policies M B q h).Subsingleton ∧ HasMILP (policies M B q h) := by sorry

end OMA.S_arxiv_2008_05784
