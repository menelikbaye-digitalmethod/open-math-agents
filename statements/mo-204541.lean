import Mathlib

/-!
# Polynomial degree versus the stated cube sensitivity

Source: MathOverflow question 204541 (https://mathoverflow.net/questions/204541).
The squared-length threshold is exactly 2m as in the posted definition of Δ.
At m = 1, each nonzero allowed displacement has squared length at least 4,
so no displacement qualifies. A nonconstant partition of the one-dimensional
cube then forces degree one while both sensitivity numbers are zero.
-/

namespace OMA.S_mo_204541

open MvPolynomial

def cube (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {p | ∀ i, p i = -m ∨ p i = m}

def jumps {n : ℕ} (m : ℝ) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {q | (∀ i, q i = -(2 * m) ∨ q i = 0 ∨ q i = 2 * m) ∧
    ∑ i, q i ^ 2 = 2 * m ∧ p + q ∈ cube n m}

noncomputable def sensitivity {n : ℕ} (m : ℝ) (S T : Set (Fin n → ℝ)) : ℕ :=
  ⨆ p : S, (jumps m (p : Fin n → ℝ) ∩ T).ncard

def fits {n : ℕ} (a b : ℝ) (S T : Set (Fin n → ℝ)) (F G : MvPolynomial (Fin n) ℝ) :
    Prop :=
  (∀ p ∈ S, eval p F = a ∧ eval p G ≠ b) ∧
  (∀ p ∈ T, eval p F ≠ a ∧ eval p G = b)

theorem main :
    ¬ ∃ c : ℝ, 1 ≤ c ∧
      ∀ (n : ℕ) (m a b : ℝ) (S T : Set (Fin n → ℝ)) (F G : MvPolynomial (Fin n) ℝ),
        m ≠ 0 → a ≠ b → Disjoint S T → S ∪ T = cube n m →
        fits a b S T F G →
        (∀ F' G', fits a b S T F' G' →
          F.totalDegree ≤ F'.totalDegree ∧ G.totalDegree ≤ G'.totalDegree) →
        (max F.totalDegree G.totalDegree : ℝ) ≤
          (max (sensitivity m S T) (sensitivity m T S) : ℝ) ^ c := by
  sorry

end OMA.S_mo_204541
