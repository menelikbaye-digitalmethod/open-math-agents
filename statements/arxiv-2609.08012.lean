import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_arxiv_2609_08012

open scoped BigOperators

def IsUniform {V : Type} (r : ℕ) (edges : Finset (Finset V)) : Prop :=
  ∀ e ∈ edges, e.card = r

def IsTightTree (r t : ℕ) (edges : Finset (Finset (Fin (t + r - 1)))) : Prop :=
  IsUniform r edges ∧
  (∀ v : Fin (t + r - 1), ∃ e ∈ edges, v ∈ e) ∧
  ∃ order : Fin t ↪ Finset (Fin (t + r - 1)),
    Finset.univ.map order = edges ∧
    ∀ i : Fin t, 0 < i.val →
      ∃ z ∈ order i, ∃ p : Fin t, p < i ∧
        (∀ h : Fin t, h < i → z ∉ order h) ∧ (order i).erase z ⊆ order p

noncomputable def labelledCopies {n r t : ℕ} (tree : Finset (Finset (Fin (t + r - 1))))
    (host : Finset (Finset (Fin n))) : ℕ :=
  Nat.card {f : Fin (t + r - 1) ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host}

noncomputable def fallingFactorial (d : ℝ) (t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range t, (d - (j : ℝ))

/-- The hypergraph counting conjecture, Conjecture 2 in the source. -/
theorem main :
    ∀ (n r t : ℕ), 2 ≤ r → r ≤ n → 0 < t →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
      d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + r - 1)))), IsTightTree r t tree →
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ) := by
  sorry

end OMA.S_arxiv_2609_08012
