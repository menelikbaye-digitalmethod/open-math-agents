import Mathlib

/-!
# Local conditions that force polynomial growth in vertex-transitive graphs

Source: https://mathoverflow.net/questions/514593/local-conditions-on-vertex-transitive-graphs-that-guarantee-polynomial-growth
Credit: @romechenko

The volume criteria are from Tessera and Tointon, arXiv:1908.06044,
Theorem 1.3, and arXiv:2001.01467, Theorem 1.12. The boundary criterion
uses the isoperimetric implication in Theorem 7.1 of the latter paper.
-/

namespace OMA.S_mo_514593

open SimpleGraph

def Admissible {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∀ v : V, (G.neighborSet v).Finite) ∧
    ∀ u v : V, ∃ e : G ≃g G, e u = v

/-- Cardinality of the closed graph-distance ball. -/
noncomputable def ballSize {V : Type*} (G : SimpleGraph V) (o : V) (r : ℕ) : ℕ :=
  Nat.card {v : V // G.edist o v ≤ r}

noncomputable def boundarySize {V : Type*} (G : SimpleGraph V) (A : Finset V) : ℕ :=
  Nat.card {v : V // v ∉ A ∧ ∃ u ∈ A, G.Adj u v}

def PolynomialGrowth {V : Type*} (G : SimpleGraph V) (o : V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ r : ℕ,
    (ballSize G o r : ℝ) ≤ C * ((r : ℝ) + 1) ^ d

theorem main :
    (∀ K : ℝ, 1 ≤ K → ∃ R : ℕ, 0 < R ∧
      ∀ {V : Type*} (G : SimpleGraph V) (o : V), Admissible G →
        (∃ r : ℕ, R ≤ r ∧ (ballSize G o (3 * r) : ℝ) ≤ K * ballSize G o r) →
        PolynomialGrowth G o) ∧
    (∀ d : ℕ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {V : Type*} (G : SimpleGraph V) (o : V), Admissible G →
        ∀ r : ℕ, 1 ≤ r → (ballSize G o r : ℝ) ≤ ε * (r : ℝ) ^ (d + 1) →
          ∀ m : ℕ, r ≤ m →
            (ballSize G o m : ℝ) ≤ C * ((m : ℝ) / r) ^ d * ballSize G o r) ∧
    (∀ {V : Type*} (G : SimpleGraph V) (o : V), Admissible G →
      (∃ p C : ℝ, 0 ≤ p ∧ p < 1 ∧ 0 < C ∧
        ∀ M : ℕ, ∃ A : Finset V, M < A.card ∧
          (boundarySize G A : ℝ) ≤ C * (A.card : ℝ) ^ p) →
      PolynomialGrowth G o) := by
  sorry

end OMA.S_mo_514593
