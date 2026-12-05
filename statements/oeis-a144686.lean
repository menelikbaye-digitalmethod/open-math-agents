import Mathlib

/-!
# Maximum size of a connected acyclic domain of permutations (A144686)

Source: https://oeis.org/A144686
Credit: @phpoh

A144686: maximum size of a connected acyclic domain of permutations of n
elements with diameter n*(n-1)/2. The entry records (Felsner and Valtr; Karpov
and Slinko): a(n) is at most 2.487^n and at least 2.076^n for large enough n.
This file states those eventual bounds: every connected acyclic domain of full
diameter has at most 2.487^n members, and some such domain has at least
2.076^n members, for all large n.

Setup: a vote is a permutation of Fin n (a ranking, best first). The Kendall
tau distance counts discordant pairs. A domain (a finite set of votes) is
acyclic in the Condorcet sense when no ordered triple of distinct alternatives
carries a full cyclic profile, connected when any two members join by
single-swap steps, and of full diameter when its largest pairwise distance is
n*(n-1)/2.
-/

namespace OMA.S_oeis_a144686

/-- A vote: a ranking of n alternatives, best first. -/
abbrev Vote (n : ℕ) := Equiv.Perm (Fin n)

/-- Kendall tau distance: number of pairs ranked in opposite order. -/
noncomputable def ktDist {n : ℕ} (π π' : Vote n) : ℕ :=
  ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (π⁻¹ p.1 < π⁻¹ p.2) ≠ (π'⁻¹ p.1 < π'⁻¹ p.2)).card

/-- One cyclic orientation of the triple a, b, c in a ranking. -/
def IsCyclic {n : ℕ} (π : Vote n) (a b c : Fin n) : Prop :=
  (π⁻¹ a < π⁻¹ b ∧ π⁻¹ b < π⁻¹ c) ∨
    (π⁻¹ b < π⁻¹ c ∧ π⁻¹ c < π⁻¹ a) ∨ (π⁻¹ c < π⁻¹ a ∧ π⁻¹ a < π⁻¹ b)

/-- Acyclic domain in the Condorcet sense: no ordered distinct triple carries
a full cycle. -/
def IsAcyclicDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
    ¬ ∃ π₁ ∈ D, ∃ π₂ ∈ D, ∃ π₃ ∈ D,
      IsCyclic π₁ a b c ∧ IsCyclic π₂ b c a ∧ IsCyclic π₃ c a b

/-- Connected in the permutohedron: members join by single-swap steps in D. -/
def IsConnectedDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  ∀ π ∈ D, ∀ π' ∈ D,
    Relation.ReflTransGen (fun σ τ : Vote n => ktDist σ τ = 1) π π'

/-- Diameter: largest Kendall tau distance between two members. -/
noncomputable def domainDiam {n : ℕ} (D : Finset (Vote n)) : ℕ :=
  (D.product D).sup fun p => ktDist p.1 p.2

/-- Valid domain: nonempty, acyclic, connected, of full diameter n*(n-1)/2. -/
noncomputable def ValidDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  D.Nonempty ∧ IsAcyclicDomain D ∧ IsConnectedDomain D ∧
    domainDiam D = n * (n - 1) / 2

/-- Eventual Felsner-Valtr-Karpov-Slinko bounds on the maximum size. -/
theorem main : Filter.Eventually (fun n : ℕ =>
    (∀ D : Finset (Vote n), ValidDomain D → (D.card : ℝ) ≤ (2.487 : ℝ) ^ n) ∧
      ∃ D : Finset (Vote n), ValidDomain D ∧ (2.076 : ℝ) ^ n ≤ (D.card : ℝ))
    Filter.atTop := by
  sorry

end OMA.S_oeis_a144686
