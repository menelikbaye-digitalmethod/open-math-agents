import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OMA.S_arxiv_2405_14833

abbrev Variables (n : ℕ) := Fin (n + n)
abbrev Polynomials (K : Type) [Field K] (n : ℕ) := MvPolynomial (Variables n) K
abbrev Support (n : ℕ) := Finset (Variables n)

noncomputable def binomialEdgeIdeal {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) : Ideal (Polynomials K n) :=
  let x : Fin n → Polynomials K n := fun i => MvPolynomial.X (i.castAdd n)
  let y : Fin n → Polynomials K n := fun i => MvPolynomial.X (Fin.natAdd n i)
  Ideal.span {f | ∃ u v : Fin n, G.Adj u v ∧ f = x u * y v - x v * y u}

/-- Polynomial representatives for chains in internal degree d. -/
def IsHomogeneousChain {n : ℕ} {K : Type} [Field K] (d i : ℕ)
    (z : Support n → Polynomials K n) : Prop :=
  ∀ S, if S.card = i ∧ i ≤ d then (z S).IsHomogeneous (d - i) else z S = 0

noncomputable def boundary {n : ℕ} {K : Type} [Field K]
    (z : Support n → Polynomials K n) (S : Support n) : Polynomials K n :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (-1 : Polynomials K n) ^ (S.filter (fun v => v < j)).card *
      MvPolynomial.X j * z (insert j S)

def HasGradedTor {n : ℕ} {K : Type} [Field K] (J : Ideal (Polynomials K n))
    (d i : ℕ) : Prop :=
  ∃ z : Support n → Polynomials K n,
    IsHomogeneousChain d i z ∧ (∀ S, boundary z S ∈ J) ∧
    ¬ ∃ w : Support n → Polynomials K n,
      IsHomogeneousChain d (i + 1) w ∧ (∀ S, z S - boundary w S ∈ J)

/-- The regularity of the quotient, via graded Koszul homology. -/
noncomputable def regularity {n : ℕ} {K : Type} [Field K]
    (J : Ideal (Polynomials K n)) : ℕ :=
  sSup {r | ∃ i : ℕ, HasGradedTor J (i + r) i}

/-- Conjecture 1.2 on subadditivity for unions of binomial edge ideals. -/
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (G H₁ H₂ : SimpleGraph (Fin n)),
      (∀ u v, G.Adj u v ↔ H₁.Adj u v ∨ H₂.Adj u v) →
      regularity (binomialEdgeIdeal K G) ≤
        regularity (binomialEdgeIdeal K H₁) + regularity (binomialEdgeIdeal K H₂) := by
  sorry

end OMA.S_arxiv_2405_14833
