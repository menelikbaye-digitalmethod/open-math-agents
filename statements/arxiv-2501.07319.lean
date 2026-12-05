import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_arxiv_2501_07319

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Support (n : ℕ) := Finset (Fin n)

noncomputable def edgeIdeal {n : ℕ} (K : Type) [Field K] (G : SimpleGraph (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ u v : Fin n, G.Adj u v ∧ f = MvPolynomial.X u * MvPolynomial.X v}

def KoszulFace {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (S : Support n) : Prop :=
  (∀ j ∈ S, 0 < a j) ∧
    MvPolynomial.monomial (a - ∑ j ∈ S, Finsupp.single j 1) (1 : K) ∈ J

def IsKoszulChain {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ)
    (z : Support n → K) : Prop :=
  ∀ S, z S ≠ 0 → S.card = i ∧ KoszulFace J a S

/-- The Koszul boundary in one multidegree, with the vertex order fixing signs. -/
def boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) : K :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (-1 : K) ^ (S.filter (fun v => v < j)).card * z (insert j S)

def HasKoszulHomology {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain J a i z ∧ (∀ S, boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain J a (i + 1) w ∧ (∀ S, boundary w S = z S)

noncomputable def shiftIdeal {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a : Exponent n, HasKoszulHomology J a i ∧
    f = MvPolynomial.monomial a (1 : K)}

def associatedToQuotient {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  associatedPrimes (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ J)

/-- Conjecture A on persistence of associated primes of homological
shift ideals of powers of an edge ideal. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
      max 1 i ≤ k →
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
        associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i) := by
  sorry

end OMA.S_arxiv_2501_07319
