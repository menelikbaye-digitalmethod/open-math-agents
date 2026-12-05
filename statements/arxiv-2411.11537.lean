import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic

namespace OMA.S_arxiv_2411_11537

abbrev Exponent (n : ℕ) := Fin n → ℕ
abbrev Support (n : ℕ) := Finset (Fin n)

def IsSymbolicMonomial {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (a : Exponent n) : Prop :=
  ∀ C : Support n, (∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) → k ≤ ∑ u ∈ C, a u

def IsOrdinaryMonomial {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (a : Exponent n) : Prop :=
  ∃ edges : Fin k → Fin n × Fin n,
    (∀ i, G.Adj (edges i).1 (edges i).2) ∧
    ∀ u : Fin n,
      (∑ i : Fin k, ((if (edges i).1 = u then 1 else 0) +
        (if (edges i).2 = u then 1 else 0) : ℕ)) ≤ a u

def IsKoszulChain {n : ℕ} {K : Type} [Field K]
    (monomialIn : Exponent n → Prop) (a : Exponent n) (i : ℕ)
    (z : Support n → K) : Prop :=
  ∀ S, z S ≠ 0 → S.card = i ∧ (∀ u ∈ S, 0 < a u) ∧
    monomialIn (fun u => a u - if u ∈ S then 1 else 0)

def boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) : K :=
  ∑ u ∈ Finset.univ.filter (fun u => u ∉ S),
    (-1 : K) ^ (S.filter (fun v => v < u)).card * z (insert u S)

def HasNonzeroKoszulHomology {n : ℕ} (K : Type) [Field K]
    (monomialIn : Exponent n → Prop) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain monomialIn a i z ∧ (∀ S, boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain monomialIn a (i + 1) w ∧
      (∀ S, boundary w S = z S)

/-- Bounds on the regularity of the ideal as a graded module. -/
def RegularityAtMost {n : ℕ} (K : Type) [Field K]
    (monomialIn : Exponent n → Prop) (r : ℤ) : Prop :=
  ∀ (a : Exponent n) (i : ℕ), HasNonzeroKoszulHomology K monomialIn a i →
    ((∑ u : Fin n, a u : ℕ) : ℤ) - (i : ℤ) ≤ r

/-- Minh's regularity conjecture, Conjecture A. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
      0 < k → ∀ r : ℤ,
        (RegularityAtMost K (IsSymbolicMonomial G k) r ↔
          RegularityAtMost K (IsOrdinaryMonomial G k) r) := by
  sorry

end OMA.S_arxiv_2411_11537
