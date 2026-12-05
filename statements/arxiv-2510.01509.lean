import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_arxiv_2510_01509

abbrev KSubset (n k : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
abbrev XorVertex (n k : ℕ) := KSubset n k × KSubset n k

def xorAdjacent {n k : ℕ} (a b : XorVertex n k) : Prop :=
  (Disjoint a.1.val b.1.val ∧ ¬ Disjoint a.2.val b.2.val) ∨
    (Disjoint a.2.val b.2.val ∧ ¬ Disjoint a.1.val b.1.val)

def IsXorClique {n k : ℕ} (S : Finset (XorVertex n k)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → xorAdjacent a b

def predictedCliqueNumber (n k : ℕ) : ℕ :=
  n / k + (Nat.choose (2 * k) k * k / 2 - k)

/-- The eventual exact clique number of the xor-square, Conjecture 1.2. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      ∃ N : ℕ, ∀ n ≥ N,
        (∀ S : Finset (XorVertex n k), IsXorClique S →
          S.card ≤ predictedCliqueNumber n k) ∧
        (∃ S : Finset (XorVertex n k), IsXorClique S ∧
          S.card = predictedCliqueNumber n k) := by
  sorry

end OMA.S_arxiv_2510_01509
