import Mathlib

/-!
Conjecture 2 (Saturation Gap Conjecture) of Gesmundo, Kayser and Telen,
https://arxiv.org/html/2307.02560v2. The summation ends at (n-3), as printed.
General points are parametrized by a nonempty principal Zariski open
subset of the dense affine chart in which all first coordinates are 1.
-/

open MvPolynomial

namespace OMA.S_arxiv_2307_02560

def hilbertRing (n : ℕ) (t : ℤ) : ℕ :=
  if 0 ≤ t then (n + t.toNat).choose n else 0

def predicted (n d r e : ℕ) : Prop :=
  0 < e ∧
    (hilbertRing n (d + e) : ℤ) - r ≤
      ∑ j ∈ Finset.range (n - 3),
        (-1 : ℤ) ^ (j + 2) *
          hilbertRing n ((d : ℤ) + e - ((j : ℤ) + 1) * d) *
          ((hilbertRing n d - r).choose (j + 1) : ℤ)

noncomputable def chopped {K : Type*} [Field K] {n r : ℕ} (z : Fin r → Fin n → K) (d : ℕ) :
    Ideal (MvPolynomial (Fin (n + 1)) K) :=
  Ideal.span {p | p.IsHomogeneous d ∧ ∀ i, eval (Fin.cases 1 (z i)) p = 0}

noncomputable def hilbertChopped {K : Type*} [Field K] {n r : ℕ}
    (z : Fin r → Fin n → K) (d t : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule (Fin (n + 1)) K t).map
    (Ideal.Quotient.mkₐ K (chopped z d)).toLinearMap)

def generalGap (K : Type*) [Field K] (n d r gamma : ℕ) : Prop :=
  ∃ f : MvPolynomial (Fin r × Fin n) K, f ≠ 0 ∧
    ∀ z : Fin r → Fin n → K, eval (fun p => z p.1 p.2) f ≠ 0 →
      IsLeast {e : ℕ | 0 < e ∧ hilbertChopped z d (d + e) = r} gamma

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    ∀ n d r : ℕ, 0 < n → 0 < d → 0 < r → r < hilbertRing n d - n →
      ∃ gamma : ℕ, generalGap K n d r gamma ∧ IsLeast {e | predicted n d r e} gamma := by
  sorry

end OMA.S_arxiv_2307_02560
