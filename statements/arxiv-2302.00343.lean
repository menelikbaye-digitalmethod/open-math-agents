import Mathlib

/-!
# Flag accuracy of MAT-free hyperplane arrangements

Source: Paul Mücksch, Gerhard Roehrle, and Tan Nhat Tran,
https://arxiv.org/abs/2302.00343
Credit: @romechenko

Problem 1.12, using Definition 2.12 and the exponent formula in Remark 2.13.
We work in the essentialization as in §2.1, measuring each flat modulo the
common intersection. The prescribed factorization of the characteristic
polynomial at every flat in the flag is equivalent to freeness with the
prescribed exponents there, by Terao's factorization and Abe's division
theorem (https://arxiv.org/abs/1502.07520), applied up the flag.
-/

namespace OMA.S_arxiv_2302_00343

open scoped BigOperators

variable {K : Type} [Field K] {n : ℕ}

abbrev Flat (K : Type) [Field K] (n : ℕ) := Submodule K (Fin n → K)
abbrev Arrangement (K : Type) [Field K] (n : ℕ) := Finset (Flat K n)

def intersection (A : Arrangement K n) : Flat K n :=
  A.inf id

noncomputable def restrict (A : Arrangement K n) (X : Flat K n) :
    Arrangement K n := by
  classical
  exact (A.filter fun H => ¬ X ≤ H).image (fun H => X ⊓ H)

noncomputable def earlier {m : ℕ} (blocks : Fin m → Arrangement K n) (i : Fin m) :
    Arrangement K n := by
  classical
  exact (Finset.univ.filter fun j => j < i).biUnion blocks

def IsMATPartition (A : Arrangement K n) {m : ℕ} (blocks : Fin m → Arrangement K n) :
    Prop :=
  (∀ i, (blocks i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) ∧
  (∀ H, H ∈ A ↔ ∃ i, H ∈ blocks i) ∧
  ∀ i,
    n - Module.finrank K (intersection (blocks i)) = (blocks i).card ∧
    (∃ x ∈ intersection (blocks i), ∀ H ∈ earlier blocks i, x ∉ H) ∧
    ∀ H ∈ blocks i, (earlier blocks i).card = (restrict (earlier blocks i) H).card + i.val

/-- Whitney's subset expansion for the restriction to `X`, in the quotient
by the common intersection of the original arrangement. -/
noncomputable def characteristic (A : Arrangement K n) (X : Flat K n) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (restrict A X).powerset,
    let Y : Flat K n := X ⊓ intersection S
    Polynomial.monomial
      (Module.finrank K Y - Module.finrank K (intersection A))
      ((-1 : ℤ) ^ S.card)

noncomputable def matExponent {m : ℕ} (blocks : Fin m → Arrangement K n)
    (rank index : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => rank - index ≤ (blocks j).card).card

theorem main :
    ∀ (K : Type) [Field K], ∀ n (A : Arrangement K n),
      (∀ H ∈ A, Module.finrank K H + 1 = n) →
      ∀ m (blocks : Fin m → Arrangement K n), IsMATPartition A blocks →
        let rank := n - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K n, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ)) := by
  sorry

end OMA.S_arxiv_2302_00343
