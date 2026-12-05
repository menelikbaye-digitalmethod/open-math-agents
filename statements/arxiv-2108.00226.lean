import Mathlib

/-!
# Dual Cauchy identity for elementary and monomial symmetric functions

Bertrand Eynard and Danilo Lewański, *A natural basis for intersection numbers*,
Section 6.1, equation (103).
https://arxiv.org/abs/2108.00226

A partition with at most n parts, each at most m, is represented by its
multiset of n parts padded with zeros. The monomial symmetric function sums
one monomial for each distinct ordering of the padded parts. The elementary
symmetric factor is the product of the elementary symmetric functions at
those parts, with each zero part contributing 1.
-/

namespace OMA.S_arxiv_2108_00226

open Finset

def parts {m n : ℕ} (k : Fin n → Fin (m + 1)) : Multiset ℕ :=
  (univ : Finset (Fin n)).val.map fun i => (k i : ℕ)

noncomputable def monomialSymmetric {R : Type*} [CommSemiring R] {m n : ℕ}
    (v : Fin n → R) (μ : Multiset ℕ) : R :=
  ∑ k ∈ (univ : Finset (Fin n → Fin (m + 1))).filter (fun k => parts k = μ),
    ∏ i, v i ^ (k i : ℕ)

noncomputable def elementaryProduct {R : Type*} [CommSemiring R] {m : ℕ}
    (p : Fin m → R) (μ : Multiset ℕ) : R :=
  (μ.map ((univ : Finset (Fin m)).val.map p).esymm).prod

theorem main : ∀ {R : Type*} [CommSemiring R] {m n : ℕ}
    (p : Fin m → R) (v : Fin n → R),
    ∑ μ ∈ (univ : Finset (Fin n → Fin (m + 1))).image parts,
        elementaryProduct p μ * monomialSymmetric (m := m) v μ =
      ∏ i, ∏ j, (1 + p j * v i) := by
  sorry

end OMA.S_arxiv_2108_00226
