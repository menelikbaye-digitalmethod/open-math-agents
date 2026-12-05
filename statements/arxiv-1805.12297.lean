import Mathlib

/-!
# Truncated Schubert rank inequalities

Rahul Singh, *Conormal Varieties on the Cominuscule Grassmannian - II*,
Lemma 3.10.
https://arxiv.org/abs/1805.12297

A k-plane satisfying the rank conditions for the first k values of a
permutation satisfies the conditions from its first d values with defect
d - k. The converse holds if the first d values of the permutation decrease.
The coordinate flag is indexed by the number of included basis vectors.
-/

namespace OMA.S_arxiv_1805_12297

def permutationValue {n : ℕ} (w : Equiv.Perm (Fin n)) (a : ℕ) : ℕ :=
  if ha : a < n then (w ⟨a, ha⟩).val else 0

def rankCount {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun a => permutationValue w a < i)).card

def coordinateFlag (K : Type*) [Field K] (n i : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K ((Pi.basisFun K (Fin n)) '' {a | (a : ℕ) < i})

theorem main :
    ∀ {K : Type*} [Field K] [IsAlgClosed K] {n k d : ℕ},
      k ≤ d → d ≤ n → ∀ (w : Equiv.Perm (Fin n))
      (U : Submodule K (Fin n → K)), Module.finrank K U = k →
      let schubert := ∀ i ∈ Finset.Icc 1 n,
        rankCount w i k ≤ Module.finrank K (U ⊓ coordinateFlag K n i : Submodule K _)
      let relaxed := ∀ i ∈ Finset.Icc 1 n,
        rankCount w i d - (d - k) ≤
          Module.finrank K (U ⊓ coordinateFlag K n i : Submodule K _)
      (schubert → relaxed) ∧
        (StrictAntiOn (permutationValue w) (Set.Iio d) → relaxed → schubert) := by
  sorry

end OMA.S_arxiv_1805_12297
