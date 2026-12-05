import Mathlib

/-! # Hall-Littlewood polynomials for n-tuples that are not partitions
https://mathoverflow.net/questions/479825

We use the standard finite-variable Weyl-symmetrizer normalization.  Thus the
formula applies to an arbitrary integer tuple (not only a dominant one), and
also gives a directly executable subset/determinant expansion. -/

namespace OMA.S_mo_479825
open scoped BigOperators

abbrev Pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def count {n : ℕ} (s A : Finset (Fin n × Fin n)) (i : Fin n) : ℕ :=
  (s.filter (fun p => (if p ∈ A then p.2 else p.1) = i)).card

def multiplicity {n : ℕ} (lam : Fin n → ℤ) (z : ℤ) : ℕ :=
  (Finset.univ.filter (fun i => lam i = z)).card

def phi {K : Type*} [Field K] (t : K) (m : ℕ) : K :=
  ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), t ^ k

def norm {K : Type*} [Field K] {n : ℕ} (t : K) (lam : Fin n → ℤ) : K :=
  ∏ z ∈ Finset.univ.image lam, phi t (multiplicity lam z)

def weyl {K : Type*} [Field K] {n : ℕ} (t : K) (x : Fin n → K)
    (lam : Fin n → ℤ) : K :=
  (∑ σ : Equiv.Perm (Fin n), (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) *
    (∏ i, x (σ i) ^ lam i) *
    (∏ p ∈ Pairs n, (x (σ p.1) - t * x (σ p.2)))) /
  (∏ p ∈ Pairs n, (x p.1 - x p.2))

/-- The standard Hall--Littlewood Weyl symmetrizer, extended to every
integer n-tuple.  The factor `norm` is the usual `v_lam(t)`. -/
def hallLittlewood {K : Type*} [Field K] {n : ℕ} (t : K) (x : Fin n → K)
    (lam : Fin n → ℤ) : K :=
  (1 / norm t lam) * weyl t x lam

theorem main : ∀ {K : Type*} [Field K] {n : ℕ} (t : K) (x : Fin n → K)
    (lam : Fin n → ℤ), (∀ i, x i ≠ 0) →
    hallLittlewood t x lam =
      (1 / norm t lam) *
        ((∑ A ∈ (Pairs n).powerset, (-t) ^ A.card *
          (Matrix.of (fun i j : Fin n => x i ^
            (lam j + (count (Pairs n) A j : ℤ)))).det) /
          (∏ p ∈ Pairs n, (x p.1 - x p.2))) := by sorry
end OMA.S_mo_479825
