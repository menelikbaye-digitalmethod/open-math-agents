import Mathlib

/-!
Nathanson asks which derivative multiplicity matrices arise from polynomials
over a field of characteristic zero, and asks for forbidden matrices.
Source: https://arxiv.org/abs/2203.02477, Sections 3 and 6.

For a given tuple of distinct nodes the criterion below only needs ranks of
linear systems on n+1 coefficients. Intersect the kernels for the derivatives
that must vanish. Each required nonzero derivative, and the leading
coefficient, must cut that intersection down in dimension. Allowing the
nodes to vary gives the realizable matrices as the union over distinct tuples.
The explicit forbidden matrix is the one in Theorem 8.
-/

namespace OMA.S_arxiv_2203_02477

open Polynomial
variable {K : Type*} [Field K] {m n : ℕ}

noncomputable abbrev Bounded (K : Type*) [Field K] (n : ℕ) := degreeLT K (n+1)

noncomputable def jet (n : ℕ) (x : K) (d : ℕ) : Bounded K n →ₗ[K] K :=
  (leval x).comp (((derivative ^ d).comp (degreeLT K (n+1)).subtype))

def Realizable (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  ∃ p : Bounded K n, (p.1.coeff n ≠ 0) ∧ ∀ i j,
    (((derivative^[j.val]) p.1).rootMultiplicity (x i)) = M i j

noncomputable def zeroSpace (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Submodule K (Bounded K n) :=
  ⨅ (i : Fin m) (j : Fin (n+1)) (k : Fin (M i j)),
    LinearMap.ker (jet n (x i) (j.val+k.val))

noncomputable def required (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Option (Fin m × Fin (n+1)) → Bounded K n →ₗ[K] K
  | none => (lcoeff K n).comp (degreeLT K (n+1)).subtype
  | some (i,j) => jet n (x i) (j.val + M i j)

def RankTest (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  ∀ r, Module.finrank K ↥(zeroSpace x M ⊓ LinearMap.ker (required x M r)) <
    Module.finrank K ↥(zeroSpace x M)

def Admissible (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  (∀ i (j : Fin n), 0 < M i j.castSucc → M i j.succ + 1 = M i j.castSucc) ∧
    ∀ j, ∑ i, M i j ≤ n-j.val

def forbidden : Fin 2 → Fin 4 → ℕ := ![![2,1,0,0], ![1,0,1,0]]

theorem main :
    ∀ (K : Type*) [Field K] [CharZero K],
      (∀ {m n : ℕ} (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ),
        Function.Injective x → (Realizable x M ↔ RankTest x M)) ∧
      (∀ {m n : ℕ} (M : Fin m → Fin (n+1) → ℕ),
        (∃ x : Fin m → K, Function.Injective x ∧ Realizable x M) ↔
          ∃ x : Fin m → K, Function.Injective x ∧ RankTest x M) ∧
      Admissible forbidden ∧
      (∀ x : Fin 2 → K, Function.Injective x → ¬ Realizable x forbidden) := by
  sorry

end OMA.S_arxiv_2203_02477
