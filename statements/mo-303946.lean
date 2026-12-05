import Mathlib

/-!
MathOverflow 303946: Is this generalization of the Hopf map for quadratic field extensions
surjective?

Let `k` be a field of characteristic not equal to `2`, and let `L` be a quadratic extension
of `k` with non-trivial automorphism `σ ∈ Gal(L/k)`. Define:
- `H^0_2(L/k) = { y ∈ M_2(L) | σ(y)^T = y ∧ tr(y) = 0 }`
- `j(u, v) = (-σ(v), σ(u))`
- `M^j_2(L) = { x ∈ M_2(L) | x ∘ j = j ∘ x }`
- `h : M^j_2(L) → H^0_2(L/k)`, `h(x) = σ(x)^T diag(1, -1) x`.

Then `h` is surjective onto `H^0_2(L/k)` if and only if `k` admits an ordered Euclidean field
structure and `L = k(√(-d))` for some `d ∈ k` with `d > 0`.
-/

namespace OMA.S_mo_303946

/-- The space `H^0_2(L/k)` of tracefree `σ`-Hermitian `2 × 2` matrices over `L`. -/
def H20 (k L : Type) [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L) :
    Set (Matrix (Fin 2) (Fin 2) L) :=
  { y | (y.map σ).transpose = y ∧ y.trace = 0 }

/-- The `σ`-semilinear quaternionic structure `j(u, v) = (-σ(v), σ(u))` on `L^2`. -/
def jMap {k L : Type} [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L)
    (v : Fin 2 → L) : Fin 2 → L :=
  ![-σ (v 1), σ (v 0)]

/-- The `k`-subspace `M^j_2(L)` of `2 × 2` matrices over `L` commuting with `j`. -/
def Mj2 (k L : Type) [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L) :
    Set (Matrix (Fin 2) (Fin 2) L) :=
  { x | ∀ v : Fin 2 → L, x.mulVec (jMap σ v) = jMap σ (x.mulVec v) }

/-- The generalized Hopf map `h(x) = σ(x)^T * diag(1, -1) * x`. -/
def hopfMap {k L : Type} [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L)
    (x : Matrix (Fin 2) (Fin 2) L) : Matrix (Fin 2) (Fin 2) L :=
  (x.map σ).transpose * !![1, 0; 0, -1] * x

/-- Characterization of surjectivity of the generalized Hopf map `h : M^j_2(L) → H^0_2(L/k)`
when `char(k) ≠ 2` and `L / k` is a quadratic Galois extension with non-trivial automorphism `σ`. -/
theorem main :
    ∀ (k L : Type) [Field k] [Field L] [Algebra k L],
      (2 : k) ≠ 0 →
      Module.finrank k L = 2 →
      ∀ σ : L ≃ₐ[k] L, σ ≠ AlgEquiv.refl →
      ((∀ y ∈ H20 k L σ, ∃ x ∈ Mj2 k L σ, hopfMap σ x = y) ↔
        ∃ (_ : LinearOrder k) (_ : IsStrictOrderedRing k),
          (∀ a : k, 0 ≤ a → IsSquare a) ∧
          ∃ d : k, 0 < d ∧ ∃ ι : L, ι ^ 2 = algebraMap k L (-d)) := by
  sorry

end OMA.S_mo_303946
