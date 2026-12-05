import Mathlib

/-!
# Koszul duality and coherent sheaves on projective space
[Source](https://mathoverflow.net/questions/304014)
-/

namespace OMA.S_mo_304014

/-- The `d`-th graded piece of the exterior algebra `ExteriorAlgebra k V`. -/
def exteriorPiece (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
    (d : ℕ) : Submodule k (ExteriorAlgebra k V) :=
  (LinearMap.range (ExteriorAlgebra.ι k : V →ₗ[k] ExteriorAlgebra k V)) ^ d

/-- The Koszul dual of Beilinson's quiver algebra for `ℙⁿ` over `k`, realized as
upper-triangular `(n + 1) × (n + 1)` matrices over `Λ(k^{n+1})` whose `(i, j)` entry
lies in `Λ^{j - i}(k^{n+1})` for `i ≤ j` and is `0` for `i > j`. -/
def BeilinsonKoszulDual (k : Type*) [CommRing k] (n : ℕ) :
    Subalgebra k (Matrix (Fin (n + 1)) (Fin (n + 1)) (ExteriorAlgebra k (Fin (n + 1) → k))) where
  carrier := {M | ∀ i j : Fin (n + 1),
    (j < i → M i j = 0) ∧ (i ≤ j → M i j ∈ exteriorPiece k (Fin (n + 1) → k) (j.val - i.val))}
  add_mem' := by
    intro A B hA hB i j
    constructor
    · intro hji
      simp [(hA i j).1 hji, (hB i j).1 hji]
    · intro hij
      exact Submodule.add_mem _ ((hA i j).2 hij) ((hB i j).2 hij)
  mul_mem' := by
    intro A B hA hB i k'
    constructor
    · intro hki
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : j < i
      · rw [(hA i j).1 hij, zero_mul]
      · have hjk : k' < j := lt_of_lt_of_le hki (not_lt.mp hij)
        rw [(hB j k').1 hjk, mul_zero]
    · intro hik
      simp only [Matrix.mul_apply]
      apply Submodule.sum_mem
      intro j _
      by_cases hij : j < i
      · rw [(hA i j).1 hij, zero_mul]
        exact Submodule.zero_mem _
      · by_cases hjk : k' < j
        · rw [(hB j k').1 hjk, mul_zero]
          exact Submodule.zero_mem _
        · have hij' : i ≤ j := not_lt.mp hij
          have hjk' : j ≤ k' := not_lt.mp hjk
          have hdeg : (j.val - i.val) + (k'.val - j.val) = k'.val - i.val := by
            omega
          rw [← hdeg, exteriorPiece, pow_add]
          exact Submodule.mul_mem_mul ((hA i j).2 hij') ((hB j k').2 hjk')
  one_mem' := by
    intro i j
    constructor
    · intro hji
      simp [ne_of_gt hji]
    · intro hij
      by_cases heq : i = j
      · subst heq
        simp only [Matrix.one_apply_eq, Nat.sub_self]
        rw [exteriorPiece, pow_zero, Submodule.one_eq_span]
        exact Submodule.mem_span_singleton_self 1
      · simp [heq]
  algebraMap_mem' := by
    intro c i j
    constructor
    · intro hji
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, ne_of_gt hji]
    · intro hij
      by_cases heq : i = j
      · subst heq
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
          Nat.sub_self]
        apply Submodule.smul_mem
        rw [exteriorPiece, pow_zero, Submodule.one_eq_span]
        exact Submodule.mem_span_singleton_self 1
      · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, heq]

/-- The `d`-th graded piece of `BeilinsonKoszulDual k n`. -/
def beilinsonKoszulDualPiece (k : Type*) [CommRing k] (n : ℕ) (d : ℕ) :
    Submodule k (BeilinsonKoszulDual k n) where
  carrier := {M | ∀ i j : Fin (n + 1), i.val + d ≠ j.val → M.1 i j = 0}
  add_mem' := by
    intro A B hA hB i j hij
    simp [hA i j hij, hB i j hij]
  zero_mem' := by
    intro i j _
    rfl
  smul_mem' := by
    intro c A hA i j hij
    simp [hA i j hij]

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∃ (e : BeilinsonKoszulDual ℂ n ≃ₐ[ℂ] ExteriorAlgebra ℂ (Fin (n + 1) → ℂ)),
        ∀ (d : ℕ) (x : BeilinsonKoszulDual ℂ n),
          x ∈ beilinsonKoszulDualPiece ℂ n d →
            e x ∈ exteriorPiece ℂ (Fin (n + 1) → ℂ) d := by
  sorry

end OMA.S_mo_304014
