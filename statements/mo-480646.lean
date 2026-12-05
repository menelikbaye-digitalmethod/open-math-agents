import Mathlib

/-!
# Map between Weyl modules in terms of Young tableaux

Source: https://mathoverflow.net/questions/480646 (Martin Ortiz, 14 October 2024).

For a single-row dominant weight `λ = (k, 0, ..., 0)` (`k ≥ 1`), the irreducible
`GL_n(ℂ)`-representation `V_λ` is isomorphic to `Sym^k(ℂ^n)`, modeled here as
`MvPolynomial.homogeneousSubmodule (Fin n) ℂ k`. Its semistandard Young tableaux of shape `(k)`
with entries in `{0, ..., n - 1}` (modeling `{1, ..., n}`) correspond to degree-`k` monomials
`monomial T 1` indexed by entry-multiplicity vectors `T : Fin n →₀ ℕ` with `∑ i, T i = k`.

Replacing one box containing entry `i` by `0` (representing `1`) and straightening the single row
replaces `T` by `T - Finsupp.single i 1 + Finsupp.single 0 1`; summing over all `k` boxes of `T`,
tensoring with the unique shape-`(1, 0, ..., 0)` tableau `[0]` (`X 0`), and projecting onto
`V_{λ + (1, 0, ..., 0)} ≅ Sym^{k+1}(ℂ^n)` multiplies by `X 0`.

The question asks whether this linear map `φ` is always injective. The answer is no: even for
`λ = (k, 0, ..., 0)` with `n ≥ 2` and `k ≥ 1`, `φ` fails to be injective.
-/

namespace OMA.S_mo_480646

open MvPolynomial

/-- For a single-row semistandard Young tableau encoded by its entry multiplicities
`T : Fin n →₀ ℕ`, `tableauStep hn T` sums over every box of `T` the result of replacing that
box's entry with `0` (representing `1`), straightening, and multiplying by `[0]` (`X 0`). -/
noncomputable def tableauStep {n : ℕ} (hn : 0 < n) (T : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
  X ⟨0, hn⟩ * ∑ i : Fin n, (T i : ℂ) • monomial (T - Finsupp.single i 1 + Finsupp.single ⟨0, hn⟩ 1) 1

/-- Underlying function of `rawTableauMap hn`. -/
noncomputable def rawTableauFun {n : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ T ∈ P.support, P.coeff T • tableauStep hn T

/-- Linear extension of `tableauStep hn` to all polynomials in `n` variables over `ℂ`. -/
noncomputable def rawTableauMap {n : ℕ} (hn : 0 < n) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun := rawTableauFun hn
  map_add' P Q := by
    have hsub : ∀ R : MvPolynomial (Fin n) ℂ, R.support ⊆ P.support ∪ Q.support →
        rawTableauFun hn R = ∑ T ∈ P.support ∪ Q.support, R.coeff T • tableauStep hn T :=
      fun R hR => Finset.sum_subset hR fun T _ hT => by simp [notMem_support_iff.mp hT]
    rw [hsub (P + Q) support_add, hsub P Finset.subset_union_left, hsub Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [coeff_add, add_smul]
  map_smul' c P := by
    simp only [RingHom.id_apply, rawTableauFun, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := fun T hT =>
      mem_support_iff.mpr fun h0 => mem_support_iff.mp hT (by simp [coeff_smul, h0])
    rw [Finset.sum_subset hsub (fun T _ hT => by simp [notMem_support_iff.mp hT])]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_smul]

/-- The map `φ : V_{(k, 0, ..., 0)} →ₗ[ℂ] V_{(k + 1, 0, ..., 0)}` between single-row Weyl
modules sending a tableau `T` to `∑ j, T_{1j} ⊗ [1]` projected to `V_{(k + 1, 0, ..., 0)}`. -/
noncomputable def tableauMap (n k : ℕ) (hn : 0 < n) :
    homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] homogeneousSubmodule (Fin n) ℂ (k + 1) where
  toFun P := ⟨rawTableauFun hn P.1, by
    have hP := (mem_homogeneousSubmodule k P.1).mp P.2
    rw [mem_homogeneousSubmodule]
    unfold rawTableauFun
    apply IsHomogeneous.sum
    intro T hT
    have hnz : P.1.coeff T ≠ 0 := mem_support_iff.mp hT
    have hdeg : ∑ j : Fin n, T j = k := by
      have hw := hP hnz
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hw
    have hstep : (tableauStep hn T).IsHomogeneous (k + 1) := by
      rw [tableauStep, Finset.mul_sum]
      apply IsHomogeneous.sum
      intro i _
      by_cases hi : T i = 0
      · rw [hi, Nat.cast_zero, zero_smul, mul_zero]
        exact isHomogeneous_zero _ _ _
      · rw [mul_smul_comm, X, monomial_mul, one_mul]
        have hmon : (monomial (Finsupp.single ⟨0, hn⟩ 1 +
            (T - Finsupp.single i 1 + Finsupp.single ⟨0, hn⟩ 1)) (1 : ℂ)).IsHomogeneous (k + 1) := by
          refine isHomogeneous_monomial 1 ?_
          have h1 : 1 ≤ T i := Nat.pos_of_ne_zero hi
          have hle : Finsupp.single i 1 ≤ T := Finsupp.single_le_iff.mpr h1
          have hsum_single : ∀ x : Fin n, (∑ j : Fin n, (Finsupp.single x 1 : Fin n →₀ ℕ) j) = 1 :=
            fun x => by simp [Finsupp.single_apply]
          have hsub : (∑ j : Fin n, (T - Finsupp.single i 1 : Fin n →₀ ℕ) j) + 1 = ∑ j : Fin n, T j := by
            have hadd := tsub_add_cancel_of_le hle
            calc (∑ j : Fin n, (T - Finsupp.single i 1 : Fin n →₀ ℕ) j) + 1
                = (∑ j : Fin n, (T - Finsupp.single i 1 : Fin n →₀ ℕ) j) +
                    (∑ j : Fin n, (Finsupp.single i 1 : Fin n →₀ ℕ) j) := by rw [hsum_single]
              _ = ∑ j : Fin n, (T - Finsupp.single i 1 + Finsupp.single i 1 : Fin n →₀ ℕ) j := by
                  rw [← Finset.sum_add_distrib]; rfl
              _ = ∑ j : Fin n, T j := by rw [hadd]
          rw [Finsupp.degree_eq_sum]
          calc ∑ j : Fin n, (Finsupp.single ⟨0, hn⟩ 1 +
                  (T - Finsupp.single i 1 + Finsupp.single ⟨0, hn⟩ 1) : Fin n →₀ ℕ) j
              = (∑ j : Fin n, (Finsupp.single ⟨0, hn⟩ 1 : Fin n →₀ ℕ) j) +
                  ((∑ j : Fin n, (T - Finsupp.single i 1 : Fin n →₀ ℕ) j) +
                    (∑ j : Fin n, (Finsupp.single ⟨0, hn⟩ 1 : Fin n →₀ ℕ) j)) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; rfl
            _ = 1 + ((∑ j : Fin n, (T - Finsupp.single i 1 : Fin n →₀ ℕ) j) + 1) := by
                rw [hsum_single]
            _ = 1 + k := by rw [hsub, hdeg]
            _ = k + 1 := add_comm 1 k
        exact fun d hd => hmon (fun h0 => hd (by simp [coeff_smul, h0]))
    exact fun d hd => hstep (fun h0 => hd (by simp [coeff_smul, h0]))⟩
  map_add' P Q := Subtype.ext (map_add (rawTableauMap hn) P.1 Q.1)
  map_smul' c P := Subtype.ext (map_smul (rawTableauMap hn) c P.1)

/-- For every `n ≥ 2` and `k ≥ 1`, the Weyl-module tableau map `tableauMap` is not injective. -/
theorem main :
    ∀ (n k : ℕ) (hn : 2 ≤ n), 1 ≤ k →
      ¬ Function.Injective (tableauMap n k (by omega : 0 < n)) := by
  sorry

end OMA.S_mo_480646
