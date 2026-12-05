import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_463794

/-- Wrapper around `AlgebraicClosure ℚ_[p]` carrying Mathlib's extended `p`-adic spectral norm. -/
def QpBar (p : ℕ) [Fact p.Prime] : Type :=
  AlgebraicClosure ℚ_[p]

noncomputable instance instFieldQpBar (p : ℕ) [Fact p.Prime] : Field (QpBar p) :=
  inferInstanceAs (Field (AlgebraicClosure ℚ_[p]))

noncomputable instance instAlgebraQpBar (p : ℕ) [Fact p.Prime] : Algebra ℚ_[p] (QpBar p) :=
  inferInstanceAs (Algebra ℚ_[p] (AlgebraicClosure ℚ_[p]))

instance instIsAlgebraicQpBar (p : ℕ) [Fact p.Prime] : Algebra.IsAlgebraic ℚ_[p] (QpBar p) :=
  inferInstanceAs (Algebra.IsAlgebraic ℚ_[p] (AlgebraicClosure ℚ_[p]))

noncomputable instance instNormedFieldQpBar (p : ℕ) [Fact p.Prime] : NormedField (QpBar p) :=
  spectralNorm.normedField ℚ_[p] (QpBar p)

noncomputable instance instNormedAlgebraQpBar (p : ℕ) [Fact p.Prime] :
    NormedAlgebra ℚ_[p] (QpBar p) :=
  spectralNorm.normedAlgebra ℚ_[p] (QpBar p)

/-- The `p`-adic complex numbers `ℂ_p`, defined as the completion of `AlgebraicClosure ℚ_[p]`
with respect to the `p`-adic spectral norm. -/
abbrev Cp (p : ℕ) [Fact p.Prime] : Type :=
  UniformSpace.Completion (QpBar p)

/-- The non-Archimedean projective tensor product seminorm on `M ⊗[ℚ_[p]] L`. -/
noncomputable def tensorNorm {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z : TensorProduct ℚ_[p] M L) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ l : List (M × L),
    z = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r}

/--
MathOverflow 463794: `p`-adic Banach space and complete tensor product.

For any prime `p`, let `ℂ_p` be the completion of the algebraic closure of `ℚ_[p]`
(`Cp p`), and let `M` be any ultrametric `ℚ_[p]`-Banach space.
1. `ℂ_p` is a complete ultrametric normed `ℚ_[p]`-algebra with `‖(1 : ℂ_p)‖ = 1`.
2. For any complete ultrametric normed `ℚ_[p]`-algebra `L` with `‖(1 : L)‖ = 1`
   (and in particular for `L = ℂ_p`), the non-Archimedean projective tensor seminorm
   `tensorNorm` equips `M ⊗[ℚ_[p]] L` with an ultrametric seminormed `ℚ_[p]`-space
   structure such that `tensorNorm (m ⊗ₜ 1) = ‖m‖` for all `m : M`.
3. Consequently, for every `ℚ_[p]`-Banach space `M`, there exists an ultrametric
   seminormed `ℚ_[p]`-space structure on `M ⊗[ℚ_[p]] ℂ_p` with norm `tensorNorm`, and
   for any such structure the natural map into the complete tensor product
   `M → M ⊗̂_{ℚ_[p]} ℂ_p` (`m ↦ ((m ⊗ₜ[ℚ_[p]] (1 : ℂ_p)) : UniformSpace.Completion _)`)
   is an `Isometry`.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      IsUltrametricDist (Cp p) ∧
      ‖(1 : Cp p)‖ = 1 ∧
      (∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
          [IsUltrametricDist M] [CompleteSpace M]
          (L : Type) [NormedRing L] [NormedAlgebra ℚ_[p] L]
          [IsUltrametricDist L] [CompleteSpace L],
        ‖(1 : L)‖ = 1 →
        (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖) ∧
        (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
          letI := inst
          IsUltrametricDist (TensorProduct ℚ_[p] M L) ∧
          Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M L)) ∧
          (∀ z : TensorProduct ℚ_[p] M L, ‖z‖ = tensorNorm (p := p) z) ∧
          (∀ x y : TensorProduct ℚ_[p] M L,
            dist x y = tensorNorm (p := p) (x - y))) ∧
        (∀ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
          letI := inst
          (∀ x y : TensorProduct ℚ_[p] M L,
            dist x y = tensorNorm (p := p) (x - y)) →
          Isometry (fun m : M =>
            ((m ⊗ₜ[ℚ_[p]] (1 : L) : TensorProduct ℚ_[p] M L) :
              UniformSpace.Completion (TensorProduct ℚ_[p] M L))))) ∧
      (∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
          [IsUltrametricDist M] [CompleteSpace M],
        (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : Cp p)) = ‖m‖) ∧
        (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M (Cp p)),
          letI := inst
          IsUltrametricDist (TensorProduct ℚ_[p] M (Cp p)) ∧
          Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M (Cp p))) ∧
          (∀ z : TensorProduct ℚ_[p] M (Cp p), ‖z‖ = tensorNorm (p := p) z) ∧
          (∀ x y : TensorProduct ℚ_[p] M (Cp p),
            dist x y = tensorNorm (p := p) (x - y)) ∧
          Isometry (fun m : M =>
            ((m ⊗ₜ[ℚ_[p]] (1 : Cp p) : TensorProduct ℚ_[p] M (Cp p)) :
              UniformSpace.Completion (TensorProduct ℚ_[p] M (Cp p)))))) := by
  sorry

end OMA.S_mo_463794
