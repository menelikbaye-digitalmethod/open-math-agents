import Mathlib

/-!
# MathOverflow 448220

Source: https://mathoverflow.net/questions/448220

Let `G` be a finite group and `k` a field of characteristic `p`. The
trivial `kG`-module admits a projective resolution of polynomial growth,
in the sense that the degree-`n` term has `k`-dimension at most
`C n^{r-1}`, where `r` is the `p`-rank of `G`. The bar resolution is
strictly coassociative but of exponential growth, while the minimal
resolution usually does not support a strictly coassociative
comultiplication. The question is whether there exists a projective
resolution of the trivial module of this polynomial growth that
supports a strictly coassociative comultiplication lifting the
canonical map `k → k ⊗ k`.
-/

open CategoryTheory MonoidalCategory HomologicalComplex

/-- The `p`-rank of a finite group: the maximal rank of an elementary
abelian `p`-subgroup. -/
noncomputable def pRank (p : ℕ) (G : Type) [Group G] : ℕ :=
  sSup { n : ℕ | ∃ (H : Subgroup G),
    IsPGroup p H ∧ IsMulCommutative H ∧ (∀ h : H, h ^ p = 1) ∧
      n ≤ Nat.log p (Nat.card H) }

/-- The degree-zero augmentation `P₀ ⟶ k` of a projective resolution of
the trivial representation. -/
noncomputable def augMap {k G : Type} [Field k] [Group G]
    (P : ProjectiveResolution (𝟙_ (Rep k G))) :
    P.complex.X 0 ⟶ 𝟙_ (Rep k G) :=
  P.π.f 0 ≫ eqToHom (ChainComplex.single₀_obj_zero _)

namespace OMA.S_mo_448220

theorem main :
    ∀ (G k : Type) [Group G] [Finite G] [Field k] (p : ℕ) [Fact p.Prime]
      [CharP k p],
      ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
        (Δ : P.complex ⟶ P.complex ⊗ P.complex),
        (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
          (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
            (Module.finrank k (P.complex.X n) : ℝ) ≤
              C * (n : ℝ) ^ ((pRank p G : ℝ) - 1)) ∧
            Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
                Δ ≫ P.complex ◁ Δ ∧
              ∀ (_ : IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)),
                (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
                    MonoidalCategory.tensorHom (augMap P) (augMap P) =
                  augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  sorry

end OMA.S_mo_448220
