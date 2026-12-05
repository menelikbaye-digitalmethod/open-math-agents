import Mathlib

/-!
# mo-308881: the augmentation sequence of a free group algebra

Source: https://mathoverflow.net/questions/308881 (Localizations of group algebras of
free groups).

Let `G` be the free group on `x_1, …, x_n` and `ℚ[G]` its rational group algebra, with
augmentation `ε : ℚ[G] → ℚ` and `d(α) = α - ε(α)`, so `d(x_i) = x_i - 1`. The question states
that
`0 → ⊕_{i=1}^n ℚ[G]·dx_i → ℚ[G] → ℚ → 0`
is an exact sequence of `ℚ[G]`-modules, where the first map sends `Σ a_i dx_i` to
`Σ a_i d(x_i) = Σ a_i (x_i - 1)` and the second map is `ε`.

Translation choices:
* `ℚ[G]` is `MonoidAlgebra ℚ (FreeGroup (Fin n))`, for every `n`.
* The free module `⊕_{i=1}^n ℚ[G]·dx_i` is `Fin n → ℚ[G]` (coordinate `i` is the coefficient
  of `dx_i`), and the first map `dMap n` is the `ℚ[G]`-linear map `a ↦ Σ a_i (x_i - 1)`.
* `ε` is the `ℚ`-algebra map sending each group element to `1`. `ℚ` is a `ℚ[G]`-module via `ε`,
  so `ε` is automatically `ℚ[G]`-linear; exactness is a statement about the underlying maps.
* Exactness means: `dMap n` is injective, the image of `dMap n` is the kernel of `ε`, and `ε`
  is surjective.
-/

namespace OMA.S_mo_308881

/-- The rational group algebra of the free group on `n` generators. -/
abbrev QG (n : ℕ) : Type := MonoidAlgebra ℚ (FreeGroup (Fin n))

/-- The augmentation `ε : ℚ[G] → ℚ`, sending every group element to `1`. -/
noncomputable def aug (n : ℕ) : QG n →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (FreeGroup (Fin n)) 1

/-- The map `⊕_i ℚ[G]·dx_i → ℚ[G]`, `Σ a_i dx_i ↦ Σ a_i (x_i - 1)`. -/
noncomputable def dMap (n : ℕ) : (Fin n → QG n) →ₗ[QG n] QG n :=
  Fintype.linearCombination (QG n)
    (fun i => MonoidAlgebra.of ℚ (FreeGroup (Fin n)) (FreeGroup.of i) - 1)

/-- The sequence `0 → ⊕_i ℚ[G]·dx_i → ℚ[G] → ℚ → 0` is exact. -/
theorem main : ∀ n : ℕ,
    Function.Injective (dMap n) ∧ Function.Exact (dMap n) (aug n) ∧
      Function.Surjective (aug n) := by
  sorry

end OMA.S_mo_308881
