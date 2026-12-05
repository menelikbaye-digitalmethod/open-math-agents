import Mathlib

/-! # Explicit generators for filtrations in Klyachko's classification of toric vector bundles
https://mathoverflow.net/questions/495205

Work on an arbitrary cone. `R` indexes its rays, `v` their primitive generators in the lattice, and `u` the finitely many local characters. `A` is a compatible weight-space splitting. From any bases of its summands the stated threshold rule extracts a basis (independence and spanning, in the ambient fiber) at every filtration level. -/
namespace OMA.S_mo_495205

theorem main : ∀ {K E R W : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Finite R] [Finite W] [DecidableEq W] {n : ℕ}
    (v : R → (Fin n → ℤ)) (u : W → (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (F : R → ℤ → Submodule K E) (A : W → Submodule K E)
    (split : DirectSum.IsInternal A)
    (compat : ∀ r i, F r i = ⨆ w : {w : W // i ≤ u w (v r)}, A w.val)
    {J : W → Type*} (b : ∀ w, Module.Basis (J w) K (A w))
    (r : R) (i : ℤ),
    let g := fun p : {p : Sigma J // i ≤ u p.1 (v r)} =>
      ((b p.val.1 p.val.2 : A p.val.1) : E)
    LinearIndependent K g ∧ Submodule.span K (Set.range g) = F r i := by sorry

end OMA.S_mo_495205
