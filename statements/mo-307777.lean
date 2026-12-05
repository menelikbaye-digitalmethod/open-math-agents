import Mathlib

/-!
# Symmetric power contained in tensor power?

Source: https://mathoverflow.net/questions/307777
Credit: @xor2k

The question (MathOverflow 307777) reads:
  Can S^n(V) also be viewed as a submodule of T(V)?
  This is clearly true if n! is invertible in R, by mapping a_1...a_n to the symmetrized tensor
  1/n! sum a_{pi(1)} (x) ... (x) a_{pi(n)}. However, I'm interested in a universal construction,
  valid over all rings.
  [...] I ask for something weaker, namely just an injective module map that is natural in V.

What is stated: for every commutative ring `R` and every `n`, there is a family of injective
`R`-linear maps `φ V : Sym^n V → T(V)` into the tensor algebra, one for every `R`-module `V` (in
`Type`), natural in `V`. The page had no answers in the public data dump of April 2024 (later
answers and edits were not seen).

Reading choices:
* `S^n(V)` is Mathlib's `SymmetricPower R (Fin n) V` (the quotient of the `n`-th tensor power by
  permutations of the factors) and `T(V)` is Mathlib's `TensorAlgebra R V`.
* The ring is chosen first and the family may depend on it and on `n` (the weakest reading of a
  construction valid over all rings).
* Natural in `V`: for every linear map `f : V → W` the square with `Sym^n f` and `T(f)` commutes,
  where `T(f)` is the algebra map `TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f)` (Mathlib has
  no separate name for it). It is stated on the pure symmetric tensors `⨂ₛ i, v i`, which span
  `Sym^n V`, so this is the same as naturality.
-/

namespace OMA.S_mo_307777

/-- For every commutative ring `R` and every `n` there is an injective `R`-linear map
`Sym^n V → T(V)`, natural in the `R`-module `V`. -/
theorem main : ∀ (R : Type) [CommRing R] (n : ℕ),
    ∃ φ : ∀ (V : Type) [AddCommGroup V] [Module R V],
        SymmetricPower R (Fin n) V →ₗ[R] TensorAlgebra R V,
      (∀ (V : Type) [AddCommGroup V] [Module R V], Function.Injective (φ V)) ∧
      ∀ (V W : Type) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
        (f : V →ₗ[R] W) (v : Fin n → V),
        φ W (SymmetricPower.tprod R (fun i => f (v i))) =
          TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f) (φ V (SymmetricPower.tprod R v)) := by
  sorry

end OMA.S_mo_307777
