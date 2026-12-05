import Mathlib

/-!
# Are Milnor K-groups affine algebraic groups?

Source: https://mathoverflow.net/questions/376523
Credit: @futurum-dev

For a field k and its finite extensions K, is the functor K ↦ Kₙᴹ(K) represented
by a commutative Hopf algebra over k? The question concerns degrees n ≥ 2.
The Milnor group is the free abelian group on symbols modulo multilinearity
in each multiplicative argument and the Steinberg relations.

`main` states the negative answer in every such degree: one cannot find a
representing Hopf algebra for every base field. Naturality of the bijections
is expressed on arbitrary free abelian combinations before passing to the quotient.
-/

namespace OMA.S_mo_376523

abbrev Words (n : ℕ) (K : Type) [Field K] := FreeAbelianGroup (Fin n → Kˣ)

inductive Relation (n : ℕ) (K : Type) [Field K] : Words n K → Prop where
  | multilinear (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    Relation n K (FreeAbelianGroup.of (Function.update v i (a * b))
      - FreeAbelianGroup.of (Function.update v i a) - FreeAbelianGroup.of (Function.update v i b))
  | steinberg (v : Fin n → Kˣ) (i j : Fin n) (h : i ≠ j)
      (hs : (v i : K) + (v j : K) = 1) : Relation n K (FreeAbelianGroup.of v)

def relations (n : ℕ) (K : Type) [Field K] := AddSubgroup.closure (Relation n K)

abbrev Milnor (n : ℕ) (K : Type) [Field K] := Words n K ⧸ relations n K

abbrev classOf {n : ℕ} {K : Type} [Field K] := QuotientAddGroup.mk' (relations n K)

def Represents (n : ℕ) (k : Type) [Field k] (A : Type*) [CommRing A] [Algebra k A] : Prop :=
  ∃ e : ∀ (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K],
      Milnor n K ≃ (A →ₐ[k] K),
    ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L]
      [FiniteDimensional k K] [FiniteDimensional k L] (f : K →ₐ[k] L) (x : Words n K),
      e L (classOf (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x)) =
        f.comp (e K (classOf x))

theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ ∀ (k : Type) [Field k], ∃ (A : Type*) (_ : CommRing A) (_ : HopfAlgebra k A),
      Represents n k A := by
  sorry

end OMA.S_mo_376523
