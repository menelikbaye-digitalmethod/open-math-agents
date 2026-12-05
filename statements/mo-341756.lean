import Mathlib
/-!
# Characters and weights of Hilbert modular forms
Source: https://mathoverflow.net/questions/341756
Credit: @Aryan-Poonacha
We use the functor of points. An O-algebra is specified by its structure map,
and the chosen real embedding specifies the base change of its character.
-/
namespace OMA.S_mo_341756

open scoped TensorProduct
universe u v w

abbrev Pts (O : Type u) (R : Type v) [CommRing O] [CommRing R] :=
  (O ⊗[ℤ] R)ˣ

def overInt {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) : A →ₐ[ℤ] B :=
  { f with commutes' := fun z => map_intCast f z }

noncomputable def pushAlg (O : Type u) [CommRing O] {R : Type v} {S : Type w}
    [CommRing R] [CommRing S] (f : R →+* S) : O ⊗[ℤ] R →ₐ[ℤ] O ⊗[ℤ] S :=
  Algebra.TensorProduct.map (AlgHom.id ℤ O) (overInt f)

noncomputable def evalAlg {O : Type u} {R : Type v} [CommRing O] [CommRing R]
    (i : O →+* R) : O ⊗[ℤ] R →ₐ[ℤ] R :=
  Algebra.TensorProduct.lift (overInt i) (AlgHom.id ℤ R) (fun _ _ => mul_comm _ _)

theorem main : ∀ (F : Type u) [Field F] [NumberField F] [IsGalois ℚ F]
    (_ : ∀ (σ : F →+* ℂ) (x : F), (σ x).im = 0)
    (ι : F →ₐ[ℚ] ℝ) (k : (F →ₐ[ℚ] ℝ) → ℤ) (_ : ∃ σ τ, k σ ≠ k τ),
    let O := integralClosure ℤ F
    ∃ χ : (∀ (R : Type v) [CommRing R], (O →+* R) → Pts O R →* Rˣ),
      (∀ (R S : Type v) [CommRing R] [CommRing S] (i : O →+* R)
        (f : R →+* S) (x : Pts O R),
        χ S (f.comp i) (Units.map (pushAlg O f).toRingHom.toMonoidHom x) = Units.map f.toMonoidHom (χ R i x)) ∧
      (∀ (R : Type v) [CommRing R] (j : ℝ →+* R) (x : Pts O R),
        χ R ((j.comp ι.toRingHom).comp O.val.toRingHom) x =
          finprod (fun σ : F →ₐ[ℚ] ℝ =>
            (Units.map (evalAlg ((j.comp σ.toRingHom).comp O.val.toRingHom)).toRingHom.toMonoidHom x) ^ (k σ))) := by
  sorry
end OMA.S_mo_341756
