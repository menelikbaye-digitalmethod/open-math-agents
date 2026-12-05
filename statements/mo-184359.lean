import Mathlib
/-! # When is the proper transform equal to the total transform?
https://mathoverflow.net/questions/184359

Finite affine chart formulation for hyperplanes: on each standard blowup chart B the exceptional ideal is (e), with e regular. L evaluates the vector of hyperplane coefficients in a local trivialization; on a standard projective coordinate patch its image contains 1. Outside finitely many proper linear subspaces (thus on a dense open in dual projective space) extension of the hyperplane ideal equals its contraction from D(e) on all charts.
-/
namespace OMA.S_mo_184359
noncomputable def closureIdeal {B : Type*} [CommRing B] (e h : B) : Ideal B :=
  let f := algebraMap B (Localization.Away e)
  ((Ideal.span {h}).map f).comap f
 theorem main : ∀ {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Finite ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] [∀ i, IsNoetherianRing (B i)]
    (e : ∀ i, B i) (he : ∀ i, Function.Injective ((e i * ·) : B i → B i))
    (L : ∀ i, V →ₗ[k] B i) (hL : ∀ i, ∃ v, L i v = 1),
    ∃ bad : Set (Submodule k V), bad.Finite ∧ (∀ W ∈ bad, W ≠ ⊤) ∧
      ∀ v, (∀ W ∈ bad, v ∉ W) → ∀ i, Ideal.span {L i v} = closureIdeal (e i) (L i v) := by sorry
end OMA.S_mo_184359
