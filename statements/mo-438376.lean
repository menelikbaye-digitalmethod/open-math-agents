import Mathlib

/-!
# Detecting isomorphisms of adically completed pro-modules

Source: https://mathoverflow.net/questions/438376
Credit: @romechenko

Use the inverse system of quotients by powers of the ideal, with
localization applied at each level. A map is a pro-isomorphism when
its levelwise kernel and cokernel both become zero as pro-objects.
For finite modules over a Noetherian ring, Artin–Rees gives exactness
of adic pro-completion. Applying Lemma 2.3 of Adams, Haeberly,
Jackowski, and May to the kernel and cokernel gives the criterion.
-/

namespace OMA.S_mo_438376

open CategoryTheory

abbrev Truncation {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) (M : ModuleCat R) :=
  M ⧸ ((I ^ n) • (⊤ : Submodule R M))

def truncationMap {R : Type} [CommRing R] (I : Ideal R) {m n : ℕ} (h : n ≤ m)
    {M N : ModuleCat R} (f : M ⟶ N) : Truncation I m M →ₗ[R] Truncation I n N :=
  Submodule.mapQ _ _ f.hom
    ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (I := I) h)).trans
      (Submodule.smul_top_le_comap_smul_top (I ^ n) f.hom))

noncomputable def localizedMap {R : Type} [CommRing R]
    (I : Ideal R) (S : Submonoid R) {m n : ℕ} (h : n ≤ m)
    {M N : ModuleCat R} (f : M ⟶ N) :
    LocalizedModule S (Truncation I m M) →ₗ[R] LocalizedModule S (Truncation I n N) :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S _) (LocalizedModule.mkLinearMap S _)
    (truncationMap I h f)

def IsProIsoAfter {R : Type} [CommRing R] {J : Type} [Category J]
    {M N : J ⥤ ModuleCat R} (f : M ⟶ N) (I : Ideal R) (S : Submonoid R) : Prop :=
  ∀ (j : J) (n : ℕ),
    ∃ (i : J) (u : i ⟶ j) (m : ℕ) (h : n ≤ m),
      (∀ x, localizedMap I S (le_refl m) (f.app i) x = 0 →
        localizedMap I S h (M.map u) x = 0) ∧
      (∀ y, ∃ x, localizedMap I S (le_refl n) (f.app j) x =
        localizedMap I S h (N.map u) y)

theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (S : Submonoid R)
      (J : Type) [SmallCategory J] [IsCofiltered J]
      (M N : J ⥤ ModuleCat R) (f : M ⟶ N),
      (∀ j, Module.Finite R (M.obj j) ∧ Module.Finite R (N.obj j)) →
      (∀ (P : Ideal R) [P.IsPrime], I ≤ P → Disjoint (P : Set R) (S : Set R) →
        IsProIsoAfter f P P.primeCompl) →
      IsProIsoAfter f I S := by
  sorry

end OMA.S_mo_438376
