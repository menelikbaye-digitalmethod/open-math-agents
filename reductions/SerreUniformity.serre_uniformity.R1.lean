import FormalConjectures.Paper.SerreUniformity

-- Reduction SerreUniformity.serre_uniformity.R1 of Serre's uniformity question over Q
-- Credit: @leonidasbuechler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Serre's uniformity over `ℚ` = maximal-subgroup classification + Mazur + Bilu–Parent–Rebolledo
#   + the non-split Cartan case

This is the standard way the problem is described in the literature (Serre 1972, §2 and §8;
Zywina, *On the possible images of the mod ℓ representations associated to elliptic curves over ℚ*,
arXiv:1508.07660, §1; Lemos 2017, introduction): for a non-CM `E/ℚ` and a prime `p > 37`, a
non-surjective mod-`p` image lies in a maximal subgroup of `GL₂(𝔽_p)`, every type of maximal
subgroup except the normaliser of a non-split Cartan subgroup has been ruled out, and the
non-split Cartan case is the open core.

All conditions are stated without a basis, on the `p`-torsion `E[p] ⊆ E(ℚ̄)` and the action of
`Gal(ℚ̄/ℚ)` by `WeierstrassCurve.Affine.Point.map`:

* *Borel*: a Galois-stable subgroup of `E[p]` of order `p` (a rational `p`-isogeny).
* *normaliser of a split Cartan*: two distinct subgroups of order `p` of `E[p]` that every Galois
  element fixes or swaps.
* *normaliser of a non-split Cartan*: an additive endomorphism `φ` preserving `E[p]` with
  `φ² = n` on `E[p]` for a non-square `n mod p` (so `𝔽_p[φ] ≅ 𝔽_{p²}` and `C = 𝔽_p[φ]ˣ`), such
  that every Galois element commutes or anticommutes with `φ` on `E[p]` (anticommuting = acting
  on `𝔽_p[φ]` by Frobenius, since `φ^p = -φ`). Any endomorphism of `E[p]` extends to `E(ℚ̄)`
  because `E(ℚ̄)` is divisible, so quantifying over endomorphisms of `E(ℚ̄)` loses nothing.

* `H1` (**classical**): Dickson's classification of subgroups of `GL₂(𝔽_p)` applied to the image,
  with `det = ` the mod-`p` cyclotomic character (Weil pairing, surjective over `ℚ`) and Serre's
  exclusion of exceptional (projectively `A₄`, `S₄`, `A₅`) images for `p > 13` [Serre 1972,
  §2.4–2.6 and Lemme 18]: the image is all of `Aut(E[p])`, or Borel, or in the normaliser of a split
  Cartan, or in the normaliser of a non-split Cartan.
* `H2` (**Mazur 1978**, Invent. Math. 44, 129–162): no non-CM `E/ℚ` has a rational `p`-isogeny for
  a prime `p > 37` (the only such degrees `43, 67, 163` occur for CM `j`-invariants).
* `H3` (**Bilu–Parent–Rebolledo 2013**, Ann. Inst. Fourier 63, 957–984): for non-CM `E/ℚ` and
  `p ≥ 17` the image is not contained in the normaliser of a split Cartan.
* `H4` (**open core**): for non-CM `E/ℚ` and `p > 37` the image is not contained in the normaliser
  of a non-split Cartan.

`main` takes `C = 37` and eliminates the three non-surjective alternatives of `H1`.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1

open scoped Classical

/-- Dickson's classification + Weil pairing + Serre's bound on exceptional images: for `p > 37`
the mod-`p` image is surjective, Borel, in a split Cartan normaliser or in a non-split Cartan
normaliser. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      SerreUniformity.HasFullTorsionAction E p ∨
      (∃ L : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L = p ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) ≤ L) ∨
      (∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ≠ L₂ ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∨
      (∃ φ : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point →+
          (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point, ∃ n : ℤ,
        ¬ IsSquare (n : ZMod p) ∧
        (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
          φ P ∈ AddSubgroup.torsionBy _ (p : ℤ) ∧
          φ (φ P) = n • P) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
            WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (φ P) =
              φ (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P)) ∨
          (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
            WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (φ P) =
              -φ (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P)))

/-- Mazur (1978): a non-CM elliptic curve over `ℚ` has no rational `p`-isogeny for a prime
`p > 37`, i.e. `E[p]` has no Galois-stable subgroup of order `p`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L = p ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) ≤ L

/-- Bilu–Parent–Rebolledo (2013): for a non-CM elliptic curve over `ℚ` and a prime `p > 37`,
the mod-`p` image is not contained in the normaliser of a split Cartan subgroup. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ≠ L₂ ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)

/-- Open core (the non-split Cartan case of Serre's question): for a non-CM elliptic curve over
`ℚ` and a prime `p > 37`, the mod-`p` image is not contained in the normaliser of a non-split
Cartan subgroup. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ φ : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point →+
          (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point, ∃ n : ℤ,
        ¬ IsSquare (n : ZMod p) ∧
        (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
          φ P ∈ AddSubgroup.torsionBy _ (p : ℤ) ∧
          φ (φ P) = n • P) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
            WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (φ P) =
              φ (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P)) ∨
          (∀ P ∈ AddSubgroup.torsionBy _ (p : ℤ),
            WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (φ P) =
              -φ (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P))

theorem main : H1 → H2 → H3 → H4 → type_of% @SerreUniformity.serre_uniformity := by
  intro h1 h2 h3 h4
  refine ⟨37, fun E _ hj p hp hp37 => ?_⟩
  rcases h1 E hj p hp hp37 with hfull | hB | hS | hN
  · exact hfull
  · exact absurd hB (h2 E hj p hp hp37)
  · exact absurd hS (h3 E hj p hp hp37)
  · exact absurd hN (h4 E hj p hp hp37)

end OMA.R_SerreUniformity_serre_uniformity_R1
