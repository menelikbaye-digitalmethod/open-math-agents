import Mathlib

/-!
# Dimension of the intersection of a tensor orbit closure with a tensor subspace

Source: https://mathoverflow.net/questions/391091
Credit: @romechenko

Use bases of the ambient vector spaces adapted to the three subspaces.
Then their tensor product is the coordinate subspace supported on the
product of the three initial index segments. The orbit uses invertible
matrices in all three factors. Dimensions are Krull dimensions of affine
coordinate rings, and Zariski closed sets are polynomial zero loci.
-/

namespace OMA.S_mo_391091

abbrev TensorIndex (x y z : ℕ) := Fin x × Fin y × Fin z

abbrev Tensor (x y z : ℕ) := TensorIndex x y z → ℂ

def orbit {x y z : ℕ} (v : Tensor x y z) : Set (Tensor x y z) :=
  { w | ∃ (A : (Matrix (Fin x) (Fin x) ℂ)ˣ)
          (B : (Matrix (Fin y) (Fin y) ℂ)ˣ)
          (C : (Matrix (Fin z) (Fin z) ℂ)ˣ),
    ∀ i : TensorIndex x y z,
      w i = ∑ j : TensorIndex x y z,
        A.val i.1 j.1 * B.val i.2.1 j.2.1 * C.val i.2.2 j.2.2 * v j }

def tensorSubspace {x y z : ℕ} (a b c : ℕ) : Set (Tensor x y z) :=
  { w | ∀ i : TensorIndex x y z, a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val → w i = 0 }

theorem main :
    ∀ (x y z a b c ℓ : ℕ), a ≤ x → b ≤ y → c ≤ z →
      ∃ I : Ideal (MvPolynomial (TensorIndex x y z) ℂ),
        MvPolynomial.zeroLocus ℂ I =
          {v : Tensor x y z |
            ringKrullDim (MvPolynomial (TensorIndex x y z) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ
              (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (orbit v)) ∩
                tensorSubspace a b c)) ≤ ((ℓ : ℕ∞) : WithBot ℕ∞)} := by
  sorry

end OMA.S_mo_391091
