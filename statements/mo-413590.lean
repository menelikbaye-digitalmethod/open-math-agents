import Mathlib.GroupTheory.DoubleCoset

/-!
# Why inherit the Tits systems structure by a B-adapted homomorphism?

Source: https://mathoverflow.net/questions/413590

The two conclusions are those of Bruhat–Tits I, §1.2.17. A surjective Weyl map
π : N →* W with kernel B ∩ N identifies W with the Weyl quotient. The
input includes the Bruhat decomposition (§1.2.7) and self-normalization of
B (§1.2.10), both standard consequences of the Tits system axioms in
§1.2.6. The output verifies those axioms for the inherited pair with the
same Weyl group and simple reflections.

The stabilizer of B is written as the normalizer of its image under
φ. This agrees with the stabilizer for the parabolic action since
φ.ker ≤ B and every conjugate of the image of B is the image of a
conjugate of B. The homomorphism ξ takes values in the automorphisms
of W preserving S setwise.
-/

namespace OMA.S_mo_413590

variable {G H W : Type*} [Group G] [Group H] [Group W]

/-- The double coset indexed by w under a Weyl map. -/
def bruhatCell (B : Subgroup G) {N : Subgroup G} (π : N →* W) (w : W) : Set G :=
  {x | ∃ n : N, π n = w ∧ x ∈ DoubleCoset.doubleCoset (n : G) B B}

/-- The Tits system axioms with an explicit identification of the Weyl quotient. -/
structure IsTitsSystem (B N : Subgroup G) (π : N →* W) (S : Set W) : Prop where
  generates : B ⊔ N = ⊤
  weyl_surjective : Function.Surjective π
  weyl_kernel : π.ker = B.comap N.subtype
  simple_generates : Subgroup.closure S = ⊤
  simple_order : ∀ s ∈ S, s ≠ 1 ∧ s * s = 1
  simple_mul : ∀ n : N, π n ∈ S → ∀ w x, x ∈ bruhatCell B π w →
    (n : G) * x ∈ bruhatCell B π w ∪ bruhatCell B π (π n * w)
  simple_conj : ∀ n : N, π n ∈ S → ∃ b ∈ B, (n : G) * b * (n : G)⁻¹ ∉ B

/-- The conjugacy equation required of a witness to B-adaptedness. -/
def conjugatesImage (B : Subgroup G) (φ : G →* H) (g : H) (h : G) : Prop :=
  MulAut.conj g '' (B.map φ : Set H) = MulAut.conj (φ h) '' (B.map φ : Set H)

/-- Surjectivity on the stabilizer, and inheritance of the BN-pair in the kernel. -/
theorem main :
    ∀ {G H W : Type*} [Group G] [Group H] [Group W]
      (B N : Subgroup G) (π : N →* W) (S : Set W),
    IsTitsSystem B N π S →
    (∀ x : G, ∃! w, x ∈ bruhatCell B π w) →
    Subgroup.normalizer (B : Set G) = B →
    ∀ (φ : G →* H) (ξ : H →* MulAut W),
    φ.ker ≤ B →
    (∀ g, ∃ h, conjugatesImage B φ g h) →
    (∀ g, (ξ g) '' S = S) →
    (∀ g h, conjugatesImage B φ g h → ∀ w,
      φ '' bruhatCell B π ((ξ g) w) =
        MulAut.conj ((φ h)⁻¹ * g) '' (φ '' bruhatCell B π w)) →
    let K := ξ.ker
    let stabilizer := Subgroup.normalizer (B.map φ : Set H)
    let Bhat := stabilizer.comap K.subtype
    let Nhat := (N.map φ).comap K.subtype
    stabilizer.map ξ = ξ.range ∧
      N.map φ ≤ K ∧
      ∃ πhat : Nhat →* W, IsTitsSystem Bhat Nhat πhat S ∧
        ∀ (n : N) (nhat : Nhat), ((nhat : K) : H) = φ n → πhat nhat = π n := by
  sorry

end OMA.S_mo_413590
