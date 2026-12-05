import Mathlib

/-!
# A monomial quasi-homomorphism preserves the commutation form

Wen Chang, Min Huang, and Jian-Rong Li, *Quasi-homomorphisms of quantum
cluster algebras*, Lemma 2.3.
https://arxiv.org/abs/2303.13030

The statement uses the induced map on the groups of units of the seed tori.
The source generators and target monomials obey the respective quantum
commutation rules. The image of each source generator has exponent the
corresponding column of R, and the formal parameter has distinct powers.
-/

namespace OMA.S_arxiv_2303_13030

open Matrix

theorem main : ∀ (m n : ℕ) {G H : Type*} [Group G] [Group H]
    (f : G →* H) (q : G) (q' : H)
    (x : Fin m → G) (Y : (Fin n → ℤ) → H)
    (Λ : Matrix (Fin m) (Fin m) ℤ) (Λ' : Matrix (Fin n) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin m) ℤ),
    f q = q' →
    Function.Injective (fun a : ℤ => q' ^ a) →
    (∀ i j, x i * x j = q ^ (Λ i j) * (x j * x i)) →
    (∀ a b, Y a * Y b = q' ^ (a ⬝ᵥ (Λ' *ᵥ b)) * (Y b * Y a)) →
    (∀ i, f (x i) = Y (fun k => R k i)) →
    Rᵀ * Λ' * R = Λ := by
  sorry

end OMA.S_arxiv_2303_13030
