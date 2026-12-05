import Mathlib

/-!
Source: https://mathoverflow.net/questions/194894
Credit: @joaonevess

Let G be a finite abelian p-group (where p is a prime). Suppose there exists
a symmetric bilinear map δ : G × G → ℚ/ℤ such that the induced map
g ↦ ⟨g, ·⟩ is an isomorphism from G to Hom(G, ℚ/ℤ).

Then, is it true that G can be written as ℤₚⁿ / im(A) for some symmetric
matrix A : ℤₚⁿ → ℤₚⁿ for some positive integer n?
The edited question specifies that the isomorphism has to respect the
evident bilinear forms on both sides.

The p-group condition says each element is annihilated by some power of p.
The curried additive homomorphism δ is the bilinear pairing, and its
bijectivity says it induces an isomorphism with the additive character
group. AddCircle (1 : ℚ) is ℚ/ℤ. A nonempty finite index type gives a
positive matrix size. The matrix cokernel is the additive quotient of
ℤₚⁿ by the range of matrix-vector multiplication.

Following https://arxiv.org/pdf/1402.5129v1, cited in the question, the cokernel pairing is
xᵀ A⁻¹ y modulo ℤₚ, using the inverse over ℚₚ. The pairing equality
is stated on representatives. The rational quotient maps to ℚₚ/ℤₚ
by rational inclusion, which identifies its p-primary torsion with
ℚₚ/ℤₚ.

The posted answer gives the odd-prime case. The proof here also treats
p = 2 by scaling the rows of a symmetric rational lift of δ by the
orders of the cyclic factors and using perfectness modulo p.
-/

namespace OMA.S_mo_194894

open Matrix
open scoped Matrix

abbrev RationalCircle := AddCircle (1 : ℚ)

noncomputable def padicIntegers (p : ℕ) [Fact p.Prime] : AddSubgroup ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom.range

noncomputable def padicClass (p : ℕ) [Fact p.Prime] : ℚ_[p] →+ (ℚ_[p] ⧸ padicIntegers p) :=
  QuotientAddGroup.mk' (padicIntegers p)

noncomputable def rationalToPadic (p : ℕ) [Fact p.Prime] :
    RationalCircle →+ (ℚ_[p] ⧸ padicIntegers p) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((padicClass p).comp (algebraMap ℚ ℚ_[p]).toAddMonoidHom)
    (by
      rintro r ⟨m, rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨(m : ℤ_[p]), by simp⟩)

noncomputable def matrixImage {ι : Type} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (A : Matrix ι ι ℤ_[p]) : AddSubgroup (ι → ℤ_[p]) :=
  (LinearMap.range A.mulVecLin).toAddSubgroup

noncomputable def linkingValue {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (A : Matrix ι ι ℤ_[p]) (x y : ι → ℤ_[p]) :
    ℚ_[p] ⧸ padicIntegers p :=
  padicClass p
    ((fun i => algebraMap ℤ_[p] ℚ_[p] (x i)) ⬝ᵥ
      ((A.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹ *ᵥ (fun i => algebraMap ℤ_[p] ℚ_[p] (y i))))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Finite G],
      (∀ g : G, ∃ k : ℕ, p ^ k • g = 0) →
      ∀ δ : G →+ (G →+ RationalCircle),
        (∀ g h, δ g h = δ h g) → Function.Bijective δ →
        ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty ι ∧
          ∃ A : Matrix ι ι ℤ_[p], A.IsSymm ∧ (A.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 ∧
            ∃ e : ((ι → ℤ_[p]) ⧸ matrixImage p A) ≃+ G,
              ∀ x y : ι → ℤ_[p],
                linkingValue p A x y = rationalToPadic p (δ (e x) (e y)) := by
  sorry

end OMA.S_mo_194894
