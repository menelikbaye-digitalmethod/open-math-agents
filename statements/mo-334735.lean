import Mathlib

/-!
# Relation between Proj(A[tI]) and Proj(A[tJ]) for ideals I and J of A with I^2 ⊂ J ⊂ I

Source: https://mathoverflow.net/questions/334735

Let `k` be a field, `A` a noetherian local `k`-algebra, and `I`, `J` ideals of `A` with
`I^2 < J < I`. Let `A[tI] = ⨁_{i ≥ 0} t^i I^i` and `A[tJ] = ⨁_{i ≥ 0} t^i J^i` be the Rees
algebras for `I` and `J`, graded by `t`-degree via `reesPiece I` and `reesPiece J`.

The question asks whether `Proj(A[tI]) ≅ Proj(A[tJ])` as `k`-schemes. The answer is negative:
in fact, `Proj(A[tI])` and `Proj(A[tJ])` need not even be isomorphic as schemes.
-/

namespace OMA.S_mo_334735

open Polynomial DirectSum

/-- The degree-`n` homogeneous piece of the Rees algebra `reesAlgebra I`, consisting of monomials
`a * t^n` with `a ∈ I ^ n`. -/
def reesPiece {A : Type*} [CommRing A] (I : Ideal A) (n : ℕ) :
    AddSubgroup (reesAlgebra I) where
  carrier := {f | ∀ i ≠ n, f.val.coeff i = 0}
  zero_mem' i _ := by simp
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  neg_mem' {a} ha i hi := by simp [ha i hi]

noncomputable instance {A : Type*} [CommRing A] (I : Ideal A) :
    SetLike.GradedMonoid (reesPiece I) where
  one_mem i hi := by
    change (1 : A[X]).coeff i = 0
    simp [Polynomial.coeff_one, hi]
  mul_mem {i j} {a b} ha hb k hk := by
    change (a.val * b.val).coeff k = 0
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := by simpa using hx
    by_cases h1 : x.1 = i
    · have h2 : x.2 ≠ j := fun h2 => hk (by omega)
      simp [hb x.2 h2]
    · simp [ha x.1 h1]

noncomputable instance {A : Type*} [CommRing A] (I : Ideal A) :
    DirectSum.Decomposition (reesPiece I) where
  decompose' f :=
    ∑ n ∈ f.val.support, DirectSum.of (fun i => ↥(reesPiece I i)) n
      ⟨⟨Polynomial.monomial n (f.val.coeff n),
          reesAlgebra.monomial_mem.mpr (f.2 n)⟩,
        fun i hi => by simp [Polynomial.coeff_monomial, hi.symm]⟩
  left_inv f := by
    apply Subtype.ext
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    push_cast
    exact f.val.as_sum_support.symm
  right_inv d := by
    classical
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    apply Subtype.ext
    ext i
    change ((∑ m ∈ ((DirectSum.coeAddMonoidHom (reesPiece I)) d).val.support,
        DirectSum.of (fun i => ↥(reesPiece I i)) m
          ⟨⟨Polynomial.monomial m (((DirectSum.coeAddMonoidHom (reesPiece I)) d).val.coeff m),
              reesAlgebra.monomial_mem.mpr (((DirectSum.coeAddMonoidHom (reesPiece I)) d).2 m)⟩,
            fun j hj => by simp [Polynomial.coeff_monomial, hj.symm]⟩) n).val.val.coeff i =
      (d n).val.val.coeff i
    rw [DFinsupp.finsetSum_apply]
    have hcoeff : ∀ m ∈ ((DirectSum.coeAddMonoidHom (reesPiece I)) d).val.support,
        m ≠ n → ((DirectSum.of (fun i => ↥(reesPiece I i)) m
          ⟨⟨Polynomial.monomial m (((DirectSum.coeAddMonoidHom (reesPiece I)) d).val.coeff m),
              reesAlgebra.monomial_mem.mpr (((DirectSum.coeAddMonoidHom (reesPiece I)) d).2 m)⟩,
            fun j hj => by simp [Polynomial.coeff_monomial, hj.symm]⟩) n) = 0 :=
      fun m _ hmn => DirectSum.of_eq_of_ne m n _ hmn.symm
    by_cases hn : n ∈ ((DirectSum.coeAddMonoidHom (reesPiece I)) d).val.support
    · rw [Finset.sum_eq_single n (fun m hm hmn => by simp [hcoeff m hm hmn]) (fun h => absurd hn h),
        DirectSum.of_eq_same]
      simp only [Polynomial.coeff_monomial]
      split_ifs with hni
      · subst hni
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        push_cast
        rw [Polynomial.finsetSum_coeff]
        by_cases hns : n ∈ d.support
        · rw [Finset.sum_eq_single n]
          · intro m _ hmn
            exact (d m).2 n (Ne.symm hmn)
          · intro h
            exact absurd hns h
        · have hdn : d n = 0 := DFinsupp.notMem_support_iff.mp hns
          simp only [hdn, ZeroMemClass.coe_zero, Polynomial.coeff_zero]
          exact Finset.sum_eq_zero fun m hm => (d m).2 n (fun h => hns (h ▸ hm))
      · exact ((d n).2 i (Ne.symm hni)).symm
    · rw [Finset.sum_eq_zero (fun m hm => by simp [hcoeff m hm (fun h => hn (h ▸ hm))])]
      simp only [ZeroMemClass.coe_zero, Polynomial.coeff_zero]
      have hdn : d n = 0 := by
        by_contra hne
        apply hn
        rw [Polynomial.mem_support_iff, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        push_cast
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
        · intro h
          apply hne
          ext j
          by_cases hjn : j = n
          · subst hjn; simpa using h
          · simp [(d n).2 j hjn]
        · intro m _ hmn
          exact (d m).2 n (Ne.symm hmn)
        · intro h
          exact absurd (DFinsupp.mem_support_iff.mpr hne) h
      simp [hdn]

noncomputable instance {A : Type*} [CommRing A] (I : Ideal A) :
    GradedRing (reesPiece I) where

theorem main :
    ¬ ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
        [IsNoetherianRing A] [IsLocalRing A] (I J : Ideal A),
        I ^ 2 < J → J < I →
        Nonempty (AlgebraicGeometry.Proj (reesPiece I) ≅ AlgebraicGeometry.Proj (reesPiece J)) := by
  sorry

end OMA.S_mo_334735
