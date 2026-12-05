import Mathlib

/-! # Statistics about existence of rational points on a curve over `𝔽_q`
https://mathoverflow.net/questions/428995

We work on rational points: the point functor preserves the defining fiber product.
For monic separable odd degree the smooth model has the affine solutions and a single
point at infinity. Instantiate `J f` with the rational Jacobian group and `i f` with
`P ↦ [P-∞]`. The counting result needs no other properties of the Jacobian, so is
stated uniformly for any such groups and maps. The experiment is uniform in `f`,
then uniform in the translating point of `J f` (not uniform on the disjoint union).
-/
namespace OMA.S_mo_428995
open Polynomial
open scoped BigOperators

abbrev Family (F : Type) [Field F] (n : ℕ) :=
  {f : F[X] // f.Monic ∧ f.natDegree = n ∧ f.Separable}

noncomputable instance (F : Type) [Field F] [Fintype F] (n : ℕ) : Fintype (Family F n) := by
  classical
  let g (f : Family F n) : Fin (n+1) → F := fun k => f.val.coeff k
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    ext k
    by_cases hk : k < n+1
    · exact congrFun h ⟨k,hk⟩
    · rw [coeff_eq_zero_of_natDegree_lt (p := a.val) (by rw [a.property.2.1]; omega),
          coeff_eq_zero_of_natDegree_lt (p := b.val) (by rw [b.property.2.1]; omega)]
  exact Fintype.ofInjective g hg

abbrev Points {F : Type} [Field F] (f : F[X]) := Option {p : F × F // p.2 ^ 2 = f.eval p.1}

def doubles (G : Type) [AddCommGroup G] : AddSubgroup G :=
  (2 • AddMonoidHom.id G).range

open Classical in
noncomputable def misses {P G : Type} [Fintype G] [AddCommGroup G] (i : P → G) : ℚ :=
  ((Finset.univ.filter (fun t : G => ¬ ∃ (p : P) (d : G), i p = 2 • d + t)).card : ℚ) / Fintype.card G

open Classical in
noncomputable def classFraction {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G] (i : P → G) : ℚ :=
  ((Finset.univ.image (fun p => QuotientAddGroup.mk' (doubles G) (i p))).card : ℚ) /
    Fintype.card (G ⧸ doubles G)

open Classical in
theorem main : ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), Odd (Fintype.card F) → Odd n →
    ∀ [Nonempty (Family F n)] (J : Family F n → Type) [∀ f, AddCommGroup (J f)]
      [∀ f, Fintype (J f)] (i : ∀ f, Points f.val → J f), (∀ f, i f none = 0) →
      (∑ f, misses (i f)) / Fintype.card (Family F n) =
        1 - (∑ f, classFraction (i f)) / Fintype.card (Family F n) := by sorry

end OMA.S_mo_428995
