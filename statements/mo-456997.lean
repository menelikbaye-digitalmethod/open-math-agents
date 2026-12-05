import Mathlib

/-!
# Euler class of extension of free nilpotent groups

Source: https://mathoverflow.net/questions/456997 (Arthur, 23 October 2023)
Credit: @sobrien032

Question (MathOverflow 456997).

> How can I see that the Euler class of this extension is the identity element in
> $$H^2(N_k;\mathcal{L}_{k+1}) = \text{Hom}(H_2(N_k);\mathcal{L}_{k+1}) = \text{Hom}(\mathcal{L}_{k+1},\mathcal{L}_{k+1}),$$
> where the first equality follows from universal coefficients?

`main` states the affirmative answer for every `n ≥ 2` and `k ≥ 1`, with the Hopf
and universal-coefficient identifications specified on representatives.

* `F (Fin n)` is the free group on `n` generators. Mathlib indexes the lower central
  series from zero, so `relators n k` is `γ_{k+1}(F_n)`. For this subgroup `R`,
  `G` is `N_k = F_n/R` and `E` is `N_{k+1} = F_n/[R,F_n]`. The kernel `K R`
  of the quotient map realizes `R/[R,F_n] = 𝓛_{k+1}`. Its inclusion into `E` is
  the subtype inclusion. `extension` is this short exact sequence.
  `relatorClass` sends a relator to its image in that kernel.
* Homology has trivial integral coefficients. The kernel is written additively in
  homological formulas, with trivial action by the quotient. Linear maps over `ℤ`
  are the homomorphisms of abelian groups.
* The Euler class uses the positive factor-set convention. For a normalized
  set-theoretic section `s`, a factor is `s(g) * s(h) * s(g*h)⁻¹` in the central
  kernel. The theorem uses the cohomology class of the cocycle `c` given by these
  factors, with a section chosen in the free group and projected to `E`.
* `Bar` is the quotient of integral bar 2-chains by the 2-boundaries. A pair has
  normalized class `[g|h] - [1|1]` in this quotient. The inverse Hopf map sends a
  relator to its bar cycle class. To specify it, lift the free generators to the
  group of pairs `(b, g)` with multiplication
  `(b,g)(b',h) = (b+b'+[g|h]-[1|1], gh)`, giving each generator first coordinate
  zero. `LiftCoordinates` gives the first coordinate of the lift of a word.
  For a relator its first coordinate is represented by a 2-cycle `z`, and the
  Hopf map sends the homology class of `z` to the relator's class. This fixes the
  positive sign, sending the bar cycle `[g|h]-[h|g]` to the commutator of the lifts
  when `g` and `h` commute.
* The universal-coefficient map is evaluation of an integral bar cocycle on an
  integral bar cycle, using linear extension from pairs. The conclusion composes
  this evaluation of the extension class with the inverse Hopf map and equates
  the resulting endomorphism to the identity.

The request for an explanation and the historical attribution are prose context.
-/

namespace OMA.S_mo_456997

open Finsupp

abbrev F (X : Type) := FreeGroup X
abbrev G (X : Type) (R : Subgroup (F X)) [R.Normal] := F X ⧸ R
abbrev E (X : Type) (R : Subgroup (F X)) [R.Normal] :=
  F X ⧸ ⁅R, (⊤ : Subgroup (F X))⁆

def step {X : Type} (R : Subgroup (F X)) [R.Normal] : E X R →* G X R :=
  QuotientGroup.lift ⁅R, (⊤ : Subgroup (F X))⁆ (QuotientGroup.mk' R) (by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.commutator_le_left (H₁ := R) (H₂ := (⊤ : Subgroup (F X))))

abbrev K {X : Type} (R : Subgroup (F X)) [R.Normal] := (step R).ker

def extension {X : Type} (R : Subgroup (F X)) [R.Normal] :
    GroupExtension (K R) (E X R) (G X R) where
  inl := (K R).subtype
  rightHom := step R
  inl_injective := (K R).subtype_injective
  range_inl_eq_ker_rightHom := (K R).range_subtype
  rightHom_surjective := by
    intro g
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective R g
    exact ⟨QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w, hw⟩

def kernelCommute {X : Type} (R : Subgroup (F X)) [R.Normal] (t : K R) (e : E X R) :
    Commute (t : E X R) e := by
  obtain ⟨r, hr⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆ (t : E X R)
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆ e
  have hrR : r ∈ R := by
    apply (QuotientGroup.eq_one_iff r).mp
    change step R (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ r) = 1
    rw [hr]
    exact t.2
  rw [← hr, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.commutator_mem_commutator hrR (Subgroup.mem_top s))

abbrev kernelCommGroup {X : Type} (R : Subgroup (F X)) [R.Normal] : CommGroup (K R) :=
  { (inferInstance : Group (K R)) with
    mul_comm := fun a b => Subtype.ext (kernelCommute R a b).eq }

abbrev KA {X : Type} (R : Subgroup (F X)) [R.Normal] := Additive (K R)

abbrev kernelAddCommGroup {X : Type} (R : Subgroup (F X)) [R.Normal] : AddCommGroup (KA R) :=
  letI := kernelCommGroup R
  inferInstance

open Classical in
noncomputable def sectionF {X : Type} (R : Subgroup (F X)) [R.Normal] : G X R → F X :=
  fun g => if g = 1 then 1 else Function.surjInv (QuotientGroup.mk'_surjective R) g

noncomputable def sectionE {X : Type} (R : Subgroup (F X)) [R.Normal] :
    (extension R).Section where
  toFun g := QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ (sectionF R g)
  rightInverse_rightHom := by
    classical
    intro g
    change QuotientGroup.mk' R (sectionF R g) = g
    by_cases h : g = 1
    · simp [sectionF, h]
    · rw [sectionF, if_neg h]
      exact Function.rightInverse_surjInv (QuotientGroup.mk'_surjective R) g

noncomputable def sectionFactor {X : Type} (R : Subgroup (F X)) [R.Normal]
    (g h : G X R) : KA R :=
  Additive.ofMul ⟨sectionE R g * sectionE R h * (sectionE R (g * h))⁻¹, by
    have hs (x : G X R) : step R (sectionE R x) = x := (sectionE R).rightInverse_rightHom x
    change step R (_ * _ * _⁻¹) = 1
    simp [map_mul, map_inv, hs]⟩

abbrev trivialZ (Q : Type) [Group Q] := Rep.trivial ℤ Q ℤ
abbrev C1 (Q : Type) := Q →₀ ℤ
abbrev C2 (Q : Type) := Q × Q →₀ ℤ

noncomputable abbrev d {Q : Type} [Group Q] : C2 Q →ₗ[ℤ] C1 Q :=
  (groupHomology.d₂₁ (trivialZ Q)).hom

noncomputable abbrev B {Q : Type} [Group Q] := groupHomology.boundaries₂ (trivialZ Q)

abbrev Bar (Q : Type) [Group Q] := C2 Q ⧸ @B Q _

noncomputable abbrev barClass (Q : Type) [Group Q] : C2 Q →ₗ[ℤ] Bar Q :=
  (B (Q := Q)).mkQ

noncomputable def pairClass {Q : Type} [Group Q] (g h : Q) : Bar Q :=
  barClass Q (single (g, h) 1)

noncomputable abbrev cycles (Q : Type) [Group Q] := groupHomology.cycles₂ (trivialZ Q)
noncomputable abbrev H (Q : Type) [Group Q] := groupHomology.H2 (trivialZ Q)


def relatorClass {X : Type} (R : Subgroup (F X)) [R.Normal] (r : R) : KA R :=
  Additive.ofMul ⟨QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ r,
    (QuotientGroup.eq_one_iff (r : F X)).mpr r.property⟩

abbrev relators (n k : ℕ) : Subgroup (F (Fin n)) :=
  (⊤ : Subgroup (F (Fin n))).lowerCentralSeries k

noncomputable abbrev homologyClass {Q : Type} [Group Q] :=
  (groupHomology.H2π (trivialZ Q)).hom

noncomputable abbrev coeff {X : Type} (R : Subgroup (F X)) [R.Normal] :
    Rep ℤ (G X R) :=
  letI := kernelAddCommGroup R
  Rep.trivial ℤ (G X R) (KA R)

structure LiftCoordinates {X : Type} (R : Subgroup (F X)) [R.Normal] where
  value : F X → Bar (G X R)
  onGenerators : ∀ x : X, value (FreeGroup.of x) = 0
  onProduct : ∀ x y : F X, value (x * y) = value x + value y +
    (pairClass (QuotientGroup.mk' R x) (QuotientGroup.mk' R y) - pairClass 1 1)

theorem main : ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
    let R := relators n k
    letI := kernelAddCommGroup R
    ∃ (a : LiftCoordinates R)
      (c : groupCohomology.cocycles₂ (coeff R))
      (hopf : H (G (Fin n) R) ≃ₗ[ℤ] KA R)
      (uct : groupCohomology.H2 (coeff R) ≃ₗ[ℤ] (H (G (Fin n) R) →ₗ[ℤ] KA R)),
      (∀ g h, c.val (g, h) = sectionFactor R g h) ∧
      (∀ r : R, ∃ z : cycles (G (Fin n) R),
        barClass _ z.val = a.value r ∧ hopf (homologyClass z) = relatorClass R r) ∧
      (∀ (b : groupCohomology.cocycles₂ (coeff R)) (z : cycles (G (Fin n) R)),
        uct (groupCohomology.H2π (coeff R) b) (homologyClass z) =
          Finsupp.lift (KA R) ℤ _ b.val z.val) ∧
      (uct (groupCohomology.H2π (coeff R) c)).comp hopf.symm.toLinearMap = LinearMap.id := by
  sorry

end OMA.S_mo_456997
