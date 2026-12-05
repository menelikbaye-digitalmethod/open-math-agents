import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Data.Nat.Factorization.Basic

/-! Count the cocycles on finite Galois quotients. The arithmetic inputs concern
geometric torsion, good reduction away from finitely many primes, and the local
different bound. Hermite's finiteness theorem does the global counting. -/

open ContinuousCohomology CategoryTheory

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1

/-- Finiteness of the geometric division points. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {P : E.galoisRepresentation // p • P = 0}

/-- Each qualifying cocycle factors on both arguments through an extension of
bounded degree unramified away from a fixed set of primes. The bounds are uniform
in the cocycle, but the extension may depend on it. The affine action on the
geometric division points gives the degree bound; local Kummer images at good
primes away from p give the unramified condition. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {P : E.galoisRepresentation // p • P = 0} →
    ∃ (S : Finset ℕ) (d : ℕ), ∀ z : cocycles E.galoisRepresentation 1,
      p • z = 0 → π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
      ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        letI : NumberField F := @NumberField.mk _ _ inferInstance F.finiteDimensional
        letI : Normal ℚ F := F.isGalois.to_normal
        Module.finrank ℚ F ≤ d ∧ (NumberField.discr F).natAbs.primeFactors ⊆ S ∧
        ∃ f : (F ≃ₐ[ℚ] F) → (F ≃ₐ[ℚ] F) → {P : E.galoisRepresentation // p • P = 0},
          ∀ s t : Field.absoluteGaloisGroup ℚ,
            ((TopRep.homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 s t =
            (f (s.restrictNormal (F : Type)) (t.restrictNormal (F : Type))).1

/-- The local different bound gives a uniform bound for the discriminant exponent
at a fixed prime when the global degree is bounded. No elliptic curve is involved. -/
def H3 : Prop :=
  ∀ (d q : ℕ), q.Prime → ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d → (NumberField.discr K).natAbs.factorization q ≤ C

lemma discr_bound (h : H3) (S : Finset ℕ) (d : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
      (NumberField.discr K).natAbs.primeFactors ⊆ S → |NumberField.discr K| ≤ (B : ℤ) := by
  classical
  have hb (q : ℕ) : ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d → q.Prime → (NumberField.discr K).natAbs.factorization q ≤ C := by
    by_cases hq : q.Prime
    · obtain ⟨C, hc⟩ := h d q hq
      exact ⟨C, fun K _ _ hd _ ↦ hc K hd⟩
    · exact ⟨0, fun _ _ _ _ hq' ↦ (hq hq').elim⟩
  choose C hC using hb
  refine ⟨∏ q ∈ S.filter Nat.Prime, q ^ C q, fun K _ _ hd hs ↦ ?_⟩
  let m := (NumberField.discr K).natAbs
  have hm : m ≠ 0 := by simpa [m] using NumberField.discr_ne_zero K
  have hS : m.primeFactors ⊆ S.filter Nat.Prime := fun q hq ↦
    Finset.mem_filter.mpr ⟨hs hq, Nat.prime_of_mem_primeFactors hq⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show m ≤ ∏ q ∈ S.filter Nat.Prime, q ^ C q from
    calc
      m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := Nat.prod_primeFactors_pow_factorization hm
      _ ≤ ∏ q ∈ m.primeFactors, q ^ C q := Finset.prod_le_prod' fun q hq ↦
        pow_le_pow_right₀ (Nat.prime_of_mem_primeFactors hq).one_lt.le
          (hC q K hd (Nat.prime_of_mem_primeFactors hq))
      _ ≤ ∏ q ∈ S.filter Nat.Prime, q ^ C q :=
        Finset.prod_le_prod_of_subset_of_one_le' hS fun q hq _ ↦
          Nat.one_le_pow _ _ (Finset.mem_filter.mp hq).2.pos)

lemma finite_galois_of_discr_bound (B : ℕ) :
    Finite {F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) //
      letI : NumberField F := @NumberField.mk _ _ inferInstance F.finiteDimensional
      |NumberField.discr F| ≤ (B : ℤ)} := by
  classical
  let T := {K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} //
    letI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
    |NumberField.discr K| ≤ (B : ℤ)}
  have : Finite T := NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) B
  refine Finite.of_injective (fun x ↦ (⟨⟨x.1.toIntermediateField, x.1.finiteDimensional⟩, x.2⟩ : T)) ?_
  intro x y he
  exact Subtype.ext (FiniteGaloisIntermediateField.val_injective (congrArg (fun a : T ↦ a.1.1) he))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ h₃ E _ p hp
  let G := Field.absoluteGaloisGroup ℚ
  let P := {x : E.galoisRepresentation // p • x = 0}
  have hP : Finite P := h₁ E p hp
  obtain ⟨S, d, hSD⟩ := h₂ E p hp hP
  obtain ⟨B, hB⟩ := discr_bound h₃ S d
  let T := {F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) //
    letI : NumberField F := @NumberField.mk _ _ inferInstance F.finiteDimensional
    |NumberField.discr F| ≤ (B : ℤ)}
  have : Finite T := finite_galois_of_discr_bound B
  let I := Σ x : T, ((x.1 : Type) ≃ₐ[ℚ] x.1) → ((x.1 : Type) ≃ₐ[ℚ] x.1) → P
  have : Finite I := by dsimp only [I]; infer_instance
  let lift (i : I) (s t : G) : E.galoisRepresentation :=
    letI : Normal ℚ (i.1.1 : Type) := i.1.1.isGalois.to_normal
    (i.2 (s.restrictNormal (i.1.1 : Type)) (t.restrictNormal (i.1.1 : Type))).1
  have : Finite (Set.range lift) := Set.finite_range lift
  let C := {z : cocycles E.galoisRepresentation 1 // p • z = 0 ∧
    π E.galoisRepresentation 1 z ∈ E.tateShafarevich}
  let ι := (TopRep.homogeneousCochains E.galoisRepresentation).iCycles 1
  let ev (z : C) (s t : G) : E.galoisRepresentation := (ι z.1).1 s t
  have hev (z : C) : ev z ∈ Set.range lift := by
    obtain ⟨F, hd, hs, f, hf⟩ := hSD z.1 z.2.1 z.2.2
    let _ : NumberField F := @NumberField.mk _ _ inferInstance F.finiteDimensional
    exact ⟨⟨⟨F, hB F hd hs⟩, f⟩, funext fun s ↦ funext fun t ↦ (hf s t).symm⟩
  refine Finite.of_injective (fun z : C ↦ (⟨ev z, hev z⟩ : Set.range lift)) ?_
  intro z w he
  have hi : Function.Injective (fun a : cocycles E.galoisRepresentation 1 ↦ ι a) := by
    let K := TopRep.homogeneousCochains E.galoisRepresentation
    let hK := K.cyclesIsKernel 1 2 (by simp)
    let hT := TopModuleCat.isLimitKer (K.d 1 2)
    let e : K.cycles 1 ≅ TopModuleCat.ker (K.d 1 2) := hK.conePointUniqueUpToIso hT
    have hι : (e.hom ≫ TopModuleCat.kerι (K.d 1 2)) = ι :=
      Limits.IsLimit.conePointUniqueUpToIso_hom_comp hK hT Limits.WalkingParallelPair.zero
    intro a b hab
    have h : (e.hom ≫ TopModuleCat.kerι (K.d 1 2)) a =
        (e.hom ≫ TopModuleCat.kerι (K.d 1 2)) b := by rw [hι]; exact hab
    have h' : e.hom a = e.hom b := Subtype.ext h
    simpa only [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply] using
      congrArg (fun x : TopModuleCat.ker (K.d 1 2) ↦ e.inv x) h'
  apply Subtype.ext
  apply hi
  exact Subtype.ext (ContinuousMap.ext fun s ↦ ContinuousMap.ext fun t ↦
    congrFun (congrFun (congrArg Subtype.val he) s) t)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
