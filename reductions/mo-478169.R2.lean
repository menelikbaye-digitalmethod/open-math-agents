import OMAStatements.S_mo_478169
import Mathlib

/-!
For any unital subring of matrices over any commutative ring, in every size,
a determinant preserving successor is additive. Wehrung, arXiv:2405.08364,
Theorems 10.1 and 10.3, treats the scalar-rich case and size three.
Here one specializes the coefficients of the two tested matrices to finite
local rings. An invertible matrix in the finite image subring has its inverse
there. Locality makes either the matrix or its successor invertible. Krull
intersection detects the original defect, including nilpotent defects.

For the remaining two-generator free-ring test (Wehrung, Corollary 3.6),
H1 is the determinant representation problem for commutative targets.
H2 asks for summability of the free generators for maps with noncommuting
image. Neither remaining obligation is resolved here.
-/

namespace OMA.R_mo_478169_R2

private theorem additive_at_unit {R S : Type*} [Ring R] [Ring S] (f : R → S)
    (hm : ∀ a b, f (a*b) = f a * f b) (hs : ∀ a, f (1+a) = 1+f a)
    {a : R} (ha : IsUnit a) (b : R) : f (a+b) = f a + f b := by
  obtain ⟨u,rfl⟩ := ha
  have he : (u : R) * (1 + ↑u⁻¹ * b) = ↑u + b := by simp [mul_add, ← mul_assoc]
  rw [← he, hm, hs, mul_add, mul_one, ← hm]
  simp [← mul_assoc]

private theorem det_add_of_finite_local {K : Type*} [CommRing K] [Finite K] [IsLocalRing K]
    {n : ℕ} (T : Subring (Matrix (Fin n) (Fin n) K))
    (hs : ∀ a : T, (1 + (a : Matrix (Fin n) (Fin n) K)).det = 1 + (a : Matrix (Fin n) (Fin n) K).det)
    (a b : T) : ((a+b : T) : Matrix (Fin n) (Fin n) K).det =
      (a : Matrix (Fin n) (Fin n) K).det + (b : Matrix (Fin n) (Fin n) K).det := by
  let f := fun x : T => (x : Matrix (Fin n) (Fin n) K).det
  have hm (x y : T) : f (x*y) = f x*f y := Matrix.det_mul _ _
  have hs' (x : T) : f (1+x) = 1+f x := hs x
  have liftUnit (x : T) (hx : IsUnit (f x)) : IsUnit x := by
    have hA := (Matrix.isUnit_iff_isUnit_det _).mpr hx
    exact ((Function.Injective.isOfFinOrder_iff (f := T.subtype.toMonoidHom) Subtype.val_injective).mp hA.isOfFinOrder).isUnit
  change f (a+b) = f a + f b
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-f a) with h | h
  · exact additive_at_unit f hm hs' (liftUnit a (by simpa using h)) b
  · have hu : IsUnit (f (1+a)) := by rw [hs']; simpa using h
    have e := additive_at_unit f hm hs' (liftUnit _ hu) b
    rw [add_assoc, hs', hs'] at e
    exact add_left_cancel (e.trans (add_assoc _ _ _))

private theorem finite_field_of_finite_type (F : Type) [Field F] [Algebra.FiniteType ℤ F] :
    Finite F := by
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hP
    by_cases h : P = ⊥
    · subst P
      apply bot_unique
      intro x hx
      have he := Int.isUnit_iff.mp ((Ideal.mem_jacobson_bot.mp hx) x)
      change x = 0
      rcases he with he | he <;> nlinarith [sq_nonneg x]
    · have : P.IsMaximal := hP.isMaximal h
      exact Ideal.jacobson_eq_self_of_isMaximal
  have : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hn : ringChar F ≠ 0 := by
    intro h
    have : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp h
    exact Int.not_isField (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ F) (Field.toIsField F))
  have : NeZero (ringChar F) := ⟨hn⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
  have : Module.Finite (ZMod (ringChar F)) F := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar F))

private theorem detect_finite_local (K : Type) [CommRing K] [Algebra.FiniteType ℤ K] (z : K)
    (hz : ∀ (D : Type) [CommRing D] [Finite D] [IsLocalRing D] (φ : K →+* D), φ z = 0) : z = 0 := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℤ K
  apply eq_zero_of_localization z
  intro J hJ
  let L := Localization.AtPrime J
  let m := IsLocalRing.maximalIdeal L
  have : Finite (K ⧸ J) := @finite_field_of_finite_type _ (Ideal.Quotient.field J) (Algebra.FiniteType.quotient ℤ J)
  have : Finite (L ⧸ m) := inferInstanceAs (Finite J.ResidueField)
  have hmem (k : ℕ) : algebraMap K L z ∈ m ^ k := by
    by_cases ht : m ^ k = ⊤
    · simp [ht]
    have : Nontrivial (L ⧸ m ^ k) := Ideal.Quotient.nontrivial_iff.mpr ht
    have : Finite (L ⧸ m ^ k) := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) _
    have : IsLocalRing (L ⧸ m ^ k) := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := m^k))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hz _ ((Ideal.Quotient.mk (m^k)).comp (algebraMap K L)))
  have hall := (Submodule.mem_iInf (fun k : ℕ => m^k)).mpr hmem
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal L).ne_top] at hall

private theorem det_add_finite_type {K : Type} [CommRing K] [Algebra.FiniteType ℤ K]
    {n : ℕ} (T : Subring (Matrix (Fin n) (Fin n) K))
    (hs : ∀ a : T, (1 + (a : Matrix (Fin n) (Fin n) K)).det = 1 + (a : Matrix (Fin n) (Fin n) K).det)
    (a b : T) : ((a+b : T) : Matrix (Fin n) (Fin n) K).det =
      (a : Matrix (Fin n) (Fin n) K).det + (b : Matrix (Fin n) (Fin n) K).det := by
  apply sub_eq_zero.mp
  apply detect_finite_local
  intro D _ _ _ φ
  let U := T.map (φ.mapMatrix (m := Fin n))
  have hsU (v : U) : (1 + (v : Matrix (Fin n) (Fin n) D)).det = 1 + (v : Matrix (Fin n) (Fin n) D).det := by
    obtain ⟨v, ⟨w, hw, rfl⟩⟩ := v
    simpa only [φ.map_det, map_add, map_one] using congrArg φ (hs ⟨w,hw⟩)
  let ψ (v : T) : U := ⟨φ.mapMatrix v.val,v.val,v.property,rfl⟩
  have e := det_add_of_finite_local U hsU (ψ a) (ψ b)
  simpa only [map_sub, map_add, sub_eq_zero, φ.map_det, Subring.coe_add] using e


theorem det_add {K : Type} [CommRing K] {n : ℕ}
    (T : Subring (Matrix (Fin n) (Fin n) K))
    (hs : ∀ a : T, (1 + (a : Matrix (Fin n) (Fin n) K)).det = 1 + (a : Matrix (Fin n) (Fin n) K).det)
    (a b : T) : ((a+b : T) : Matrix (Fin n) (Fin n) K).det =
      (a : Matrix (Fin n) (Fin n) K).det + (b : Matrix (Fin n) (Fin n) K).det := by
  classical
  let entries := fun p : Bool × Fin n × Fin n => if p.1 then a.val p.2.1 p.2.2 else b.val p.2.1 p.2.2
  let C := Algebra.adjoin ℤ (Set.range entries)
  have : Algebra.FiniteType ℤ C := .adjoin_of_finite (Set.finite_range entries)
  let ι := C.val.toRingHom
  let A : Matrix (Fin n) (Fin n) C := fun i j => ⟨a.val i j, Algebra.subset_adjoin ⟨(true,i,j), rfl⟩⟩
  let B : Matrix (Fin n) (Fin n) C := fun i j => ⟨b.val i j, Algebra.subset_adjoin ⟨(false,i,j), rfl⟩⟩
  let V := T.comap (ι.mapMatrix (m := Fin n))
  have hV (v : V) : (1 + (v : Matrix (Fin n) (Fin n) C)).det = 1 + (v : Matrix (Fin n) (Fin n) C).det := by
    have hinj : Function.Injective ι := Subtype.val_injective
    apply hinj
    simpa only [ι.map_det, map_add, map_one] using hs ⟨ι.mapMatrix v.val,v.property⟩
  have e := congrArg ι (det_add_finite_type V hV ⟨A,a.property⟩ ⟨B,b.property⟩)
  have ha : ι.mapMatrix A = a.val := rfl
  have hb : ι.mapMatrix B = b.val := rfl
  simpa only [ι.map_det, map_add, Subring.coe_add, ha, hb] using e

def H1 : Prop :=
  ∀ (K : Type) [CommRing K] (g : FreeAlgebra ℤ Bool → K),
    (∀ u v, g (u*v) = g u * g v) → (∀ u, g (1+u) = 1+g u) →
    ∃ (n : ℕ) (ρ : FreeAlgebra ℤ Bool →+* Matrix (Fin n) (Fin n) K),
      ∀ w, g w = (ρ w).det

def H2 : Prop :=
  ∀ (S : Type) [Ring S] (g : FreeAlgebra ℤ Bool → S),
    (∀ u v, g (u*v) = g u * g v) → (∀ u, g (1+u) = 1+g u) →
    (∃ u v, g u * g v ≠ g v * g u) →
    g (FreeAlgebra.ι ℤ false + FreeAlgebra.ι ℤ true) =
      g (FreeAlgebra.ι ℤ false) + g (FreeAlgebra.ι ℤ true)

open scoped IsMulCommutative in
theorem main : H1 → H2 → type_of% @OMA.S_mo_478169.main := by
  intro h1 h2 R S _ _ f hm hs x y
  let e := FreeAlgebra.lift ℤ (fun b : Bool => if b then y else x)
  let g := fun w => f (e w)
  have gm u v : g (u*v) = g u * g v := by simp [g,hm]
  have gs u : g (1+u) = 1+g u := by simp [g,hs]
  suffices hg : g (FreeAlgebra.ι ℤ false + FreeAlgebra.ι ℤ true) =
      g (FreeAlgebra.ι ℤ false) + g (FreeAlgebra.ι ℤ true) by
    simpa [g,e,FreeAlgebra.lift_ι_apply] using hg
  by_cases hn : ∃ u v, g u * g v ≠ g v * g u
  · exact h2 S g gm gs hn
  push Not at hn
  let C := Subring.closure (Set.range g)
  have : IsMulCommutative C := Subring.isMulCommutative_closure (by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact hn u v)
  let k (w) : C := ⟨g w, Subring.subset_closure (Set.mem_range_self w)⟩
  have km u v : k (u*v) = k u*k v := Subtype.ext (gm _ _)
  have ks u : k (1+u) = 1+k u := Subtype.ext (gs _)
  obtain ⟨n,ρ,hρ⟩ := h1 C k km ks
  have hsucc (v : ρ.range) : (1 + (v : Matrix (Fin n) (Fin n) C)).det = 1 + v.val.det := by
    obtain ⟨_,w,rfl⟩ := v
    simpa only [hρ, map_add, map_one] using ks w
  let X := FreeAlgebra.ι ℤ false
  let Y := FreeAlgebra.ι ℤ true
  have h := det_add ρ.range hsucc (ρ.rangeRestrict X) (ρ.rangeRestrict Y)
  change (ρ X + ρ Y).det = (ρ X).det + (ρ Y).det at h
  have hk : k (X+Y) = k X + k Y := by
    simpa only [hρ, map_add] using h
  exact congrArg Subtype.val hk

end OMA.R_mo_478169_R2
