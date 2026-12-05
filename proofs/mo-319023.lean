import OMAStatements.S_mo_319023
import Mathlib

open OMA.S_mo_319023
open scoped WithZero

namespace OMA.P_mo_319023

private theorem conj_one {R : Type*} [Ring R] (a : R) :
    unitConjugate (1 : Rˣ) a = a := by
  simp [unitConjugate]

private theorem conj_mul {R : Type*} [Ring R] (u w : Rˣ) (a : R) :
    unitConjugate (u * w) a = unitConjugate u (unitConjugate w a) := by
  simp [unitConjugate, mul_assoc]

private theorem conj_eq_iff {R : Type*} [Ring R] (u : Rˣ) (a z : R) :
    unitConjugate u a = z ↔ (u : R) * a = z * (u : R) := by
  constructor
  · intro h
    have hh := congrArg (fun x : R => x * (u : R)) h
    simpa [unitConjugate, mul_assoc] using hh
  · intro h
    have hh := congrArg (fun x : R => x * (↑u⁻¹ : R)) h
    simpa [unitConjugate, mul_assoc] using hh

private theorem map_conj {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (u : Rˣ) (a : R) :
    f (unitConjugate u a) = unitConjugate (Units.map f.toMonoidHom u) (f a) := by
  simp [unitConjugate]

-- A noncentral element with a finite conjugacy class would have a finite centralizer:
-- adding any centralizer element to a fixed noncommuting element gives distinct conjugates.
private theorem central_of_finite_orbit {D : Type*} [DivisionRing D] (a : D)
    (hfinite : (Set.range (fun u : Dˣ => unitConjugate u a)).Finite) (b : D) :
    Commute b a := by
  classical
  by_contra hba
  let C := {c : D // Commute c a}
  let O := Set.range (fun u : Dˣ => unitConjugate u a)
  let _ : Finite O := hfinite
  have hnonzero (c : C) : b + (c : D) ≠ 0 := by
    intro hc
    have hb : b = -(c : D) := eq_neg_of_add_eq_zero_left hc
    exact hba (by rw [hb]; exact c.property.neg_left)
  let translate (c : C) : Dˣ := Units.mk0 (b + (c : D)) (hnonzero c)
  let orbitOf (u : Dˣ) : O := ⟨unitConjugate u a, ⟨u, rfl⟩⟩
  have hinj : Function.Injective (fun c : C => orbitOf (translate c)) := by
    intro c d heq
    by_contra hcd
    let z := unitConjugate (translate c) a
    have hc : (b + (c : D)) * a = z * (b + (c : D)) :=
      (conj_eq_iff (translate c) _ _).mp rfl
    have hd : (b + (d : D)) * a = z * (b + (d : D)) :=
      (conj_eq_iff (translate d) _ _).mp (congrArg Subtype.val heq).symm
    have hx : ((c : D) - (d : D)) * a = z * ((c : D) - (d : D)) := by
      calc
        ((c : D) - (d : D)) * a = (b + (c : D)) * a - (b + (d : D)) * a := by
          simp only [sub_mul, add_mul]
          abel
        _ = z * (b + (c : D)) - z * (b + (d : D)) := by rw [hc, hd]
        _ = z * ((c : D) - (d : D)) := by
          simp only [mul_sub, mul_add]
          abel
    have hdiff : (c : D) - (d : D) ≠ 0 :=
      sub_ne_zero.mpr fun h => hcd (Subtype.ext h)
    have hz : a = z :=
      mul_right_cancel₀ hdiff ((c.property.sub_left d.property).eq.symm.trans hx)
    have hcomm : Commute (b + (c : D)) a := by rw [← hz] at hc; exact hc
    exact hba (by simpa only [add_sub_cancel_right] using hcomm.sub_left c.property)
  let _ : Finite C := Finite.of_injective _ hinj
  choose representative hrep using fun z : O => z.property
  let decode : Option (O × C) → D
    | none => 0
    | some (z, c) => (representative z : D) * (c : D)
  have hsurj : Function.Surjective decode := by
    intro x
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    let u : Dˣ := Units.mk0 x hx
    let z := orbitOf u
    let w : Dˣ := (representative z)⁻¹ * u
    have hfix : unitConjugate w a = a := by
      rw [show w = (representative z)⁻¹ * u from rfl, conj_mul]
      change unitConjugate (representative z)⁻¹ (z : D) = a
      rw [← hrep z, ← conj_mul, inv_mul_cancel, conj_one]
    let c : C := ⟨(w : D), (conj_eq_iff w _ _).mp hfix⟩
    refine ⟨some (z, c), ?_⟩
    change (representative z : D) * (w : D) = x
    simp [w, u]
  let _ : Finite D := Finite.of_surjective decode hsurj
  let _ : Field D := littleWedderburn D
  exact hba (mul_comm b a)

section Residue

variable {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]

private abbrev val : Valuation K ℤᵐ⁰ := Valued.v

private def maximalIdeal (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    TwoSidedIdeal (Integers K) :=
  TwoSidedIdeal.mk' {x | val (x : K) < 1}
    (by simp)
    (by
      intro x y hx hy
      exact (val.map_add (x : K) (y : K)).trans_lt (max_lt hx hy))
    (by intro x hx; simpa using hx)
    (by
      intro x y hy
      change val ((x : K) * (y : K)) < 1
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right x.property zero_le hy)
    (by
      intro x y hx
      change val ((x : K) * (y : K)) < 1
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hx y.property)

private abbrev Residue (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :=
  (maximalIdeal K).ringCon.Quotient

private def residueMap (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    Integers K →+* Residue K :=
  (maximalIdeal K).ringCon.mk'

private theorem residueMap_surjective : Function.Surjective (residueMap K) :=
  (maximalIdeal K).ringCon.mk'_surjective

private theorem residue_eq_iff (x y : Integers K) :
    residueMap K x = residueMap K y ↔ val ((x : K) - (y : K)) < 1 :=
  (maximalIdeal K).ringCon.eq

private theorem unit_of_residue_ne_zero (x : Integers K) (hx : residueMap K x ≠ 0) :
    IsUnit x := by
  have hnot : ¬ val (x : K) < 1 := by
    intro h
    apply hx
    apply (residue_eq_iff x 0).mpr
    simpa using h
  have hval : val (x : K) = 1 := le_antisymm x.property (le_of_not_gt hnot)
  have hx0 : (x : K) ≠ 0 := by
    intro h
    simp [h] at hval
  let y : Integers K := ⟨(x : K)⁻¹, by
    change val ((x : K)⁻¹) ≤ 1
    rw [val.map_inv, hval, inv_one]⟩
  refine isUnit_iff_exists.mpr ⟨y, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact mul_inv_cancel₀ hx0
  · exact inv_mul_cancel₀ hx0

private theorem residue_nontrivial : Nontrivial (Residue K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (residue_eq_iff (K := K) 1 0).mp h
  simp at h'

private noncomputable abbrev residueDivisionRing : DivisionRing (Residue K) := by
  let _ : Nontrivial (Residue K) := residue_nontrivial
  apply DivisionRing.ofIsUnitOrEqZero
  intro x
  obtain ⟨b, rfl⟩ := residueMap_surjective x
  by_cases hb : residueMap K b = 0
  · exact Or.inr hb
  · exact Or.inl ((unit_of_residue_ne_zero b hb).map (residueMap K))

private theorem depth_one_iff (b x : Integers K) :
    x ∈ depthBall 1 b ↔ residueMap K b = residueMap K x := by
  rw [residue_eq_iff]
  change val ((b : K) - (x : K)) ≤ WithZero.exp (-(1 : ℤ)) ↔ _
  have h := WithZero.lt_mul_exp_iff_le
    (x := val ((b : K) - (x : K))) (y := WithZero.exp (-(1 : ℤ))) WithZero.exp_ne_zero
  simpa only [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] using h.symm

private theorem residueUnits_surjective :
    Function.Surjective (Units.map (residueMap K).toMonoidHom) := by
  let _ : Nontrivial (Residue K) := residue_nontrivial
  intro w
  obtain ⟨x, hx⟩ := residueMap_surjective (w : Residue K)
  obtain ⟨u, hu⟩ := unit_of_residue_ne_zero x (by rw [hx]; exact Units.ne_zero w)
  exact ⟨u, Units.ext (by change residueMap K (u : Integers K) = (w : Residue K); rwa [hu])⟩

private theorem finite_residue_image {F : Set (Integers K)} (hF : IsCompact F) :
    ((residueMap K) '' F).Finite := by
  let _ : TopologicalSpace (Residue K) := ⊥
  let _ : DiscreteTopology (Residue K) := ⟨rfl⟩
  have hopen : IsOpen {x : K | val x < 1} := by
    simpa only [Valuation.restrict_lt_iff_lt_embedding, map_one] using
      (Valued.isOpen_ball K (Γ₀ := ℤᵐ⁰) 1)
  have hfiber (z : Residue K) : IsOpen ((residueMap K) ⁻¹' {z}) := by
    obtain ⟨b, rfl⟩ := residueMap_surjective z
    have hsub : Continuous (fun x : Integers K => (x : K) - (b : K)) :=
      continuous_subtype_val.sub continuous_const
    convert hopen.preimage hsub using 1
    ext x
    exact (residue_eq_iff x b)
  have hcont : Continuous (residueMap K) := by
    apply continuous_def.2
    intro s _
    have heq : (residueMap K) ⁻¹' s = ⋃ z ∈ s, (residueMap K) ⁻¹' {z} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iUnion fun z => isOpen_iUnion fun _ => hfiber z
  exact (hF.image hcont).finite_of_discrete

end Residue

end OMA.P_mo_319023

open OMA.P_mo_319023
open scoped WithZero

theorem OMA.solution : type_of% @OMA.S_mo_319023.main := by
  intro K _ _ _ _ F hF hInvariant
  classical
  let _ : DivisionRing (Residue K) := residueDivisionRing
  let S := residueMap K '' F
  have hS : S.Finite := finite_residue_image hF
  let _ : Fintype S := hS.fintype
  let center (z : S) : Integers K := z.property.choose
  have hcenter (z : S) : center z ∈ F := z.property.choose_spec.1
  have hres (z : S) : residueMap K (center z) = (z : Residue K) := z.property.choose_spec.2
  let centers := Finset.univ.image center
  have hfix (b : Integers K) (hb : b ∈ F) (u : (Integers K)ˣ) :
      residueMap K (unitConjugate u b) = residueMap K b := by
    have horbit : (Set.range (fun v : (Residue K)ˣ =>
        unitConjugate v (residueMap K b))).Finite := by
      apply hS.subset
      rintro z ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := residueUnits_surjective w
      exact ⟨unitConjugate v b, hInvariant b hb v, map_conj _ _ _⟩
    rw [map_conj]
    let w := Units.map (residueMap K).toMonoidHom u
    apply (conj_eq_iff w _ _).mpr
    exact central_of_finite_orbit _ horbit (w : Residue K)
  refine ⟨1, centers, Nat.zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    exact hcenter z
  · intro b hb c hc hbc
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
    apply hbc
    apply congrArg center
    apply Subtype.ext
    rw [← hres z, ← hres w, (depth_one_iff _ _).mp hx, (depth_one_iff _ _).mp hy]
  · intro x hx
    let z : S := ⟨residueMap K x, ⟨x, hx, rfl⟩⟩
    exact ⟨center z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩,
      (depth_one_iff _ _).mpr (hres z)⟩
  · intro b hb u x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    apply (depth_one_iff _ _).mpr
    rw [map_conj, ← (depth_one_iff _ _).mp hx, ← map_conj, hfix _ (hcenter z)]
