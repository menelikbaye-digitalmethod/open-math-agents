import OMAStatements.S_mo_143415

namespace OMA.Mo143415Proof

open Matrix
open scoped BigOperators
open OMA.S_mo_143415

private abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

private abbrev Q (A : Type*) [CommRing A] := B A 4 5

variable {A : Type*} [CommRing A]

private noncomputable def universal (A : Type*) [CommRing A] (l : Fin 5) : Mat (Q A) :=
  (Ideal.Quotient.mk (commutatorIdeal A 4 5)).mapMatrix (genericMatrix A 4 5 l)

private theorem universal_commute (a b : Fin 5) :
    Commute (universal A a) (universal A b) := by
  let q := Ideal.Quotient.mk (commutatorIdeal A 4 5)
  apply sub_eq_zero.mp
  ext i j
  change (q.mapMatrix (genericMatrix A 4 5 a) * q.mapMatrix (genericMatrix A 4 5 b) -
    q.mapMatrix (genericMatrix A 4 5 b) * q.mapMatrix (genericMatrix A 4 5 a)) i j = 0
  rw [← map_mul, ← map_mul, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨(a, b, i, j), rfl⟩

private noncomputable def specialize (base : A →+* ℚ) (M : Fin 5 → Mat ℚ)
    (comm : ∀ a b, Commute (M a) (M b)) : Q A →+* ℚ := by
  let eval := MvPolynomial.eval₂Hom base
    (fun (idx : Fin 5 × Fin 4 × Fin 4) => M idx.1 idx.2.1 idx.2.2)
  have h (l : Fin 5) : eval.mapMatrix (genericMatrix A 4 5 l) = M l := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' _ _ _
  refine Ideal.Quotient.lift _ eval (fun p hp => ?_)
  have hker : commutatorIdeal A 4 5 ≤ RingHom.ker eval := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨a, b, i, j⟩, rfl⟩
    change (eval.mapMatrix (genericMatrix A 4 5 a * genericMatrix A 4 5 b -
      genericMatrix A 4 5 b * genericMatrix A 4 5 a)) i j = 0
    rw [map_sub, map_mul, map_mul, h, h, (comm a b).eq, sub_self]
    rfl
  exact hker hp

private theorem specialize_universal (base : A →+* ℚ) (M : Fin 5 → Mat ℚ)
    (comm : ∀ a b, Commute (M a) (M b)) (l : Fin 5) :
    (specialize base M comm).mapMatrix (universal A l) = M l := by
  ext i j
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- Column j is the image of the first coordinate vector under M to the power j. -/
private def orbit {R : Type*} [Semiring R] (M : Mat R) : Mat R :=
  Matrix.of fun i j => (M ^ (j : ℕ)) i 0

private def selectedEntry : Fin 5 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 2), (0, 3), (1, 2), (1, 3)]

private def selected {R : Type*} (M : Fin 5 → Mat R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i l => M l (selectedEntry i).1 (selectedEntry i).2

private theorem map_orbit {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (M : Mat R) : f.mapMatrix (orbit M) = orbit (f.mapMatrix M) := by
  ext i j
  exact congrArg (fun N : Mat S => N i 0) (map_pow f.mapMatrix M (j : ℕ))

private theorem map_selected {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (M : Fin 5 → Mat R) :
    f.mapMatrix (selected M) = selected (fun l => f.mapMatrix (M l)) :=
  rfl

private def shiftFamily (l : Fin 5) : Mat ℚ :=
  if l = 0 then Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else 0

private theorem shiftFamily_commute (a b : Fin 5) :
    Commute (shiftFamily a) (shiftFamily b) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a
    subst b
    exact Commute.refl _
  · simp [Commute, SemiconjBy, shiftFamily, hb]
  · simp [Commute, SemiconjBy, shiftFamily, ha]
  · simp [Commute, SemiconjBy, shiftFamily, ha, hb]

private def unitFamily : Fin 5 → Mat ℚ :=
  ![1, Matrix.single 0 2 1, Matrix.single 0 3 1, Matrix.single 1 2 1, Matrix.single 1 3 1]

private theorem unitFamily_commute (a b : Fin 5) :
    Commute (unitFamily a) (unitFamily b) := by
  show unitFamily a * unitFamily b = unitFamily b * unitFamily a
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [unitFamily]

private theorem orbit_shift : orbit (shiftFamily 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [orbit, shiftFamily, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      pow_succ'])

private theorem selected_units : selected unitFamily = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem orbit_universal_det_ne_zero (base : A →+* ℚ) :
    (orbit (universal A 0)).det ≠ 0 := by
  let f := specialize base shiftFamily shiftFamily_commute
  intro h
  have hf := congrArg f h
  rw [f.map_det, map_orbit, specialize_universal base shiftFamily shiftFamily_commute,
    orbit_shift, Matrix.det_one, map_zero] at hf
  exact one_ne_zero hf

private theorem selected_universal_det_ne_zero (base : A →+* ℚ) :
    (selected (universal A)).det ≠ 0 := by
  let f := specialize base unitFamily unitFamily_commute
  intro h
  have hf := congrArg f h
  rw [f.map_det, map_selected] at hf
  have hFamily : (fun l => f.mapMatrix (universal A l)) = unitFamily :=
    funext (specialize_universal base unitFamily unitFamily_commute)
  rw [hFamily, selected_units, Matrix.det_one, map_zero] at hf
  exact one_ne_zero hf

/-- A matrix commuting with M is determined by its first column if that column of
the powers of M gives a basis. -/
private theorem zero_of_commute_of_first_col_zero {K : Type*} [Field K]
    {N M : Mat K} (comm : Commute N M) (hdet : (orbit M).det ≠ 0)
    (hcol : ∀ i, N i 0 = 0) : N = 0 := by
  have hprod : N * orbit M = 0 := by
    ext i j
    change (N * M ^ (j : ℕ)) i 0 = 0
    rw [(comm.pow_right (j : ℕ)).eq, Matrix.mul_apply]
    simp [hcol]
  rw [← (orbit M).mul_nonsing_inv_cancel_right N (isUnit_iff_ne_zero.mpr hdet),
    hprod, zero_mul]

private theorem impossible_family {K : Type*} [Field K] (M : Fin 5 → Mat K)
    (comm : ∀ a b, Commute (M a) (M b)) (horbit : (orbit (M 0)).det ≠ 0)
    (hselected : (selected M).det ≠ 0) : False := by
  have independent : LinearIndependent K (fun l => (M l).col 0) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let N := ∑ l, c l • M l
    have hncomm : Commute N (M 0) := by
      change (∑ l, c l • M l) * M 0 = M 0 * (∑ l, c l • M l)
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        (comm _ 0).eq]
    have hcol (i : Fin 4) : N i 0 = 0 := by
      simpa only [N, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
        Pi.smul_apply, Matrix.col_apply, Pi.zero_apply] using congrFun hc i
    have hn : N = 0 := zero_of_commute_of_first_col_zero hncomm horbit hcol
    have hmul : (selected M) *ᵥ c = 0 := by
      funext i
      simpa only [N, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.mulVec, dotProduct, selected, Matrix.of_apply, Pi.zero_apply,
        smul_eq_mul, mul_comm] using
          congrArg (fun T : Mat K => T (selectedEntry i).1 (selectedEntry i).2) hn
    have hc0 : c = 0 := (selected M).mulVec_injective_of_det_ne_zero hselected
      (hmul.trans (Matrix.mulVec_zero _).symm)
    intro i
    exact congrFun hc0 i
  have hcard := independent.fintype_card_le_finrank
  simp at hcard

private theorem quotient_not_domain (base : A →+* ℚ) : ¬ IsDomain (Q A) := by
  intro h
  let _ : IsDomain (Q A) := h
  let K := FractionRing (Q A)
  let f : Q A →+* K := algebraMap (Q A) K
  let M : Fin 5 → Mat K := fun l => f.mapMatrix (universal A l)
  apply impossible_family M
  · intro a b
    exact (universal_commute a b).map f.mapMatrix
  · change (orbit (f.mapMatrix (universal A 0))).det ≠ 0
    rw [← map_orbit, ← f.map_det]
    exact (map_ne_zero_iff f (IsFractionRing.injective (Q A) K)).mpr
      (orbit_universal_det_ne_zero base)
  · change (selected (fun l => f.mapMatrix (universal A l))).det ≠ 0
    rw [← map_selected, ← f.map_det]
    exact (map_ne_zero_iff f (IsFractionRing.injective (Q A) K)).mpr
      (selected_universal_det_ne_zero base)

end OMA.Mo143415Proof

open OMA.Mo143415Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143415.main) := by
  intro h
  exact quotient_not_domain ULift.ringEquiv.toRingHom (h (ULift ℚ) 4 5 (by decide) (by decide))
