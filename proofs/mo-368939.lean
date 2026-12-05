import OMAStatements.S_mo_368939

namespace AffineDerivationCounterexample

open OMA.S_mo_368939 MvPolynomial

noncomputable section

abbrev I := Fin 5
abbrev P := Poly ℚ 5
abbrev V := affinePart ℚ 5
abbrev Der := Derivation ℚ P P

/-- A change of coordinates on the free polynomial module. Only the last
three coordinates change, by multiples of the first two. -/
def shear : (I → P) ≃ₗ[P] (I → P) where
  toFun c := ![c 0, c 1, c 2 + c 1 * X 3,
    c 3 + c 0 * X 2 - c 1 * X 4, c 4 + c 0 * X 3]
  invFun c := ![c 0, c 1, c 2 - c 1 * X 3,
    c 3 - c 0 * X 2 + c 1 * X 4, c 4 - c 0 * X 3]
  left_inv c := by funext i; fin_cases i <;> simp; ring
  right_inv c := by funext i; fin_cases i <;> simp; ring
  map_add' c d := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a c := by funext i; fin_cases i <;> simp <;> ring

/-- Prescribing the derivatives of the five variables is a polynomial-linear equivalence. -/
def fromValues : (I → P) ≃ₗ[P] Der where
  toFun := mkDerivation ℚ
  invFun d i := d (X i)
  left_inv c := funext (mkDerivation_X ℚ c)
  right_inv d := derivation_ext (mkDerivation_X ℚ _)
  map_add' c d := by apply derivation_ext; intro i; simp
  map_smul' a c := by apply derivation_ext; intro i; simp

def basis : Module.Basis I P Der :=
  (Pi.basisFun P I).map (shear.trans fromValues)

def e : V := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
def x (i : I) : V :=
  ⟨X i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

/-- The entry in row i, column j is the derivative of variable j by basis vector i. -/
def table : I → I → V :=
  ![![e, 0, 0, x 2, x 3],
    ![0, e, x 3, -x 4, 0],
    ![0, 0, e, 0, 0],
    ![0, 0, 0, e, 0],
    ![0, 0, 0, 0, e]]

lemma basis_X (i j : I) : basis i (X j) = (table i j : P) := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change mkDerivation ℚ (shear (Pi.single i 1)) (X j) = _
  rw [mkDerivation_X]
  fin_cases i <;> fin_cases j <;> norm_num [shear, table, e, x, Pi.single_apply] <;> decide

lemma invariant (i : I) : ∀ p ∈ V, basis i p ∈ V := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with rfl | ⟨j, rfl⟩
    · simp
    · rw [basis_X]
      exact (table i j).property
  | zero => simp
  | add p q _ _ hp hq => simpa using V.add_mem hp hq
  | smul a p _ hp => simpa using V.smul_mem a hp

def M (i : I) : Module.End ℚ V := (basis i).toLinearMap.restrict (invariant i)

lemma M_e (i : I) : M i e = 0 := by
  apply Subtype.ext
  change basis i 1 = 0
  simp

lemma M_x (i j : I) : M i (x j) = table i j := Subtype.ext (basis_X i j)

def combination (c : I → ℚ) : Module.End ℚ V := ∑ i, c i • M i

lemma combination_e (c : I → ℚ) : combination c e = 0 := by
  simp [combination, LinearMap.sum_apply, M_e]

lemma combination_x (c : I → ℚ) (j : I) : combination c (x j) =
    ![c 0 • e, c 1 • e, c 2 • e + c 1 • x 3,
      c 3 • e + c 0 • x 2 - c 1 • x 4, c 4 • e + c 0 • x 3] j := by
  fin_cases j <;>
    simp [combination, Fin.sum_univ_succ, M_x, table] <;> module

lemma vanishes_on_affine (F : Module.End ℚ V) (he : F e = 0)
    (hx : ∀ j, F (x j) = 0) : F = 0 := by
  apply LinearMap.ext
  rintro ⟨p, hp⟩
  change F ⟨p, hp⟩ = 0
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with rfl | ⟨j, rfl⟩
    · exact he
    · exact hx j
  | zero => exact F.map_zero
  | add p q hp hq ihp ihq =>
    change F (⟨p, hp⟩ + ⟨q, hq⟩) = 0
    rw [map_add, ihp, ihq, add_zero]
  | smul a p hp ih =>
    change F (a • ⟨p, hp⟩) = 0
    rw [map_smul, ih, smul_zero]

lemma combination_fourth (c : I → ℚ) : combination c ^ 4 = 0 := by
  apply vanishes_on_affine
  · simp [pow_succ, Module.End.mul_apply, combination_e]
  · intro j
    fin_cases j <;>
      simp [pow_succ, Module.End.mul_apply, combination_x, combination_e,
        map_smul, map_sub, map_add, -smul_eq_zero] <;> module

lemma span_nil : ∀ T ∈ restrictedSpan basis invariant, IsNilpotent T := by
  intro T h
  change T ∈ Submodule.span ℚ (Set.range M) at h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  exact ⟨4, combination_fourth c⟩

/-- The product of the first two restrictions fixes the third variable. -/
lemma fixed_x (m : ℕ) : ((M 0 * M 1) ^ m) (x 2) = x 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : (M 0 * M 1) (x 2) = x 2 := by
      simp [Module.End.mul_apply, M_x, table]
    rw [pow_succ, Module.End.mul_apply, h, ih]

lemma no_vanishing_power (m : ℕ) : (restrictedSpan basis invariant) ^ m ≠ ⊥ := by
  let S := restrictedSpan basis invariant
  have hM (i : I) : M i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hpair : M 0 * M 1 ∈ S ^ 2 := by
    rw [pow_two]
    exact Submodule.mul_mem_mul (hM 0) (hM 1)
  intro hm
  have hmem := Submodule.pow_mem_pow (S ^ 2) hpair m
  rw [← pow_mul, Nat.mul_comm 2 m, pow_mul, show S ^ m = ⊥ from hm] at hmem
  have hzero : (M 0 * M 1) ^ m = 0 := by simpa [pow_two] using hmem
  have h := fixed_x m
  rw [hzero, LinearMap.zero_apply] at h
  exact X_ne_zero (R := ℚ) (2 : I) (congrArg Subtype.val h.symm)

end

end AffineDerivationCounterexample

open AffineDerivationCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368939.main) := by
  intro claim
  obtain ⟨m, _, hm⟩ := claim ℚ 5 basis invariant span_nil
  exact no_vanishing_power m hm
