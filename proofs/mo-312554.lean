import OMAStatements.S_mo_312554
import Mathlib

/-!
Disproof of the equation of MathOverflow 312554.

The counterexample is the order `Z + 2 Z[α]` of `ℚ(α)`, `α ^ 3 = 2`, with the integral basis
`1, 2 α, 2 α ^ 2`: its discriminant is `-1728`, the discriminants of `2 α` and `2 α ^ 2` are
`-6912` and `-27648`, and their gcd is `6912` (lemma `first_example` and `OMA.disproof`).

The lemma `second_example` is not needed for the disproof. It checks that the equation also
fails for the order `Z[α]` (the maximal order of `ℚ(α)`) with the integral basis
`1, 4 α + α ^ 2, 39 α + 10 α ^ 2`: the discriminant is `-108`, and the two indices `62` and
`57319 = 31 * 43 ^ 2` are both divisible by `31`.

Method: the field is `AdjoinRoot (X ^ 3 - 2)` over `ℚ`. For a ring `A` with a basis
`b 0 = 1, b 1, b 2` over the integers and a given multiplication table, the lemma `key` computes
the traces from the table (the trace of `x` is the sum of the diagonal coordinates of the
products `x * b j`), then the discriminant of the basis, and the discriminants of the powers of
`b 1` and of `b 2` by the change of basis formula `Algebra.discr_of_matrix_mulVec`.
-/

namespace OMA.P312554

open Module Matrix

lemma trace_eq {A : Type} [CommRing A] (b : Basis (Fin 3) ℤ A) (x : A) :
    Algebra.trace ℤ A x = ∑ j, b.repr (x * b j) j := by
  rw [Algebra.trace_eq_matrix_trace b]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

/-- Discriminants from a multiplication table: `b 0 = 1`,
`b 1 * b 1 = p0 + p1 b 1 + p2 b 2`, `b 1 * b 2 = q0 + q1 b 1 + q2 b 2`,
`b 2 * b 2 = r0 + r1 b 1 + r2 b 2`. -/
lemma key {A : Type} [CommRing A] (b : Basis (Fin 3) ℤ A) (h0 : b 0 = 1)
    (p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℤ)
    (h11 : b 1 * b 1 = p0 • b 0 + p1 • b 1 + p2 • b 2)
    (h12 : b 1 * b 2 = q0 • b 0 + q1 • b 1 + q2 • b 2)
    (h22 : b 2 * b 2 = r0 • b 0 + r1 • b 1 + r2 • b 2) :
    Algebra.discr ℤ b =
      3 * ((3 * p0 + p1 * (p1 + q2) + p2 * (q1 + r2)) * (3 * r0 + r1 * (p1 + q2) + r2 * (q1 + r2))
          - (3 * q0 + q1 * (p1 + q2) + q2 * (q1 + r2)) * (3 * q0 + q1 * (p1 + q2) + q2 * (q1 + r2)))
        - (p1 + q2) * ((p1 + q2) * (3 * r0 + r1 * (p1 + q2) + r2 * (q1 + r2))
          - (3 * q0 + q1 * (p1 + q2) + q2 * (q1 + r2)) * (q1 + r2))
        + (q1 + r2) * ((p1 + q2) * (3 * q0 + q1 * (p1 + q2) + q2 * (q1 + r2))
          - (3 * p0 + p1 * (p1 + q2) + p2 * (q1 + r2)) * (q1 + r2)) ∧
    Algebra.discr ℤ (fun i : Fin 3 => b 1 ^ (i : ℕ)) = p2 ^ 2 * Algebra.discr ℤ b ∧
    Algebra.discr ℤ (fun i : Fin 3 => b 2 ^ (i : ℕ)) = r1 ^ 2 * Algebra.discr ℤ b := by
  have h21 : b 2 * b 1 = q0 • b 0 + q1 • b 1 + q2 • b 2 := by rw [mul_comm, h12]
  have h0x : ∀ x, b 0 * x = x := fun x => by rw [h0, one_mul]
  have hx0 : ∀ x, x * b 0 = x := fun x => by rw [h0, mul_one]
  have t0 : Algebra.trace ℤ A (b 0) = 3 := by
    rw [trace_eq b]
    simp [h0x]
  have t1 : Algebra.trace ℤ A (b 1) = p1 + q2 := by
    rw [trace_eq b]
    simp only [Fin.sum_univ_three, hx0, h11, h12, map_add, map_smul, Basis.repr_self,
      Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  have t2 : Algebra.trace ℤ A (b 2) = q1 + r2 := by
    rw [trace_eq b]
    simp only [Fin.sum_univ_three, hx0, h21, h22, map_add, map_smul, Basis.repr_self,
      Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Algebra.discr_def, Matrix.det_fin_three]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0x, hx0, h11, h12, h21, h22,
      map_add, map_smul, t0, t1, t2, smul_eq_mul]
    ring
  · have : (fun i : Fin 3 => b 1 ^ (i : ℕ)) =
        (!![1, 0, 0; 0, 1, 0; p0, p1, p2] : Matrix (Fin 3) (Fin 3) ℤ).map (algebraMap ℤ A) *ᵥ b := by
      funext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, pow_two, h11, zsmul_eq_mul]
    rw [this, Algebra.discr_of_matrix_mulVec, Matrix.det_fin_three]
    simp
  · have : (fun i : Fin 3 => b 2 ^ (i : ℕ)) =
        (!![1, 0, 0; 0, 0, 1; r0, r1, r2] : Matrix (Fin 3) (Fin 3) ℤ).map (algebraMap ℤ A) *ᵥ b := by
      funext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, pow_two, h22, zsmul_eq_mul]
    rw [this, Algebra.discr_of_matrix_mulVec, Matrix.det_fin_three]
    simp

open Polynomial

lemma no_cube_root (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  have hr : (q : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast h
  refine irrational_nrt_of_notint_nrt 3 2 hr ?_ (by norm_num) ⟨q, rfl⟩
  rintro ⟨y, hy⟩
  have hy3 : y ^ 3 = 2 := by
    have : (y : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by rw [← hy]; exact hr
    exact_mod_cast this
  have hd : y ∣ 2 := ⟨y ^ 2, by rw [← hy3]; ring⟩
  have h1 : y ≤ 2 := Int.le_of_dvd (by norm_num) hd
  have h2 : -y ≤ 2 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
  have h3 : -2 ≤ y := by omega
  interval_cases y <;> omega

/-- The polynomial `X ^ 3 - 2` over the rationals. -/
noncomputable abbrev f : ℚ[X] := X ^ 3 - C 2

instance irr : Fact (Irreducible f) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three no_cube_root⟩

/-- The field obtained from the rationals by adjoining a cube root of 2. -/
abbrev K : Type := AdjoinRoot f

lemma f_ne_zero : f ≠ 0 := (Fact.out : Irreducible f).ne_zero

lemma f_natDegree : f.natDegree = 3 := natDegree_X_pow_sub_C

noncomputable instance nfK : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := (AdjoinRoot.powerBasis f_ne_zero).finite

lemma finrank_K : Module.finrank ℚ K = 2 + 1 := by
  rw [(AdjoinRoot.powerBasis f_ne_zero).finrank, AdjoinRoot.powerBasis_dim, f_natDegree]

/-- The adjoined cube root of 2. -/
noncomputable abbrev α : K := AdjoinRoot.root f

lemma hα : α ^ 3 = 2 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  have h2 : (AdjoinRoot.of f) 2 = (2 : K) := map_ofNat _ 2
  rw [h2] at h
  exact sub_eq_zero.mp h

/-- `1, α, α ^ 2` are linearly independent over the rationals. -/
lemma coords (a b c : ℚ)
    (h : algebraMap ℚ K a + algebraMap ℚ K b * α + algebraMap ℚ K c * α ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp : AdjoinRoot.mk f (C c * X ^ 2 + C b * X + C a) = 0 := by
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    have e : algebraMap ℚ K = AdjoinRoot.of f := AdjoinRoot.algebraMap_eq f
    rw [e] at h
    rw [← h]; ring
  rw [AdjoinRoot.mk_eq_zero] at hp
  have hdeg : (C c * X ^ 2 + C b * X + C a).natDegree < f.natDegree := by
    rw [f_natDegree]
    exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num)
  have hz := eq_zero_of_dvd_of_natDegree_lt hp hdeg
  have h0 := congrArg (fun q => coeff q 0) hz
  have h1 := congrArg (fun q => coeff q 1) hz
  have h2 := congrArg (fun q => coeff q 2) hz
  simp [coeff_X, coeff_C] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-! ### First example: the order `Z + 2 Z[α]` with the basis `1, 2 α, 2 α ^ 2` -/

/-- The order `Z + 2 Z[α]`. -/
noncomputable def O : Subring K where
  carrier := {x | ∃ a b c : ℤ, x = a + b * (2 * α) + c * (2 * α ^ 2)}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    refine ⟨a * a' + 8 * (b * c' + c * b'), a * b' + b * a' + 4 * c * c',
      a * c' + c * a' + 2 * b * b', ?_⟩
    push_cast
    linear_combination (4 * ((b : K) * c' + c * b') + 4 * c * c' * α) * hα
  one_mem' := ⟨1, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨-a, -b, -c, by push_cast; ring⟩

/-- The element `2 α` of the order. -/
noncomputable def v1 : O := ⟨2 * α, 0, 1, 0, by simp⟩

/-- The element `2 α ^ 2` of the order. -/
noncomputable def v2 : O := ⟨2 * α ^ 2, 0, 0, 1, by simp⟩

/-- The family `1, 2 α, 2 α ^ 2`. -/
noncomputable def v : Fin 3 → O := ![1, v1, v2]

lemma v_li : LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hK := congrArg (Subtype.val : O → K) hg
  simp [Fin.sum_univ_three, v, v1, v2] at hK
  obtain ⟨h0, h1, h2⟩ := coords (g 0) (2 * g 1) (2 * g 2) (by
    simp only [map_mul, map_intCast, map_ofNat]
    linear_combination hK)
  have h0' : g 0 = 0 := by exact_mod_cast h0
  have h1' : g 1 = 0 := by
    have : (g 1 : ℚ) = 0 := by linarith
    exact_mod_cast this
  have h2' : g 2 = 0 := by
    have : (g 2 : ℚ) = 0 := by linarith
    exact_mod_cast this
  intro i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact h2'

lemma v_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
  rintro ⟨x, a, b, c, rfl⟩ -
  have hx : (⟨a + b * (2 * α) + c * (2 * α ^ 2), a, b, c, rfl⟩ : O) =
      a • v 0 + b • v 1 + c • v 2 := by
    apply Subtype.ext
    simp [v, v1, v2]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- The basis `1, 2 α, 2 α ^ 2` of the order `Z + 2 Z[α]`. -/
noncomputable def bO : Basis (Fin (2 + 1)) ℤ O := Basis.mk v_li v_span

lemma bO0 : bO 0 = 1 := by simp [bO, v]

lemma bO1 : bO 1 = v1 := by simp [bO, v]

lemma bO2 : bO 2 = v2 := by simp [bO, v]

lemma tab11 : bO 1 * bO 1 = (0 : ℤ) • bO 0 + (0 : ℤ) • bO 1 + (2 : ℤ) • bO 2 := by
  rw [bO0, bO1, bO2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, v1, v2]
  push_cast
  ring

lemma tab12 : bO 1 * bO 2 = (8 : ℤ) • bO 0 + (0 : ℤ) • bO 1 + (0 : ℤ) • bO 2 := by
  rw [bO0, bO1, bO2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, v1, v2]
  push_cast
  linear_combination 4 * hα

lemma tab22 : bO 2 * bO 2 = (0 : ℤ) • bO 0 + (4 : ℤ) • bO 1 + (0 : ℤ) • bO 2 := by
  rw [bO0, bO1, bO2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, v1, v2]
  push_cast
  linear_combination 4 * α * hα

/-- The three discriminants of the first example. -/
lemma first_example :
    Algebra.discr ℤ bO = -1728 ∧
    Algebra.discr ℤ (fun i : Fin 3 => bO 1 ^ (i : ℕ)) = -6912 ∧
    Algebra.discr ℤ (fun i : Fin 3 => bO 2 ^ (i : ℕ)) = -27648 := by
  obtain ⟨h1, h2, h3⟩ := key bO bO0 0 0 2 8 0 0 0 4 0 tab11 tab12 tab22
  have hd : Algebra.discr ℤ bO = -1728 := by rw [h1]; norm_num
  rw [h2, h3, hd]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-! ### Second example (not needed for the disproof): the order `Z[α]` with the basis
`1, 4 α + α ^ 2, 39 α + 10 α ^ 2` -/

/-- The order `Z[α]`. -/
noncomputable def O' : Subring K where
  carrier := {x | ∃ a b c : ℤ, x = a + b * α + c * α ^ 2}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    refine ⟨a * a' + 2 * (b * c' + c * b'), a * b' + b * a' + 2 * c * c',
      a * c' + c * a' + b * b', ?_⟩
    push_cast
    linear_combination (((b : K) * c' + c * b') + c * c' * α) * hα
  one_mem' := ⟨1, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨-a, -b, -c, by push_cast; ring⟩

/-- The element `4 α + α ^ 2` of `Z[α]`. -/
noncomputable def u1 : O' := ⟨4 * α + α ^ 2, 0, 4, 1, by simp⟩

/-- The element `39 α + 10 α ^ 2` of `Z[α]`. -/
noncomputable def u2 : O' := ⟨39 * α + 10 * α ^ 2, 0, 39, 10, by simp⟩

/-- The family `1, 4 α + α ^ 2, 39 α + 10 α ^ 2`. -/
noncomputable def u : Fin 3 → O' := ![1, u1, u2]

lemma u_li : LinearIndependent ℤ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hK := congrArg (Subtype.val : O' → K) hg
  simp [Fin.sum_univ_three, u, u1, u2] at hK
  obtain ⟨h0, h1, h2⟩ := coords (g 0) (4 * g 1 + 39 * g 2) (g 1 + 10 * g 2) (by
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    linear_combination hK)
  have h0' : g 0 = 0 := by exact_mod_cast h0
  have h1' : g 1 = 0 := by
    have : (g 1 : ℚ) = 0 := by linarith
    exact_mod_cast this
  have h2' : g 2 = 0 := by
    have : (g 2 : ℚ) = 0 := by linarith
    exact_mod_cast this
  intro i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact h2'

lemma u_span : ⊤ ≤ Submodule.span ℤ (Set.range u) := by
  rintro ⟨x, a, b, c, rfl⟩ -
  have hx : (⟨a + b * α + c * α ^ 2, a, b, c, rfl⟩ : O') =
      a • u 0 + (10 * b - 39 * c) • u 1 + (-b + 4 * c) • u 2 := by
    have e0 : u 0 = 1 := rfl
    have e1 : u 1 = u1 := rfl
    have e2 : u 2 = u2 := rfl
    rw [e0, e1, e2]
    apply Subtype.ext
    simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
      Subring.coe_one, u1, u2]
    push_cast
    ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- The basis `1, 4 α + α ^ 2, 39 α + 10 α ^ 2` of the order `Z[α]`. -/
noncomputable def bO' : Basis (Fin (2 + 1)) ℤ O' := Basis.mk u_li u_span

lemma bO'0 : bO' 0 = 1 := by simp [bO', u]

lemma bO'1 : bO' 1 = u1 := by simp [bO', u]

lemma bO'2 : bO' 2 = u2 := by simp [bO', u]

lemma tab'11 : bO' 1 * bO' 1 = (16 : ℤ) • bO' 0 + (-604 : ℤ) • bO' 1 + (62 : ℤ) • bO' 2 := by
  rw [bO'0, bO'1, bO'2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, u1, u2]
  push_cast
  linear_combination (8 + α) * hα

lemma tab'12 : bO' 1 * bO' 2 = (158 : ℤ) • bO' 0 + (-5884 : ℤ) • bO' 1 + (604 : ℤ) • bO' 2 := by
  rw [bO'0, bO'1, bO'2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, u1, u2]
  push_cast
  linear_combination (79 + 10 * α) * hα

lemma tab'22 :
    bO' 2 * bO' 2 = (1560 : ℤ) • bO' 0 + (-57319 : ℤ) • bO' 1 + (5884 : ℤ) • bO' 2 := by
  rw [bO'0, bO'1, bO'2]
  apply Subtype.ext
  simp only [zsmul_eq_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_one, u1, u2]
  push_cast
  linear_combination (780 + 100 * α) * hα

/-- The equation of the question also fails for the order `Z[α]` with the integral basis
`1, 4 α + α ^ 2, 39 α + 10 α ^ 2`: the discriminant is `-108` and the discriminants of the two
basis elements are `-108 * 62 ^ 2` and `-108 * 57319 ^ 2`, with `31` dividing `62` and `57319`. -/
lemma second_example :
    Algebra.discr ℤ bO' = -108 ∧
    Algebra.discr ℤ (fun i : Fin 3 => bO' 1 ^ (i : ℕ)) = -108 * 62 ^ 2 ∧
    Algebra.discr ℤ (fun i : Fin 3 => bO' 2 ^ (i : ℕ)) = -108 * 57319 ^ 2 ∧
    (Algebra.discr ℤ bO').natAbs ≠
      Finset.univ.gcd fun j : Fin 2 =>
        (Algebra.discr ℤ fun i : Fin (2 + 1) => bO' j.succ ^ (i : ℕ)).natAbs := by
  obtain ⟨h1, h2, h3⟩ :=
    key bO' bO'0 16 (-604) 62 158 (-5884) 604 1560 (-57319) 5884 tab'11 tab'12 tab'22
  have hd : Algebra.discr ℤ bO' = -108 := by rw [h1]; norm_num
  have e2 : Algebra.discr ℤ (fun i : Fin 3 => bO' 1 ^ (i : ℕ)) = -108 * 62 ^ 2 := by
    rw [h2, hd]; norm_num
  have e3 : Algebra.discr ℤ (fun i : Fin 3 => bO' 2 ^ (i : ℕ)) = -108 * 57319 ^ 2 := by
    rw [h3, hd]; norm_num
  refine ⟨hd, e2, e3, ?_⟩
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.gcd_insert,
    Finset.gcd_singleton]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hd, e2, e3]
  decide

end OMA.P312554

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312554.main) := by
  intro h
  have h' := h OMA.P312554.K 2 OMA.P312554.O OMA.P312554.bO (by norm_num)
    OMA.P312554.finrank_K OMA.P312554.bO0
  obtain ⟨h1, h2, h3⟩ := OMA.P312554.first_example
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.gcd_insert,
    Finset.gcd_singleton] at h'
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h'
  rw [h1, h2, h3] at h'
  revert h'
  decide
