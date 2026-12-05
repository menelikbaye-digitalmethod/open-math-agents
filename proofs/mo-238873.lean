import OMAStatements.S_mo_238873
import Mathlib

-- Disproof at n = 6: an explicit sum of nine hermitian squares equals the form of A6, yet pairing
-- with the rank-3 correlation matrix Vm^T Vm gives -6/25 for A6 and >= 0 for any B^T B + D.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_238873
open OMA.S_mo_238873 Matrix

/-- The real group algebra of `ℤ^6`. -/
abbrev RG := MonoidAlgebra ℝ (FreeAb 6)

/-- The involution as an algebra map. -/
noncomputable def φ : RG →ₐ[ℝ] RG :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (invMonoidHom (α := FreeAb 6))

lemma invol_eq (f : RG) : invol f = φ f := rfl

lemma hxy (i : Fin 6) : gen i * φ (gen i) = 1 := by
  rw [← invol_eq]
  simp only [gen, invol, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
  rfl

lemma sq_term (r : ℝ) (hr : 0 ≤ r) (u : RG) :
    invol (Real.sqrt r • u) * (Real.sqrt r • u) = algebraMap ℝ RG r * (φ u * u) := by
  rw [invol_eq, map_smul, smul_mul_smul_comm, Real.mul_self_sqrt hr, Algebra.smul_def]

lemma combine {R : Type*} [CommRing R] (a Z : Fin 9 → R) (E : Fin 9 → R) (M b L : R)
    (hb : b * M = 1) (hk : ∀ k, M * a k = E k) (hkey : ∑ k, E k * Z k = M * L) :
    ∑ k, a k * Z k = L := by
  calc ∑ k, a k * Z k = b * (M * ∑ k, a k * Z k) := by rw [← mul_assoc, hb, one_mul]
    _ = b * (M * L) := by
      rw [Finset.mul_sum, ← hkey]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hk]
    _ = L := by rw [← mul_assoc, hb, one_mul]

/-- The counterexample matrix. -/
def A6 : Matrix (Fin 6) (Fin 6) ℝ := !![24, 3, 3, -11, 11, -17; 3, 24, 3, -17, -11, 11; 3, 3, 24,
    11, -17, -11; -11, -17, 11, 24, -8, -8; 11, -11, -17, -8, 24, -8; -17, 11, -11, -8, -8, 24]

/-- The nine polynomials whose hermitian squares (with weights `ev`) sum to the form of `A6`. -/
noncomputable def uv : Fin 9 → RG := ![
    20 * (gen 0 * gen 1) - 4 * (gen 0 * gen 2) - 17 * (gen 0 * gen 3) + 6 * (gen 0 * gen 5) - 4 *
        (gen 1 * gen 2) - 11 * (gen 1 * gen 3) + 5 * (gen 1 * gen 4),
    96 * (gen 0 * gen 2) + 8 * (gen 0 * gen 3) - 49 * (gen 0 * gen 5) - 24 * (gen 1 * gen 2) - 11 *
        (gen 1 * gen 3) + 5 * (gen 1 * gen 4) + 30 * (gen 2 * gen 4) - 85 * (gen 2 * gen 5),
    29 * (gen 0 * gen 3) - 25 * (gen 0 * gen 5) - 36 * (gen 1 * gen 2) - 26 * (gen 1 * gen 3) + 50 *
        (gen 1 * gen 4) - 6 * (gen 2 * gen 4) + 17 * (gen 2 * gen 5),
    2229 * (gen 0 * gen 5) - 3560 * (gen 1 * gen 2) + 287 * (gen 1 * gen 3) + 2415 * (gen 1 * gen 4)
        + 2442 * (gen 2 * gen 4) - 423 * (gen 2 * gen 5),
    18164 * (gen 1 * gen 2) + 2350 * (gen 1 * gen 3) - 14313 * (gen 1 * gen 4) - 13191 * (gen 2 *
        gen 4) + 3969 * (gen 2 * gen 5),
    23424 * (gen 1 * gen 3) - 8211 * (gen 1 * gen 4) + 6049 * (gen 2 * gen 4) - 7715 * (gen 2 * gen
        5),
    4961 * (gen 1 * gen 4) + 4197 * (gen 2 * gen 4) + 657 * (gen 2 * gen 5),
    3065 * (gen 2 * gen 4) - 889 * (gen 2 * gen 5),
    1 * (gen 2 * gen 5)]

/-- The weights. -/
noncomputable def ev : Fin 9 → ℝ := ![1 / 20, 1 / 480, 1 / 348, 1 / 2068512, 1 / 40487556, 1 /
    212736768, 1 / 77470976, 7 / 45616395, 721 / 3065]

/-- The weights times `69699405610359824640`. -/
def Ev : Fin 9 → ℕ := ![3484970280517991232, 145207095021582968, 200285648305631680, 33695432083720,
    1721501925440, 327632154355, 899684103765, 10695624660224, 16395847127265720576]

/-- The witnesses `h_k = sqrt (ev k) * uv k`. -/
noncomputable def hv : Fin 9 → RG := fun k => Real.sqrt (ev k) • uv k

lemma hkey : ∑ k, ((Ev k : ℕ) : RG) * (φ (uv k) * uv k) =
    (69699405610359824640 : RG) * ∑ i, ∑ j, A6 i j • (invol (gen i) * gen j) := by
  simp only [Fin.sum_univ_six]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [uv, Ev, A6, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  simp only [invol_eq, Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_ofNat,
    Nat.cast_ofNat, one_mul]
  linear_combination (1393988112207196492800 * (gen 1 * φ (gen 1)) - 278797622441439298560 * (gen 1
      * φ (gen 2)) - 1184889895376117018880 * (gen 1 * φ (gen 3)) + 418196433662158947840 * (gen 1 *
      φ (gen 5)) - 278797622441439298560 * (gen 2 * φ (gen 1)) + 1393988112207196492800 * (gen 2 * φ
      (gen 2)) + 348497028051799123200 * (gen 2 * φ (gen 3)) - 766693461713958071040 * (gen 2 * φ
      (gen 5)) - 1184889895376117018880 * (gen 3 * φ (gen 1)) + 348497028051799123200 * (gen 3 * φ
      (gen 2)) + 1184889895376117018880 * (gen 3 * φ (gen 3)) - 557595244882878597120 * (gen 3 * φ
      (gen 5)) + 418196433662158947840 * (gen 5 * φ (gen 1)) - 766693461713958071040 * (gen 5 * φ
      (gen 2)) - 557595244882878597120 * (gen 5 * φ (gen 3)) + 766693461713958071040 * (gen 5 * φ
      (gen 5)) - 1672785734648635791360 * (1)) * hxy 0 + (-(278797622441439298560 * (gen 0 * φ (gen
      2))) - 766693461713958071040 * (gen 0 * φ (gen 3)) + 348497028051799123200 * (gen 0 * φ (gen
      4)) - 278797622441439298560 * (gen 2 * φ (gen 0)) + 1393988112207196492800 * (gen 2 * φ (gen
      2)) + 418196433662158947840 * (gen 2 * φ (gen 3)) - 1184889895376117018880 * (gen 2 * φ (gen
      4)) - 766693461713958071040 * (gen 3 * φ (gen 0)) + 418196433662158947840 * (gen 3 * φ (gen
      2)) + 766693461713958071040 * (gen 3 * φ (gen 3)) - 557595244882878597120 * (gen 3 * φ (gen
      4)) + 348497028051799123200 * (gen 4 * φ (gen 0)) - 1184889895376117018880 * (gen 4 * φ (gen
      2)) - 557595244882878597120 * (gen 4 * φ (gen 3)) + 1184889895376117018880 * (gen 4 * φ (gen
      4)) - 278797622441439298560 * (1)) * hxy 1 + (-(278797622441439298560 * (gen 0 * φ (gen 1))) +
      418196433662158947840 * (gen 0 * φ (gen 4)) - 1184889895376117018880 * (gen 0 * φ (gen 5)) -
      278797622441439298560 * (gen 1 * φ (gen 0)) - 766693461713958071040 * (gen 1 * φ (gen 4)) +
      348497028051799123200 * (gen 1 * φ (gen 5)) + 418196433662158947840 * (gen 4 * φ (gen 0)) -
      766693461713958071040 * (gen 4 * φ (gen 1)) + 766693461713958071040 * (gen 4 * φ (gen 4)) -
      557595244882878597120 * (gen 4 * φ (gen 5)) - 1184889895376117018880 * (gen 5 * φ (gen 0)) +
      348497028051799123200 * (gen 5 * φ (gen 1)) - 557595244882878597120 * (gen 5 * φ (gen 4)) +
      1184889895376117018880 * (gen 5 * φ (gen 5)) + 1115190489765757194240 * (1)) * hxy 2 +
      (487895839272518772480 * (gen 0 * φ (gen 1)) + 487895839272518772480 * (gen 1 * φ (gen 0)) +
      278797622441439298560 * (1)) * hxy 3 + (487895839272518772480 * (gen 1 * φ (gen 2)) +
      487895839272518772480 * (gen 2 * φ (gen 1)) + 278797622441439298560 * (1)) * hxy 4 +
      (487895839272518772480 * (gen 0 * φ (gen 2)) + 487895839272518772480 * (gen 2 * φ (gen 0)) +
      278797622441439298560 * (1)) * hxy 5

lemma sos_identity : ∑ i, ∑ j, A6 i j • (invol (gen i) * gen j) = ∑ k, invol (hv k) * hv k := by
  have hev : ∀ k, 0 ≤ ev k := by
    intro k; fin_cases k <;> norm_num [ev]
  have hsum : ∑ k, invol (hv k) * hv k = ∑ k, algebraMap ℝ RG (ev k) * (φ (uv k) * uv k) :=
    Finset.sum_congr rfl fun k _ => sq_term (ev k) (hev k) (uv k)
  rw [hsum]
  symm
  refine combine _ _ (fun k => ((Ev k : ℕ) : RG)) (69699405610359824640 : RG) (algebraMap ℝ RG (1 /
      69699405610359824640)) _
    ?_ ?_ hkey
  · rw [show (69699405610359824640 : RG) = algebraMap ℝ RG 69699405610359824640 from (map_ofNat _
      _).symm, ← map_mul,
      ← map_one (algebraMap ℝ RG)]
    congr 1
    norm_num
  · intro k
    rw [show (69699405610359824640 : RG) = algebraMap ℝ RG 69699405610359824640 from (map_ofNat _
        _).symm, ← map_mul,
      show ((Ev k : ℕ) : RG) = algebraMap ℝ RG (Ev k : ℕ) from (map_natCast _ _).symm]
    congr 1
    fin_cases k <;> norm_num [ev, Ev]

/-- The rank-3 configuration: six unit vectors in `ℝ^3` (the columns). -/
noncomputable def Vm : Matrix (Fin 3) (Fin 6) ℝ := !![1, 0, 0, 3 / 5, 0, 4 / 5; 0, 1, 0, 4 / 5, 3 /
    5, 0;
  0, 0, 1, 0, 4 / 5, 3 / 5]

lemma gram_pair (V : Matrix (Fin 3) (Fin 6) ℝ) (B : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ i, ∑ j, (Bᵀ * B) i j * (Vᵀ * V) i j = ∑ k, ∑ l, (∑ i, B k i * V l i) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

lemma A_pair : ∑ i, ∑ j, A6 i j * (Vmᵀ * Vm) i j = -6 / 25 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, A6,
    Vm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  norm_num

lemma D_pair (D : Matrix (Fin 6) (Fin 6) ℝ) (hD : D.IsDiag) (htr : D.trace = 0) :
    ∑ i, ∑ j, D i j * (Vmᵀ * Vm) i j = 0 := by
  have h1 : ∀ i, ∑ j, D i j * (Vmᵀ * Vm) i j = D i i := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hD (Ne.symm hj), zero_mul])
      (by simp)]
    have : (Vmᵀ * Vm) i i = 1 := by
      fin_cases i <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, Vm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one] <;> norm_num
    rw [this, mul_one]
  simp only [h1]
  exact htr

lemma A6_symm : A6.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [A6]

theorem solution : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    (∃ (N : ℕ) (h : Fin N → MonoidAlgebra ℝ (FreeAb n)),
      ∑ i, ∑ j, A i j • (invol (gen i) * gen j) = ∑ k, invol (h k) * h k) →
    ∃ B D : Matrix (Fin n) (Fin n) ℝ, D.IsDiag ∧ D.trace = 0 ∧ A = Bᵀ * B + D) := by
  intro H
  obtain ⟨B, D, hD, htr, hA⟩ := H 6 A6 A6_symm ⟨9, hv, sos_identity⟩
  have h1 := A_pair
  rw [hA] at h1
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib] at h1
  rw [D_pair D hD htr, gram_pair] at h1
  have : 0 ≤ ∑ k, ∑ l, (∑ i, B k i * Vm l i) ^ 2 := by positivity
  linarith

end OMA.P_mo_238873

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238873.main) := OMA.P_mo_238873.solution
