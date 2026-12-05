import OMAStatements.S_mo_396971

open Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator ComplexConjugate BigOperators
namespace OMA.S_mo_396971
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def extendU {n} (U : Mat n) : Mat (n+1) := of
  (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (U i)))

theorem extended_unitary {n} {U : Mat n} (hU : Uᴴ * U = 1) :
    (extendU U)ᴴ * extendU U = 1 := by
  ext i j
  have h := fun i j => congrFun (congrFun hU i) j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [extendU, mul_apply, Fin.sum_univ_succ, one_apply, conjTranspose_apply] at * <;> first | exact h _ _ | exact (Fin.succ_ne_zero _).symm

theorem first_column {n} (B : Mat (n+1)) (a : Fin (n+1) → ℂ)
    (hab : B.charpoly = ∏ i, (X - C (a i))) :
    ∃ Q : Mat (n+1), Qᴴ * Q = 1 ∧ ∀ i, (Qᴴ * B * Q) i 0 = (a 0) * (1 : Mat (n+1)) i 0 := by
  classical
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℂ
  let L := B.toLin b.toBasis b.toBasis
  have ev : Module.End.HasEigenvalue L (a 0) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simp [L, hab, Polynomial.IsRoot, Fin.prod_univ_succ]
  obtain ⟨x,hx,hne⟩ := ev.exists_hasEigenvector
  let v := ((‖x‖ : ℂ)⁻¹) • x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hne]
  have hev : L v = a 0 • v := by
    dsimp only [v]
    rw [map_smul, Module.End.mem_eigenspace_iff.mp hx, smul_comm]
  let vs : Fin (n+1) → EuclideanSpace ℂ (Fin (n+1)) := fun _ => v
  have horth : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict vs) := by
    simp [Set.domRestrict, vs, hv]
  obtain ⟨u,hu⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q : Mat (n+1) := b.toBasis.toMatrix u.toBasis
  have qU : Qᴴ * Q = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (b.toMatrix_orthonormalBasis_mem_unitary u)
  have col : Q.col 0 = ⇑v := by
    change ⇑(u 0) = ⇑v
    rw [hu 0 (by simp)]
  have hv2 : B *ᵥ ⇑v = a 0 • ⇑v := by
    exact congrArg (fun y : EuclideanSpace ℂ (Fin (n+1)) => (⇑y : Fin (n+1) → ℂ)) hev
  refine ⟨Q,qU,fun i => ?_⟩
  have hcol : (Qᴴ * B * Q).col 0 = a 0 • (1 : Mat (n+1)).col 0 := by
    rw [← qU]
    change (Qᴴ * B) *ᵥ Q.col 0 = a 0 • (Qᴴ *ᵥ Q.col 0)
    rw [col, ← mulVec_mulVec, hv2, Matrix.mulVec_smul]
  exact congrFun hcol i

theorem charpoly_tail {n} (T : Mat (n+1)) (z : ℂ)
    (first : ∀ i, T i 0 = z * (1 : Mat (n+1)) i 0) :
    T.charpoly = (X - C z) * (T.submatrix Fin.succ Fin.succ).charpoly := by
  have h0 : T 0 0 = z := by simpa using first 0
  have hz (i : Fin n) : T i.succ 0 = 0 := by simpa [one_apply] using first i.succ
  have hm : T.charmatrix.submatrix Fin.succ Fin.succ = (T.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j
    simp [charmatrix_apply, diagonal_apply]
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero, hz, h0, hm, Matrix.charpoly]

theorem schur {n} (B : Mat n) (a : Fin n → ℂ)
    (hab : B.charpoly = ∏ i, (X - C (a i))) :
    ∃ Q : Mat n, Qᴴ * Q = 1 ∧ (Qᴴ * B * Q).IsUpperTriangular ∧
      ∀ i, (Qᴴ * B * Q) i i = a i := by
  induction n with
  | zero => exact ⟨1,by simp,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Q,hQ,hcol⟩ := first_column B a hab
    let T := Qᴴ * B * Q
    let M := T.submatrix Fin.succ Fin.succ
    have hcop : T.charpoly = B.charpoly := by
      rw [show T = (Qᴴ * B) * Q by rfl, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.mp hQ, one_mul]
    have hm : M.charpoly = ∏ i : Fin n, (X - C (a i.succ)) := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (a 0))
      rw [← charpoly_tail T (a 0) hcol, hcop, hab, Fin.prod_univ_succ]
    obtain ⟨V,hV,ht,hd⟩ := ih M (fun i => a i.succ) hm
    let P := extendU V
    have hp : Pᴴ * P = 1 := extended_unitary hV
    have expand : (Q * P)ᴴ * B * (Q * P) = Pᴴ * T * P := by
      simp only [T, conjTranspose_mul, mul_assoc]
    have hconj (i j : Fin n) : (Pᴴ * T * P) i.succ j.succ = (Vᴴ * M * V) i j := by
      simp [P, extendU, mul_apply, Fin.sum_univ_succ, M, conjTranspose_apply]
    have hfirst (i : Fin (n+1)) : (Pᴴ * T * P) i 0 = (a 0) * (1 : Mat (n+1)) i 0 := by
      have hz (j : Fin (n+1)) : T j 0 = a 0 * (1 : Mat (n+1)) j 0 := hcol j
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [P, extendU, mul_apply, Fin.sum_univ_succ, conjTranspose_apply, hz, one_apply]
    refine ⟨Q * P,?_,?_,?_⟩
    · rw [conjTranspose_mul, mul_assoc, ← mul_assoc Qᴴ, hQ, one_mul, hp]
    · rw [expand]
      intro i j hji
      change j < i at hji
      refine Fin.cases (fun hh => ?_) (fun j hh => ?_) j hji
      · simp [hfirst, one_apply, ne_of_gt hh]
      · cases i using Fin.cases with
        | zero => exact False.elim (by simpa using hh)
        | succ i => exact (hconj i j).trans (ht (by simpa using hh))
    · rw [expand]
      exact Fin.cases (by simpa using hfirst 0) (fun i => (hconj i i).trans (hd i))


theorem column_energy {n} (A : Mat n) (j : Fin n) :
    ∑ i, ‖A i j‖^2 = ((Aᴴ * A) j j).re := by
  simp [mul_apply, conjTranspose_apply, Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self]

theorem row_energy {n} (A : Mat n) (i : Fin n) :
    ∑ j, ‖A i j‖^2 = ((A * Aᴴ) i i).re := by
  simpa [conjTranspose_apply] using column_energy Aᴴ i

theorem weighted_balance {n} (A : Mat n) (h : A * Aᴴ = Aᴴ * A) :
    ∑ i, ∑ j, ((j.val : ℝ) - i.val) * ‖A i j‖^2 = 0 := by
  simp_rw [sub_mul, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  simp_rw [← mul_sum, column_energy, row_energy, h]

theorem column_bound {n} (A : Mat n) (j : Fin n) : ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have e := A.l2_opNorm_mulVec (b j)
  have eb : ‖b j‖ = 1 := b.orthonormal.1 j
  rw [eb, mul_one] at e
  have he := sq_le_sq' (le_trans (neg_nonpos.mpr (norm_nonneg _)) (norm_nonneg _)) e
  rw [EuclideanSpace.norm_sq_eq] at he
  simpa [b, EuclideanSpace.basisFun_apply, Matrix.mulVec_single_one] using he

theorem weight_sum (n : ℕ) : ∑ j : Fin n, ((n : ℝ) - j.val) = (n : ℝ) * (n+1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      add_sub_add_right_eq_sub, ih]
    ring

theorem tri_estimate {n} (A B : Mat n) (b : Fin n → ℂ)
    (hnorm : A * Aᴴ = Aᴴ * A) (ht : B.IsUpperTriangular) (hd : ∀ i, B i i = b i) :
    ∑ i, ∑ j, ‖(A - diagonal b) i j‖^2 ≤
      ((n : ℝ)*(n+1)/2) * ‖A-B‖^2 := by
  have entry (i j : Fin n) :
      ‖(A - diagonal b) i j‖^2 ≤
      ((n : ℝ) - j.val) * ‖(A-B) i j‖^2 + ((j.val : ℝ) - i.val) * ‖A i j‖^2 := by
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rcases lt_trichotomy i j with hij|rfl|hij
    · have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      rw [Matrix.sub_apply, diagonal_apply_ne _ hij.ne, sub_zero]
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-j.val by linarith) (sq_nonneg ‖(A-B) i j‖),
        mul_nonneg (show 0 ≤ (j.val : ℝ)-i.val-1 by linarith) (sq_nonneg ‖A i j‖)]
    · simp only [sub_self, zero_mul, add_zero, Matrix.sub_apply, diagonal_apply_eq, hd]
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-i.val-1 by linarith) (sq_nonneg ‖A i i-b i‖)]
    · simp only [Matrix.sub_apply, diagonal_apply_ne _ hij.ne', ht hij, sub_zero]
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-i.val-1 by linarith) (sq_nonneg ‖A i j‖)]
  have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => entry i j))
  simp_rw [sum_add_distrib] at h
  rw [weighted_balance A hnorm, add_zero] at h
  calc
    _ ≤ _ := h
    _ = ∑ j : Fin n, ((n : ℝ)-j.val)*(∑ i, ‖(A-B) i j‖^2) := by
      rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ j : Fin n, ((n : ℝ)-j.val)*‖A-B‖^2 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (column_bound (A-B) j) (by exact sub_nonneg.mpr (by exact_mod_cast j.isLt.le))
    _ = _ := by rw [← sum_mul, weight_sum]

theorem conjugate_normal {n} (Q A : Mat n) (hQ : Qᴴ * Q = 1)
    (hA : A * Aᴴ = Aᴴ * A) :
    (Qᴴ * A * Q) * (Qᴴ * A * Q)ᴴ = (Qᴴ * A * Q)ᴴ * (Qᴴ * A * Q) := by
  have hQ' := mul_eq_one_comm.mp hQ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  simp only [← mul_assoc Q Qᴴ, hQ', one_mul]
  rw [← mul_assoc A Aᴴ, hA, mul_assoc]

theorem normal_diagonal {n} (A : Mat n) (a : Fin n → ℂ)
    (hA : A * Aᴴ = Aᴴ * A) (ht : A.IsUpperTriangular) (hd : ∀ i, A i i = a i) :
    A = diagonal a := by
  have h := tri_estimate A A a hA ht hd
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  ext i j
  have hc : ‖(A - diagonal a) i j‖ ^ 2 ≤ ∑ k, ∑ l, ‖(A - diagonal a) k l‖ ^ 2 :=
    (single_le_sum (f := fun l => ‖(A - diagonal a) i l‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg fun l _ => sq_nonneg ‖(A - diagonal a) k l‖) (mem_univ i))
  have hv : ‖(A - diagonal a) i j‖ = 0 := by nlinarith [norm_nonneg ((A-diagonal a) i j)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hv)


theorem match_cost {n} (U : Mat n) (hU : Uᴴ * U = 1) (c : Fin n → Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, c i (σ i) ≤ ∑ i, ∑ j, ‖U i j‖^2 * c i j := by
  classical
  let W : Matrix (Fin n) (Fin n) ℝ := of fun i j => ‖U i j‖^2
  have hW : W ∈ doublyStochastic ℝ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · simpa [W, row_energy, mul_eq_one_comm.mp hU]
    · simpa [W, column_energy, hU]
  obtain ⟨w,hp,hs,hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hW
  let cost (σ : Equiv.Perm (Fin n)) := ∑ i, c i (σ i)
  obtain ⟨σ,_,hm⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨σ,?_⟩
  have hv (i j : Fin n) : W i j = ∑ τ, w τ * (τ.permMatrix ℝ) i j := by
    rw [← hw]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  have hperm (τ : Equiv.Perm (Fin n)) (i : Fin n) :
      ∑ j, w τ * (τ.permMatrix ℝ) i j * c i j = w τ * c i (τ i) := by
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, mul_ite, ite_mul]
  calc
    cost σ = ∑ τ, w τ * cost σ := by rw [← sum_mul,hs,one_mul]
    _ ≤ ∑ τ, w τ * cost τ := sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (hm τ (mem_univ τ)) (hp τ)
    _ = ∑ i, ∑ j, W i j * c i j := by
      calc
        _ = ∑ τ, ∑ i, w τ * c i (τ i) := by simp only [cost, mul_sum]
        _ = ∑ i, ∑ τ, w τ * c i (τ i) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro i _
          simp_rw [hv, sum_mul]
          rw [sum_comm (f := fun j τ => w τ * (Equiv.Perm.permMatrix ℝ τ) i j * c i j)]
          simp_rw [hperm]
    _ = _ := rfl

theorem weighted_cost {n} (A Q U : Mat n) (a b : Fin n → ℂ)
    (hQ : Qᴴ * Q = 1) (hU : Uᴴ * U = 1) (hA : Uᴴ * A * U = diagonal a) :
    ∑ i, ∑ j, ‖(Uᴴ * Q) i j‖^2 * ‖a i - b j‖^2 =
    ∑ i, ∑ j, ‖(Qᴴ * A * Q - diagonal b) i j‖^2 := by
  let V := Uᴴ * Q
  let R := Qᴴ * A * Q - diagonal b
  have hv : Vᴴ * V = 1 := by
    simp [V, conjTranspose_mul, mul_assoc, ← mul_assoc U Uᴴ, mul_eq_one_comm.mp hU, hQ]
  have ident : V * R = diagonal a * V - V * diagonal b := by
    dsimp only [V,R]
    rw [mul_sub, ← hA]
    congr 1
    simp only [mul_assoc, ← mul_assoc Q Qᴴ, ← mul_assoc U Uᴴ,
      mul_eq_one_comm.mp hQ, mul_eq_one_comm.mp hU, one_mul]
  have he (i j : Fin n) : ‖(V * R) i j‖^2 = ‖(Uᴴ * Q) i j‖^2 * ‖a i - b j‖^2 := by
    rw [ident, Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (a i), ← mul_sub, norm_mul, mul_pow]
  simp_rw [← he]
  rw [sum_comm, sum_comm (f := fun i j : Fin n => ‖(Qᴴ * A * Q - diagonal b) i j‖^2)]
  apply sum_congr rfl
  intro j _
  change ∑ i, ‖(V * R) i j‖^2 = ∑ i, ‖R i j‖^2
  rw [column_energy, column_energy, conjTranspose_mul, mul_assoc, ← mul_assoc Vᴴ, hv, one_mul]

end OMA.S_mo_396971

open OMA.S_mo_396971 in
theorem OMA.solution : type_of% @OMA.S_mo_396971.main := by
  classical
  refine ⟨fun n => Real.sqrt ((n : ℝ)*(n+1)/2), by norm_num, ?_, ?_⟩
  · intro n hn
    apply (Real.sqrt_lt' (by positivity)).mpr
    have hh : (1 : ℝ) < n := by exact_mod_cast hn
    nlinarith [mul_pos (show 0 < (n : ℝ) by linarith) (sub_pos.mpr hh)]
  · intro n hn A B hnormal a b ha hb
    obtain ⟨U,hU,htri,hdiag⟩ := schur A a ha
    obtain ⟨Q,hQ,ht,hd⟩ := schur B b hb
    have hA := normal_diagonal _ a (conjugate_normal U A hU hnormal) htri hdiag
    have hcost := tri_estimate (Qᴴ * A * Q) (Qᴴ * B * Q) b (conjugate_normal Q A hQ hnormal) ht hd
    have normeq : ‖Qᴴ * A * Q - Qᴴ * B * Q‖ = ‖A-B‖ := by
      rw [← sub_mul, ← mul_sub]
      have hu : Q ∈ unitary (Mat n) := Matrix.mem_unitaryGroup_iff'.mpr hQ
      rw [CStarRing.norm_mul_mem_unitary _ hu]
      exact CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)
    rw [normeq, ← weighted_cost A Q U a b hQ hU hA] at hcost
    have huv : (Uᴴ * Q)ᴴ * (Uᴴ * Q) = 1 := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc U Uᴴ,
        mul_eq_one_comm.mp hU, one_mul, hQ]
    obtain ⟨σ,hs⟩ := match_cost (Uᴴ * Q) huv (fun i j => ‖a i-b j‖^2)
    refine ⟨σ,fun i => ?_⟩
    have hi := single_le_sum (f := fun j => ‖a j - b (σ j)‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have := (hi.trans hs).trans hcost
    have hr : 0 ≤ (n : ℝ)*(n+1)/2 := by positivity
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hr] using this

