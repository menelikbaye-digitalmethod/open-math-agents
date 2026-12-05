import OMAStatements.S_mo_302001

/-!
# Proof of MathOverflow 302001

We prove `OMA.S_mo_302001.main`: for `M : Matrix (Fin n) (Fin n) ℝ` and `N : Matrix (Fin n) (Fin m) ℝ`
with `N ≠ 0`, if `E = {X | rho (M - N * X) < 1}` is nonempty, then
`closure E = {X | rho (M - N * X) ≤ 1}`.
-/

namespace OMA.Mo302001

open Matrix Polynomial Topology

section SpectralChar

lemma rho_lt_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_302001.rho A < 1 ↔
      ∀ z : ℂ, Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z → ‖z‖ < 1 := by
  rw [OMA.S_mo_302001.rho, spectralRadius]
  have hfin : (spectrum ℂ (A.map (algebraMap ℝ ℂ))).Finite := Matrix.finite_spectrum _
  have hmem : ∀ z : ℂ, z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z := by
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  constructor
  · intro h z hz
    have hle : (‖z‖₊ : ENNReal) ≤ ⨆ k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖k‖₊ : ENNReal) :=
      le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) z ((hmem z).mpr hz)
    have hlt : (‖z‖₊ : ENNReal) < 1 := hle.trans_lt h
    exact_mod_cast hlt
  · intro h
    let S := hfin.toFinset
    have hsup : (⨆ k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖k‖₊ : ENNReal)) =
        S.sup (fun k => (‖k‖₊ : ENNReal)) := by
      apply le_antisymm
      · refine iSup₂_le fun k hk => ?_
        exact Finset.le_sup (f := fun k => (‖k‖₊ : ENNReal)) (hfin.mem_toFinset.mpr hk)
      · refine Finset.sup_le fun k hk => ?_
        exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) k (hfin.mem_toFinset.mp hk)
    rw [hsup, Finset.sup_lt_iff (by norm_num : (0 : ENNReal) < 1)]
    intro k hk
    have hk' := h k ((hmem k).mp (hfin.mem_toFinset.mp hk))
    exact_mod_cast hk'

lemma rho_le_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_302001.rho A ≤ 1 ↔
      ∀ z : ℂ, Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z → ‖z‖ ≤ 1 := by
  rw [OMA.S_mo_302001.rho, spectralRadius]
  have hmem : ∀ z : ℂ, z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z := by
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  constructor
  · intro h z hz
    have hle : (‖z‖₊ : ENNReal) ≤ ⨆ k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖k‖₊ : ENNReal) :=
      le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) z ((hmem z).mpr hz)
    have hle1 : (‖z‖₊ : ENNReal) ≤ 1 := hle.trans h
    exact_mod_cast hle1
  · intro h
    refine iSup₂_le fun k hk => ?_
    have hk' := h k ((hmem k).mp hk)
    exact_mod_cast hk'

private lemma continuous_prod_linear_coeff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    Continuous (fun r : Fin n → ℂ => (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k) := by
  induction s using Finset.induction generalizing k with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun r : Fin n → ℂ =>
        (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))).coeff k) =
        fun r : Fin n → ℂ =>
          (if k = 0 then 0 else (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (k - 1)) -
            r a * (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k := by
      ext r
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [heq]
    refine Continuous.sub ?_ ((continuous_apply a).mul (ih k))
    cases k with
    | zero => simp [continuous_const]
    | succ k => simpa using ih k

private lemma continuous_prod_matrix_coeff {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ[X])
    (hf : ∀ i k, Continuous (fun A => (f i A).coeff k)) (k : ℕ) :
    Continuous (fun A => (∏ i ∈ s, f i A).coeff k) := by
  induction s using Finset.induction generalizing k with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun A => (∏ i ∈ insert a s, f i A).coeff k) =
        fun A => ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal k,
          (f a A).coeff xy.1 * (∏ j ∈ s, f j A).coeff xy.2 := by
      ext A
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    refine continuous_finsetSum _ fun xy _ => (hf a xy.1).mul (ih xy.2)

private lemma continuous_charpoly_coeff {n : ℕ} (k : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.charpoly.coeff k) := by
  have heq : (fun A : Matrix (Fin n) (Fin n) ℝ => A.charpoly.coeff k) =
      fun A => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin n, (A.charmatrix (σ i) i)).coeff k := by
    ext A
    rw [Matrix.charpoly, Matrix.det_apply']
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hC : ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      simp
    rw [hC, Polynomial.coeff_C_mul]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_prod_matrix_coeff Finset.univ (fun i A => A.charmatrix (σ i) i) ?_ k
  intro i m
  have : (fun A : Matrix (Fin n) (Fin n) ℝ => (A.charmatrix (σ i) i).coeff m) =
      fun A => (if σ i = i then (Polynomial.X : ℝ[X]).coeff m else 0) -
        (if m = 0 then A (σ i) i else 0) := by
    ext A
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Polynomial.coeff_sub]
    congr 1
    · split_ifs <;> simp
    · split_ifs with hm
      · simp [hm]
      · simp [Polynomial.coeff_C, hm]
  rw [this]
  refine continuous_const.sub ?_
  split_ifs
  · exact (continuous_apply i).comp (continuous_apply (σ i))
  · exact continuous_const

lemma isClosed_rho_le_one {n : ℕ} :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | OMA.S_mo_302001.rho A ≤ 1} := by
  let D : Set (Fin n → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  let polyCoeffs : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun r k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).coeff k
  have hpc : Continuous polyCoeffs := continuous_pi fun k => continuous_prod_linear_coeff Finset.univ k
  have hK : IsClosed (polyCoeffs '' D) := (hD.image hpc).isClosed
  let charCoeffs : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℂ) :=
    fun A k => algebraMap ℝ ℂ (A.charpoly.coeff k)
  have hcc : Continuous charCoeffs := continuous_pi fun k =>
    Complex.continuous_ofReal.comp (continuous_charpoly_coeff k)
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | OMA.S_mo_302001.rho A ≤ 1} = charCoeffs ⁻¹' (polyCoeffs '' D) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    rw [rho_le_one_iff]
    constructor
    · intro h
      let P : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
      have hP_monic : P.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
      have hP_deg : P.natDegree = n := by
        rw [Polynomial.Monic.natDegree_map A.charpoly_monic, Matrix.charpoly_natDegree_eq_dim,
          Fintype.card_fin]
      have hP_splits : P.Splits := IsAlgClosed.splits P
      have hcard : P.roots.card = n := by
        rw [← hP_splits.natDegree_eq_card_roots, hP_deg]
      let r : Fin n → ℂ := fun i => P.roots.toList[i.1]'(by simp [hcard])
      refine ⟨r, fun i _ => ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        apply h
        rw [← Polynomial.mem_roots hP_monic.ne_zero]
        rw [← Multiset.mem_toList]
        exact List.getElem_mem _
      · have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) = P := by
          have h1 : P = Multiset.prod (P.roots.map fun a => Polynomial.X - Polynomial.C a) :=
            hP_splits.eq_prod_roots_of_monic hP_monic
          rw [h1, ← Multiset.coe_toList P.roots, Multiset.map_coe, Multiset.prod_coe,
            ← Fin.prod_univ_getElem]
          have hlen : (List.map (fun a => Polynomial.X - Polynomial.C a) P.roots.toList).length = n := by
            simp [hcard]
          refine (Fintype.prod_equiv (finCongr hlen) _
            (fun i : Fin n => Polynomial.X - Polynomial.C (r i)) fun i => ?_).symm
          simp [r]
        ext k
        simp only [polyCoeffs, charCoeffs, hprod, P, Polynomial.coeff_map]
    · rintro ⟨r, hrD, hr_eq⟩ z hz
      let P : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
      let Q : ℂ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
      have hP_monic : P.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
      have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
      have hP_deg : P.natDegree = n := by
        rw [Polynomial.Monic.natDegree_map A.charpoly_monic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hQ_deg : Q.natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)]
        simp
      have hPQ : P = Q := by
        ext k
        rcases lt_trichotomy k n with hk | hk | hk
        · have := congrFun hr_eq ⟨k, hk⟩
          simpa [polyCoeffs, charCoeffs, P, Q] using this.symm
        · have h1 : P.coeff n = 1 := by
            rw [← hP_deg, Polynomial.coeff_natDegree, hP_monic.leadingCoeff]
          have h2 : Q.coeff n = 1 := by
            rw [← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff]
          rw [hk, h1, h2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hk),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.symm ▸ hk)]
      change P.IsRoot z at hz
      rw [hPQ] at hz
      rw [Polynomial.IsRoot, Polynomial.eval_prod] at hz
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hz
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      rw [hi]
      simpa [Metric.mem_closedBall, dist_zero_right] using hrD i (Set.mem_univ i)
  rw [heq]
  exact hK.preimage hcc

end SpectralChar

section Controllability

def AllRootsInOpenDisk (P : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.IsRoot (P.map (algebraMap ℝ ℂ)) z → ‖z‖ < 1

def AllRootsInClosedDisk (P : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.IsRoot (P.map (algebraMap ℝ ℂ)) z → ‖z‖ ≤ 1

lemma allRootsInOpenDisk_mul {P Q : ℝ[X]} (hP : AllRootsInOpenDisk P) (hQ : AllRootsInOpenDisk Q) :
    AllRootsInOpenDisk (P * Q) := by
  intro z hz
  rw [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

lemma allRootsInClosedDisk_of_dvd {P Q : ℝ[X]} (hQ : Q ≠ 0) (hdvd : P ∣ Q)
    (hAll : AllRootsInClosedDisk Q) : AllRootsInClosedDisk P := by
  intro z hz
  obtain ⟨R, rfl⟩ := hdvd
  apply hAll z
  rw [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, hz.eq_zero, zero_mul]

lemma allRootsInOpenDisk_of_dvd {P Q : ℝ[X]} (hdvd : P ∣ Q)
    (hAll : AllRootsInOpenDisk Q) : AllRootsInOpenDisk P := by
  intro z hz
  obtain ⟨R, rfl⟩ := hdvd
  apply hAll z
  rw [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, hz.eq_zero, zero_mul]

lemma allRootsInOpenDisk_le_closed {P : ℝ[X]} (h : AllRootsInOpenDisk P) :
    AllRootsInClosedDisk P :=
  fun z hz => (h z hz).le

lemma charpoly_eq_mul_of_invariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : Module.End ℝ V) (U : Submodule ℝ V)
    (hU : ∀ x ∈ U, A x ∈ U) :
    A.charpoly = (U.mapQ U A (fun x hx => hU x hx)).charpoly * (A.restrict hU).charpoly := by
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hWU : IsCompl W U := hUW.symm
  let e : (W × U) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl W U hWU
  let q : W ≃ₗ[ℝ] V ⧸ U := (U.quotientEquivOfIsCompl W hUW).symm
  let bW := Module.finBasis ℝ W
  let bU := Module.finBasis ℝ U
  let b := bW.prod bU
  have hchar : A.charpoly = (LinearMap.toMatrix b b (e.symm.conj A)).charpoly := by
    rw [LinearMap.charpoly_toMatrix, LinearEquiv.charpoly_conj]
  rw [hchar]
  let A_blk := e.symm.conj A
  have h12 : ∀ (i : Fin (Module.finrank ℝ W)) (j : Fin (Module.finrank ℝ U)),
      LinearMap.toMatrix b b A_blk (Sum.inl i) (Sum.inr j) = 0 := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, A_blk, LinearEquiv.conj_apply]
    have hej : e (0, bU j) = ((bU j : U) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hmem : A ((bU j : U) : V) ∈ U := hU _ (bU j).2
    have hfst : (e.symm (A ((bU j : U) : V))).1 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero W U hWU).mpr hmem
    simp [hej, hfst]
  have h11 : ∀ (i j : Fin (Module.finrank ℝ W)),
      LinearMap.toMatrix b b A_blk (Sum.inl i) (Sum.inl j) =
        LinearMap.toMatrix (bW.map q) (bW.map q) (U.mapQ U A (fun x hx => hU x hx)) i j := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Module.Basis.map_apply, Module.Basis.map_repr,
      A_blk, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have hej : e (bW j, 0) = ((bW j : W) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hej]
    set y := A ((bW j : W) : V)
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    have hsplit : y = ((e.symm y).1 : V) + ((e.symm y).2 : V) := by
      conv_lhs => rw [← hy]
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hmkQ : U.mkQ y = U.mkQ ((e.symm y).1 : V) := by
      conv_lhs => rw [hsplit]
      simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (e.symm y).2.2]
    have hq_apply : ∀ w : W, q w = U.mkQ (w : V) := by
      intro w
      rfl
    have hmapQ : U.mapQ U A (fun x hx => hU x hx) (q (bW j)) = q (e.symm y).1 := by
      rw [hq_apply, hq_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
      simpa [Submodule.mkQ_apply] using hmkQ
    rw [hmapQ]
    simp [LinearEquiv.trans_apply, q.symm_apply_apply, Module.Basis.prod_repr_inl]
  have h22 : ∀ (i j : Fin (Module.finrank ℝ U)),
      LinearMap.toMatrix b b A_blk (Sum.inr i) (Sum.inr j) =
        LinearMap.toMatrix bU bU (A.restrict hU) i j := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, A_blk, LinearEquiv.conj_apply, LinearEquiv.symm_symm,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hej : e (0, bU j) = ((bU j : U) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hej]
    have hres : e.symm (A ((bU j : U) : V)) = (0, (A.restrict hU) (bU j)) := by
      rw [e.symm_apply_eq]
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hres]
    simp [Module.Basis.prod_repr_inr]
  let M₁₁ := LinearMap.toMatrix (bW.map q) (bW.map q) (U.mapQ U A (fun x hx => hU x hx))
  let M₂₁ : Matrix (Fin (Module.finrank ℝ U)) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun i j => LinearMap.toMatrix b b A_blk (Sum.inr i) (Sum.inl j)
  let M₂₂ := LinearMap.toMatrix bU bU (A.restrict hU)
  have hmat : LinearMap.toMatrix b b A_blk = Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
    ext (i | i) (j | j)
    · exact h11 i j
    · exact h12 i j
    · rfl
    · exact h22 i j
  rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

def Controllable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    (A : Module.End ℝ V) (B : U →ₗ[ℝ] V) : Prop :=
  ∀ p : Submodule ℝ V, (∀ x ∈ p, A x ∈ p) → LinearMap.range B ≤ p → p = ⊤

lemma controllable_sub {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {A : Module.End ℝ V} {B : U →ₗ[ℝ] V} (hAB : Controllable A B) (K : V →ₗ[ℝ] U) :
    Controllable (A - B.comp K) B := by
  intro p hp hB
  apply hAB p
  · intro x hx
    have h1 : (A - B.comp K) x ∈ p := hp x hx
    have h2 : B (K x) ∈ p := hB ⟨K x, rfl⟩
    simpa [sub_add_cancel] using p.add_mem h1 h2
  · exact hB

lemma controllable_mapQ {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {A : Module.End ℝ V} {B : U →ₗ[ℝ] V} (hAB : Controllable A B)
    (W : Submodule ℝ V) (hW : ∀ x ∈ W, A x ∈ W) :
    Controllable (W.mapQ W A (fun x hx => hW x hx)) (W.mkQ.comp B) := by
  intro q hq hB
  have htop : q.comap W.mkQ = ⊤ := by
    apply hAB (q.comap W.mkQ)
    · intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      simpa using hq (W.mkQ x) hx
    · rintro _ ⟨u, rfl⟩
      rw [Submodule.mem_comap]
      exact hB ⟨u, rfl⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := W.mkQ_surjective y
  have hx : x ∈ q.comap W.mkQ := htop.symm ▸ Submodule.mem_top
  exact hx

lemma controllable_commute_comp_ne_zero {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {A : Module.End ℝ V} {B : U →ₗ[ℝ] V}
    (hAB : Controllable A B) {T : Module.End ℝ V} (hcomm : Commute T A) (hT : T ≠ 0) :
    T.comp B ≠ 0 := by
  intro hTB
  have hker : LinearMap.ker T = ⊤ := by
    apply hAB (LinearMap.ker T)
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have : T (A x) = A (T x) := LinearMap.congr_fun hcomm.eq x
      rw [this, hx, map_zero]
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hTB u
  apply hT
  ext x
  have hx : x ∈ LinearMap.ker T := hker.symm ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hx

noncomputable def unitRootCount (P : ℝ[X]) : ℕ :=
  ((P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ => ‖z‖ = 1)).card

lemma unitRootCount_mul {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    unitRootCount (P * Q) = unitRootCount P + unitRootCount Q := by
  unfold unitRootCount
  have hPm : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP
  have hQm : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ
  rw [Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hPm hQm), Multiset.filter_add,
    Multiset.card_add]

lemma allRootsInOpenDisk_of_unitRootCount_zero {P : ℝ[X]} (hP : P ≠ 0)
    (hclosed : AllRootsInClosedDisk P) (hzero : unitRootCount P = 0) :
    AllRootsInOpenDisk P := by
  intro z hz
  have hle : ‖z‖ ≤ 1 := hclosed z hz
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hmem : z ∈ (P.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => ‖w‖ = 1) := by
      rw [Multiset.mem_filter]
      exact ⟨(Polynomial.mem_roots (Polynomial.map_ne_zero hP)).mpr hz, heq⟩
    have hpos : 0 < unitRootCount P :=
      Multiset.card_pos.mpr (by intro h; rw [h] at hmem; simp at hmem)
    omega

lemma unitRootCount_eq_natDegree_of_unit {P : ℝ[X]} (hP : P.Monic)
    (hunit : ∀ z : ℂ, Polynomial.IsRoot (P.map (algebraMap ℝ ℂ)) z → ‖z‖ = 1) :
    unitRootCount P = P.natDegree := by
  unfold unitRootCount
  have hPm : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP.ne_zero
  have hfilt : (P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ => ‖z‖ = 1) =
      (P.map (algebraMap ℝ ℂ)).roots := by
    rw [Multiset.filter_eq_self]
    intro z hz
    exact hunit z ((Polynomial.mem_roots hPm).mp hz)
  rw [hfilt, ← (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots,
    Polynomial.Monic.natDegree_map hP]

lemma unitRootCount_eq_zero_of_open {P : ℝ[X]} (hopen : AllRootsInOpenDisk P) :
    unitRootCount P = 0 := by
  unfold unitRootCount
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz
  by_cases hP : P = 0
  · subst hP; simp at hz
  · have hlt := hopen z ((Polynomial.mem_roots (Polynomial.map_ne_zero hP)).mp hz)
    exact hlt.ne

lemma exists_unit_factor_of_unitRootCount_pos {P : ℝ[X]} (hP : P ≠ 0)
    (hpos : 0 < unitRootCount P) :
    ∃ (p : ℝ[X]) (μ : ℂ),
      p.Monic ∧ Irreducible p ∧ (p.natDegree = 1 ∨ p.natDegree = 2) ∧
      (∀ z : ℂ, Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) z → ‖z‖ = 1) ∧
      Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) μ ∧
      Polynomial.IsRoot (P.map (algebraMap ℝ ℂ)) μ ∧
      ‖μ‖ = 1 ∧
      ((μ.im = 0 ∧ p = Polynomial.X - Polynomial.C μ.re) ∨
       (μ.im ≠ 0 ∧ p = Polynomial.X ^ 2 - Polynomial.C (2 * μ.re) * Polynomial.X + Polynomial.C 1)) ∧
      p ∣ P := by
  obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
  rw [Multiset.mem_filter] at hμ
  obtain ⟨hμ_root, hμ_norm⟩ := hμ
  rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP)] at hμ_root
  by_cases him : μ.im = 0
  · let p : ℝ[X] := Polynomial.X - Polynomial.C μ.re
    have hp_monic : p.Monic := Polynomial.monic_X_sub_C μ.re
    have hp_irr : Irreducible p := Polynomial.irreducible_X_sub_C μ.re
    have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_sub_C μ.re
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
    have hp_root : Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) μ := by
      rw [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      nth_rw 1 [hμ_eq]
      exact sub_self _
    have hp_unit : ∀ z : ℂ, Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) z → ‖z‖ = 1 := by
      intro z hz
      simp only [p, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
      rw [hz]
      change ‖(μ.re : ℂ)‖ = 1
      rw [← hμ_eq]
      exact hμ_norm
    have hdvd : p ∣ P := by
      by_contra hndvd
      obtain ⟨u, v, huv⟩ := hp_irr.coprime_iff_not_dvd.mpr hndvd
      have heval := congrArg (fun q : ℝ[X] => (q.map (algebraMap ℝ ℂ)).eval μ) huv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hp_root.eq_zero, hμ_root.eq_zero,
        mul_zero, add_zero] at heval
      exact zero_ne_one heval
    exact ⟨p, μ, hp_monic, hp_irr, Or.inl hp_deg, hp_unit, hp_root, hμ_root, hμ_norm,
      Or.inl ⟨him, rfl⟩, hdvd⟩
  · let p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * μ.re) * Polynomial.X + Polynomial.C 1
    have hp_monic : p.Monic := by
      have hdeg_lt : (Polynomial.C (2 * μ.re) * Polynomial.X - Polynomial.C 1 : ℝ[X]).natDegree < 2 := by
        compute_degree!
      have heq : p = Polynomial.X ^ 2 - (Polynomial.C (2 * μ.re) * Polynomial.X - Polynomial.C 1) := by
        dsimp [p]; ring
      rw [heq]
      exact Polynomial.monic_X_pow_sub (n := 2) (by
        have h1 : (Polynomial.C (2 * μ.re) * Polynomial.X - Polynomial.C 1 : ℝ[X]).degree ≤ 1 := by
          compute_degree!
        exact lt_of_le_of_lt h1 (by norm_num))
    have hp_deg : p.natDegree = 2 := by
      have h1 : p = Polynomial.X ^ 2 + (-Polynomial.C (2 * μ.re) * Polynomial.X + Polynomial.C 1) := by
        dsimp [p]; ring
      rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_X_pow]; compute_degree!
    have hnormSq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
      have h1 : Complex.normSq μ = 1 := by
        rw [Complex.normSq_eq_norm_sq, hμ_norm, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at h1
    have hpmap : p.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (starRingEnd ℂ μ)) := by
      ext k
      simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C]
      have hsum : (algebraMap ℝ ℂ) (2 * μ.re) = μ + starRingEnd ℂ μ := by
        apply Complex.ext <;> (simp; try ring)
      have hprod : μ * starRingEnd ℂ μ = 1 := by
        apply Complex.ext <;> (simp [← sq, hnormSq]; try ring)
      have hring : Polynomial.X ^ 2 - Polynomial.C (μ + starRingEnd ℂ μ) * Polynomial.X + 1 =
          (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (starRingEnd ℂ μ)) := by
        rw [sub_mul, mul_sub, mul_sub, ← pow_two, ← Polynomial.C_mul, hprod, Polynomial.C_1]
        rw [Polynomial.C_add, add_mul]
        ring
      rw [hsum]
      simpa using congrArg (fun f : ℂ[X] => f.coeff k) hring
    have hp_root : Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) μ := by
      rw [Polynomial.IsRoot, hpmap, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    have hp_unit : ∀ z : ℂ, Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) z → ‖z‖ = 1 := by
      intro z hz
      rw [Polynomial.IsRoot, hpmap, Polynomial.eval_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
        rw [hz]; exact hμ_norm
      · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
        rw [hz, Complex.norm_conj]; exact hμ_norm
    have hp_no_real_root : ∀ x : ℝ, p.eval x ≠ 0 := by
      intro x hx
      have hev : p.eval x = (x - μ.re) ^ 2 + μ.im ^ 2 := by
        dsimp [p]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C]
        linarith [hnormSq]
      rw [hev] at hx
      have him_pos : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him
      nlinarith [sq_nonneg (x - μ.re)]
    have hp_irr : Irreducible p := by
      rw [irreducible_iff]
      refine ⟨?_, fun f g hfg => ?_⟩
      · intro hunit
        have := Polynomial.natDegree_eq_zero_of_isUnit hunit
        omega
      · by_contra hnot
        rw [not_or] at hnot
        have hfn0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact hp_monic.ne_zero hfg
        have hgn0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact hp_monic.ne_zero hfg
        have hf_pos : 0 < f.natDegree := by
          by_contra hf0
          have hf_eq : f.natDegree = 0 := by omega
          apply hnot.1
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf_eq]
          refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
          intro hc0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf_eq, hc0, Polynomial.C_0] at hfg
          exact hfn0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf_eq, hc0, Polynomial.C_0])
        have hg_pos : 0 < g.natDegree := by
          by_contra hg0
          have hg_eq : g.natDegree = 0 := by omega
          apply hnot.2
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_eq]
          refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
          intro hc0
          exact hgn0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_eq, hc0, Polynomial.C_0])
        have hdeg_sum : f.natDegree + g.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hfn0 hgn0, ← hfg, hp_deg]
        have hf1 : f.natDegree = 1 := by omega
        have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
        have hf_lc : f.coeff 1 ≠ 0 := by
          rw [← hf1, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr hfn0
        let x : ℝ := -f.coeff 0 / f.coeff 1
        have hx : f.eval x = 0 := by
          conv_lhs => rw [hf_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x]
          field_simp [hf_lc]
          ring
        apply hp_no_real_root x
        rw [hfg, Polynomial.eval_mul, hx, zero_mul]
    have hdvd : p ∣ P := by
      by_contra hndvd
      obtain ⟨u, v, huv⟩ := hp_irr.coprime_iff_not_dvd.mpr hndvd
      have heval := congrArg (fun q : ℝ[X] => (q.map (algebraMap ℝ ℂ)).eval μ) huv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hp_root.eq_zero, hμ_root.eq_zero,
        mul_zero, add_zero] at heval
      exact zero_ne_one heval
    exact ⟨p, μ, hp_monic, hp_irr, Or.inr hp_deg, hp_unit, hp_root, hμ_root, hμ_norm,
      Or.inr ⟨him, rfl⟩, hdvd⟩

lemma exists_pow_mul_not_dvd {P p : ℝ[X]} (hP : P ≠ 0) (hp_deg : 1 ≤ p.natDegree)
    (hp_monic : p.Monic) (hdvd : p ∣ P) :
    ∃ (a : ℕ) (q : ℝ[X]), 1 ≤ a ∧ P = p ^ a * q ∧ ¬ (p ∣ q) := by
  suffices h : ∀ (d : ℕ) (P : ℝ[X]), P.natDegree ≤ d → P ≠ 0 → p ∣ P →
      ∃ (a : ℕ) (q : ℝ[X]), 1 ≤ a ∧ P = p ^ a * q ∧ ¬ (p ∣ q) by
    exact h P.natDegree P le_rfl hP hdvd
  intro d
  induction d with
  | zero =>
    intro P hPdeg hPn0 hdvdP
    obtain ⟨R, rfl⟩ := hdvdP
    have hRn0 : R ≠ 0 := right_ne_zero_of_mul hPn0
    have hdeg : p.natDegree + R.natDegree ≤ 0 := by
      rwa [← Polynomial.natDegree_mul hp_monic.ne_zero hRn0]
    omega
  | succ d ih =>
    intro P hPdeg hPn0 hdvdP
    obtain ⟨R, rfl⟩ := hdvdP
    have hRn0 : R ≠ 0 := right_ne_zero_of_mul hPn0
    by_cases hR : p ∣ R
    · have hRdeg : R.natDegree ≤ d := by
        have hm := Polynomial.natDegree_mul hp_monic.ne_zero hRn0
        omega
      obtain ⟨a, q, ha, hRq, hndvd⟩ := ih R hRdeg hRn0 hR
      refine ⟨a + 1, q, by omega, ?_, hndvd⟩
      rw [pow_succ', mul_assoc, hRq]
    · exact ⟨1, R, le_rfl, by rw [pow_one], hR⟩

lemma isRoot_of_aeval_eq_zero_of_isRoot_charpoly {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : Module.End ℝ V) {R : ℝ[X]} (hR : aeval A R = 0)
    {z : ℂ} (hz : Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z) :
    Polynomial.IsRoot (R.map (algebraMap ℝ ℂ)) z := by
  let b := Module.finBasis ℝ V
  let M_A := LinearMap.toMatrix b b A
  have hM_root : Polynomial.IsRoot ((M_A.map (algebraMap ℝ ℂ)).charpoly) z := by
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
    exact hz
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hM_root
  have hdet0 : (z • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ) -
      M_A.map (algebraMap ℝ ℂ)).det = 0 := by
    by_contra hne
    exact hM_root (Ne.isUnit hne)
  obtain ⟨w, hw0, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_eig : (M_A.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
    exact hw_eq.symm
  have hpow_eig : ∀ k : ℕ, (M_A.map (algebraMap ℝ ℂ) ^ k) *ᵥ w = (z ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hw_eig, Matrix.mulVec_smul, ih,
        smul_smul, mul_comm, ← pow_succ]
  have haeval_alg : ∀ P : ℝ[X],
      (aeval (M_A.map (algebraMap ℝ ℂ)) (P.map (algebraMap ℝ ℂ))) *ᵥ w =
        (P.map (algebraMap ℝ ℂ)).eval z • w := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [Polynomial.map_add, map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul,
        ih₁, ih₂]
    | monomial k c =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_monomial]
      rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow_eig, smul_smul, mul_comm]
  have hR_mat : aeval M_A R = 0 := by
    let heq := (LinearMap.toMatrixAlgEquiv b).toAlgHom
    show aeval (heq A) R = 0
    rw [Polynomial.aeval_algHom_apply, hR, map_zero]
  have hmap_pow : ∀ k : ℕ, (M_A.map (algebraMap ℝ ℂ)) ^ k = (M_A ^ k).map (algebraMap ℝ ℂ) := by
    intro k
    induction k with
    | zero => simp [Matrix.map_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  have haeval_map : ∀ P : ℝ[X],
      aeval (M_A.map (algebraMap ℝ ℂ)) (P.map (algebraMap ℝ ℂ)) =
        (aeval M_A P).map (algebraMap ℝ ℂ) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [Polynomial.map_add, map_add, ih₁, ih₂, map_add, Matrix.map_add _ (map_add _)]
    | monomial k c =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      rw [hmap_pow]
      ext i j
      simp [Matrix.smul_apply]
  have hR_matC : aeval (M_A.map (algebraMap ℝ ℂ)) (R.map (algebraMap ℝ ℂ)) = 0 := by
    rw [haeval_map, hR_mat, Matrix.map_zero _ (map_zero _)]
  have hR_eval := haeval_alg R
  rw [hR_matC, Matrix.zero_mulVec] at hR_eval
  by_contra hne
  exact hw0 ((smul_eq_zero.mp hR_eval.symm).resolve_left hne)

lemma primary_split {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : Module.End ℝ V) {p q : ℝ[X]} {a : ℕ} {μ : ℂ}
    (hchar : A.charpoly = p ^ a * q) (hp_irr : Irreducible p) (hndvd : ¬ (p ∣ q))
    (hμ_root : Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) μ)
    (hμp : Polynomial.IsRoot (p.map (algebraMap ℝ ℂ)) μ) :
    let V₁ := LinearMap.ker (aeval A (p ^ a))
    let V₂ := LinearMap.ker (aeval A q)
    (∀ x ∈ V₁, A x ∈ V₁) ∧ (∀ x ∈ V₂, A x ∈ V₂) ∧ IsCompl V₁ V₂ ∧ Nontrivial V₁ := by
  intro V₁ V₂
  have hV₁_inv : ∀ x ∈ V₁, A x ∈ V₁ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change (aeval A (p ^ a)) (A x) = 0
    have heq : (aeval A (p ^ a)) (A x) = A ((aeval A (p ^ a)) x) := by
      have : (aeval A (p ^ a)) * A = A * (aeval A (p ^ a)) := by
        have h1 : aeval A (p ^ a) * aeval A (Polynomial.X : ℝ[X]) =
            aeval A (Polynomial.X : ℝ[X]) * aeval A (p ^ a) := by
          rw [← map_mul, ← map_mul, mul_comm]
        simpa using h1
      exact LinearMap.congr_fun this x
    rw [heq, hx, map_zero]
  have hV₂_inv : ∀ x ∈ V₂, A x ∈ V₂ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have heq : (aeval A q) (A x) = A ((aeval A q) x) := by
      have h1 : aeval A q * aeval A (Polynomial.X : ℝ[X]) =
          aeval A (Polynomial.X : ℝ[X]) * aeval A q := by
        rw [← map_mul, ← map_mul, mul_comm]
      simpa using LinearMap.congr_fun h1 x
    rw [heq, hx, map_zero]
  have hcop : IsCoprime (p ^ a) q := (hp_irr.coprime_iff_not_dvd.mpr hndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hcompl : IsCompl V₁ V₂ := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
      have h1 : (aeval A (u * p ^ a + v * q)) x = x := by
        rw [huv, map_one, Module.End.one_apply]
      rw [← h1, map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, hx.1, hx.2, map_zero, map_zero, add_zero, Submodule.mem_bot]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : (aeval A (u * p ^ a + v * q)) x = x := by
        rw [huv, map_one, Module.End.one_apply]
      rw [← h1, map_add, LinearMap.add_apply, add_comm]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hdiv : p ^ a * (v * q) = v * A.charpoly := by rw [hchar]; ring
        rw [hdiv, map_mul, Module.End.mul_apply, LinearMap.aeval_self_charpoly, LinearMap.zero_apply,
          map_zero]
      · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hdiv : q * (u * p ^ a) = u * A.charpoly := by rw [hchar]; ring
        rw [hdiv, map_mul, Module.End.mul_apply, LinearMap.aeval_self_charpoly, LinearMap.zero_apply,
          map_zero]
  have hnontriv : Nontrivial V₁ := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot
    have hV₂_top : V₂ = ⊤ := by
      have := hcompl.symm.codisjoint.eq_top
      rwa [hbot, sup_bot_eq] at this
    have hq_zero : aeval A q = 0 := by
      ext x
      have hx : x ∈ V₂ := hV₂_top.symm ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
    have hq_root : (q.map (algebraMap ℝ ℂ)).eval μ = 0 :=
      isRoot_of_aeval_eq_zero_of_isRoot_charpoly A hq_zero hμ_root
    obtain ⟨u', v', huv'⟩ := hp_irr.coprime_iff_not_dvd.mpr hndvd
    have heval := congrArg (fun f : ℝ[X] => (f.map (algebraMap ℝ ℂ)).eval μ) huv'
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, hμp.eq_zero, hq_root, mul_zero, add_zero] at heval
    exact zero_ne_one heval
  exact ⟨hV₁_inv, hV₂_inv, hcompl, hnontriv⟩

lemma mkQ_pow_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V)
    (U : Submodule ℝ V) (hU : ∀ x ∈ U, A x ∈ U) (k : ℕ) (x : V) :
    U.mkQ ((A ^ k) x) = ((U.mapQ U A (fun y hy => hU y hy)) ^ k) (U.mkQ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Submodule.mkQ_apply,
      ← Submodule.mapQ_apply (h := fun y hy => hU y hy), ← Submodule.mkQ_apply, ih,
      pow_succ', Module.End.mul_apply]

lemma mkQ_aeval_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V)
    (U : Submodule ℝ V) (hU : ∀ x ∈ U, A x ∈ U) (R : ℝ[X]) (x : V) :
    U.mkQ ((aeval A R) x) = (aeval (U.mapQ U A (fun y hy => hU y hy)) R) (U.mkQ x) := by
  induction R using Polynomial.induction_on' with
  | add R₁ R₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
    rw [mkQ_pow_apply]

lemma aeval_mem_span_pow_of_natDegree_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Module.End ℝ V) (b : V) {d : ℕ} (R : ℝ[X]) (hdeg : R.natDegree < d) :
    (aeval A R) b ∈ Submodule.span ℝ (Set.range fun i : Fin d => (A ^ i.1) b) := by
  rw [Polynomial.as_sum_range' R d hdeg]
  simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

lemma cyclic_quotient_deg_one {V₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    (A₁ : Module.End ℝ V₁) (b : V₁) (r : ℝ)
    (s : ℕ) (hs : 1 ≤ s) (hs0 : (A₁ - r • 1) ^ s = 0)
    (φ : V₁ →ₗ[ℝ] ℝ) (hφ : φ (((A₁ - r • 1) ^ (s - 1)) b) ≠ 0) :
    ∃ (U : Submodule ℝ V₁) (hU : ∀ x ∈ U, A₁ x ∈ U),
      Module.finrank ℝ (V₁ ⧸ U) = s ∧
      Submodule.span ℝ (Set.range fun i : Fin s =>
        ((U.mapQ U A₁ (fun x hx => hU x hx)) ^ i.1) (U.mkQ b)) = ⊤ := by
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let N₁ : Module.End ℝ V₁ := A₁ - r • 1
  let ψ : Fin s → (V₁ →ₗ[ℝ] ℝ) := fun i => φ.comp (N₁ ^ i.1)
  let Φ : V₁ →ₗ[ℝ] (Fin s → ℝ) := LinearMap.pi ψ
  let U : Submodule ℝ V₁ := LinearMap.ker Φ
  have hU_inv : ∀ x ∈ U, A₁ x ∈ U := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext i
    have hxi : ∀ j : Fin s, φ ((N₁ ^ j.1) x) = 0 := fun j => congrFun hx j
    have hAx : A₁ x = N₁ x + r • x := by simp [N₁]
    have hpow_comm : (N₁ ^ i.1) (N₁ x) = (N₁ ^ (i.1 + 1)) x := by
      rw [pow_succ, Module.End.mul_apply]
    simp only [Φ, LinearMap.pi_apply, ψ, LinearMap.comp_apply, map_add, map_smul, hAx, hpow_comm]
    have h1 : φ ((N₁ ^ (i.1 + 1)) x) = 0 := by
      by_cases hi : i.1 + 1 < s
      · exact hxi ⟨i.1 + 1, hi⟩
      · have his : i.1 + 1 = s := by omega
        rw [his, hs0, LinearMap.zero_apply, map_zero]
    rw [h1, hxi i, smul_zero, zero_add]
    rfl
  let v : Fin s → V₁ := fun j => (N₁ ^ j.1) b
  have hΦ_li : LinearIndependent ℝ (fun j : Fin s => Φ (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc_sum
    have hzero : ∀ k : ℕ, ∀ hks : k < s, c ⟨k, hks⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with | h k ih =>
      intro hks
      have hcoord := congrFun hc_sum ⟨s - 1 - k, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hsum : ∑ j : Fin s, c j * (Φ (v j)) ⟨s - 1 - k, by omega⟩ =
          c ⟨k, hks⟩ * φ ((N₁ ^ (s - 1)) b) := by
        rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
        · simp only [Φ, LinearMap.pi_apply, ψ, LinearMap.comp_apply, v, ← Module.End.mul_apply,
            ← pow_add]
          have his : s - 1 - k + k = s - 1 := by omega
          rw [his]
        · intro j _ hjne
          have hjk : j.1 < k ∨ k < j.1 := Nat.lt_or_gt_of_ne (fun h => hjne (Fin.ext h))
          rcases hjk with hlt | hgt
          · rw [ih j.1 hlt (by omega), zero_mul]
          · have hge : s ≤ s - 1 - k + j.1 := by omega
            have hpow0 : N₁ ^ (s - 1 - k + j.1) = 0 := by
              rw [← Nat.sub_add_cancel hge, pow_add, hs0, mul_zero]
            have hval : (Φ (v j)) ⟨s - 1 - k, by omega⟩ = 0 := by
              simp only [Φ, LinearMap.pi_apply, ψ, LinearMap.comp_apply, v, ← Module.End.mul_apply,
                ← pow_add, hpow0, LinearMap.zero_apply, map_zero]
            rw [hval, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_eq_zero] at hcoord
      rcases hcoord with hck | hφ0
      · exact hck
      · exact absurd hφ0 hφ
    intro j
    exact hzero j.1 j.2
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hspan : Submodule.span ℝ (Set.range fun j : Fin s => Φ (v j)) = ⊤ :=
      hΦ_li.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_fin_fun, Fintype.card_fin])
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, rfl⟩
  let eQ : (V₁ ⧸ U) ≃ₗ[ℝ] (Fin s → ℝ) := Φ.quotKerEquivOfSurjective hΦ_surj
  have hfin : Module.finrank ℝ (V₁ ⧸ U) = s := by
    rw [eQ.finrank_eq, Module.finrank_fin_fun]
  have hmkQ_li : LinearIndependent ℝ (fun j : Fin s => U.mkQ (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    apply Fintype.linearIndependent_iff.mp hΦ_li coeff
    have h1 := congrArg (U.liftQ Φ (le_refl _)) hcoeff
    simpa [map_sum, map_smul, U, Φ] using h1
  have hmkQ_span : Submodule.span ℝ (Set.range fun j : Fin s => U.mkQ (v j)) = ⊤ :=
    hmkQ_li.span_eq_top_of_card_eq_finrank (by rw [hfin, Fintype.card_fin])
  refine ⟨U, hU_inv, hfin, ?_⟩
  rw [eq_top_iff, ← hmkQ_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  dsimp only
  have hv_aeval : v j = (aeval A₁ ((Polynomial.X - Polynomial.C r) ^ j.1)) b := by
    simp [v, N₁, Algebra.algebraMap_eq_smul_one]
  rw [hv_aeval, mkQ_aeval_apply A₁ U hU_inv]
  refine aeval_mem_span_pow_of_natDegree_lt _ (U.mkQ b) _ ?_
  calc ((Polynomial.X - Polynomial.C r) ^ j.1).natDegree
      ≤ j.1 * (Polynomial.X - Polynomial.C r).natDegree := Polynomial.natDegree_pow_le
    _ = j.1 := by simp
    _ < s := j.2

lemma cyclic_quotient_deg_two {V₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    (A₁ : Module.End ℝ V₁) (b : V₁) (c : ℝ) (hc : c ^ 2 < 1)
    (s : ℕ) (hs : 1 ≤ s) (hs0 : (A₁ ^ 2 - (2 * c) • A₁ + (1 : Module.End ℝ V₁)) ^ s = 0)
    (φ : V₁ →ₗ[ℝ] ℝ)
    (hφ : φ (((A₁ ^ 2 - (2 * c) • A₁ + (1 : Module.End ℝ V₁)) ^ (s - 1)) b) ≠ 0) :
    ∃ (U : Submodule ℝ V₁) (hU : ∀ x ∈ U, A₁ x ∈ U),
      Module.finrank ℝ (V₁ ⧸ U) = 2 * s ∧
      Submodule.span ℝ (Set.range fun i : Fin (2 * s) =>
        ((U.mapQ U A₁ (fun x hx => hU x hx)) ^ i.1) (U.mkQ b)) = ⊤ := by
  let _ : Nonempty (Fin s ⊕ Fin s) := ⟨Sum.inl ⟨0, hs⟩⟩
  let N₁ : Module.End ℝ V₁ := A₁ ^ 2 - (2 * c) • A₁ + (1 : Module.End ℝ V₁)
  let ψ : (Fin s ⊕ Fin s) → (V₁ →ₗ[ℝ] ℝ) :=
    Sum.elim (fun i => φ.comp (N₁ ^ i.1)) (fun i => φ.comp (A₁ ∘ₗ N₁ ^ i.1))
  let Φ : V₁ →ₗ[ℝ] ((Fin s ⊕ Fin s) → ℝ) := LinearMap.pi ψ
  let U : Submodule ℝ V₁ := LinearMap.ker Φ
  have hN₁_comm : Commute A₁ N₁ := by
    have : N₁ = aeval A₁ (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C 1) := by
      simp [N₁, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
    rw [this]
    have h1 : aeval A₁ (Polynomial.X : ℝ[X]) *
        aeval A₁ (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C 1) =
        aeval A₁ (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C 1) *
        aeval A₁ (Polynomial.X : ℝ[X]) := by
      rw [← map_mul, ← map_mul, mul_comm]
    simpa [Commute, SemiconjBy] using h1
  have hU_inv : ∀ x ∈ U, A₁ x ∈ U := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext m
    rcases m with i | i
    · have hxi : φ (A₁ ((N₁ ^ i.1) x)) = 0 := congrFun hx (Sum.inr i)
      have hcomm : (N₁ ^ i.1) (A₁ x) = A₁ ((N₁ ^ i.1) x) :=
        LinearMap.congr_fun (hN₁_comm.pow_right i.1).symm.eq x
      simpa [Φ, LinearMap.pi_apply, ψ, hcomm] using hxi
    · have hxi1 : φ ((N₁ ^ i.1) x) = 0 := congrFun hx (Sum.inl i)
      have hxi2 : φ (A₁ ((N₁ ^ i.1) x)) = 0 := congrFun hx (Sum.inr i)
      have hA₂ : A₁ ^ 2 = N₁ + (2 * c) • A₁ - 1 := by simp [N₁]; abel
      have hcomm : (N₁ ^ i.1) (A₁ x) = A₁ ((N₁ ^ i.1) x) :=
        LinearMap.congr_fun (hN₁_comm.pow_right i.1).symm.eq x
      have hstep : A₁ ((N₁ ^ i.1) (A₁ x)) = (N₁ ^ (i.1 + 1)) x + (2 * c) • A₁ ((N₁ ^ i.1) x) -
          (N₁ ^ i.1) x := by
        rw [hcomm, ← Module.End.mul_apply, ← pow_two, hA₂]
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Module.End.one_apply, pow_succ', Module.End.mul_apply]
      dsimp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inr, LinearMap.comp_apply, Pi.zero_apply]
      rw [hstep, map_sub, map_add, map_smul, hxi1, hxi2, smul_zero, add_zero, sub_zero]
      by_cases hi : i.1 + 1 < s
      · exact congrFun hx (Sum.inl ⟨i.1 + 1, hi⟩)
      · have his : i.1 + 1 = s := by omega
        rw [his, hs0, LinearMap.zero_apply, map_zero]
  let v : (Fin s ⊕ Fin s) → V₁ :=
    Sum.elim (fun j => (N₁ ^ j.1) b) (fun j => A₁ ((N₁ ^ j.1) b))
  have hΦ_li : LinearIndependent ℝ (fun j : (Fin s ⊕ Fin s) => Φ (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hc_sum
    let α : Fin s → ℝ := fun j => coeff (Sum.inl j)
    let β : Fin s → ℝ := fun j => coeff (Sum.inr j)
    have hzero : ∀ k : ℕ, ∀ hks : k < s, α ⟨k, hks⟩ = 0 ∧ β ⟨k, hks⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with | h k ih =>
      intro hks
      let i : Fin s := ⟨s - 1 - k, by omega⟩
      have heval1 := congrFun hc_sum (Sum.inl i)
      have heval2 := congrFun hc_sum (Sum.inr i)
      simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at heval1 heval2
      have hpow_ge : ∀ (j : Fin s), k < j.1 → N₁ ^ (i.1 + j.1) = 0 := by
        intro j hgt
        have hge : s ≤ i.1 + j.1 := by dsimp [i]; omega
        rw [← Nat.sub_add_cancel hge, pow_add, hs0, mul_zero]
      have hcomm_pow : ∀ (e : ℕ) (x : V₁), (N₁ ^ e) (A₁ x) = A₁ ((N₁ ^ e) x) := fun e x =>
        LinearMap.congr_fun (hN₁_comm.pow_right e).symm.eq x
      have hsum1a : ∑ j : Fin s, α j * (Φ (v (Sum.inl j))) (Sum.inl i) =
          α ⟨k, hks⟩ * φ ((N₁ ^ (s - 1)) b) := by
        rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
        · simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inl, LinearMap.comp_apply, v,
            ← Module.End.mul_apply, ← pow_add]
          have his : i.1 + k = s - 1 := by dsimp [i]; omega
          rw [his]
        · intro j _ hjne
          rcases Nat.lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with hlt | hgt
          · rw [(ih j.1 hlt (by omega)).1, zero_mul]
          · have hval : (Φ (v (Sum.inl j))) (Sum.inl i) = 0 := by
              simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inl, LinearMap.comp_apply, v,
                ← Module.End.mul_apply, ← pow_add, hpow_ge j hgt, LinearMap.zero_apply, map_zero]
            rw [hval, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hexp : ∀ (e₁ e₂ : ℕ) (x : V₁), (N₁ ^ e₁) ((N₁ ^ e₂) x) = (N₁ ^ (e₁ + e₂)) x :=
        fun e₁ e₂ x => by rw [← Module.End.mul_apply, ← pow_add]
      have hsum1b : ∑ j : Fin s, β j * (Φ (v (Sum.inr j))) (Sum.inl i) =
          β ⟨k, hks⟩ * φ (A₁ ((N₁ ^ (s - 1)) b)) := by
        rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
        · simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inl, LinearMap.comp_apply, v,
            Sum.elim_inr]
          rw [hcomm_pow, hexp]
          have his : i.1 + k = s - 1 := by dsimp [i]; omega
          rw [his]
        · intro j _ hjne
          rcases Nat.lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with hlt | hgt
          · rw [(ih j.1 hlt (by omega)).2, zero_mul]
          · have hval : (Φ (v (Sum.inr j))) (Sum.inl i) = 0 := by
              simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inl, LinearMap.comp_apply, v,
                Sum.elim_inr]
              rw [hcomm_pow, hexp, hpow_ge j hgt, LinearMap.zero_apply, map_zero, map_zero]
            rw [hval, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum2a : ∑ j : Fin s, α j * (Φ (v (Sum.inl j))) (Sum.inr i) =
          α ⟨k, hks⟩ * φ (A₁ ((N₁ ^ (s - 1)) b)) := by
        rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
        · simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inr, LinearMap.comp_apply, v,
            Sum.elim_inl, ← Module.End.mul_apply, ← pow_add]
          have his : i.1 + k = s - 1 := by dsimp [i]; omega
          rw [his]
        · intro j _ hjne
          rcases Nat.lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with hlt | hgt
          · rw [(ih j.1 hlt (by omega)).1, zero_mul]
          · have hval : (Φ (v (Sum.inl j))) (Sum.inr i) = 0 := by
              simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inr, LinearMap.comp_apply, v,
                Sum.elim_inl, ← Module.End.mul_apply, ← pow_add, hpow_ge j hgt,
                LinearMap.zero_apply, map_zero]
            rw [hval, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      let y : V₁ := (N₁ ^ (s - 1)) b
      have hy_A2 : A₁ (A₁ y) = (2 * c) • A₁ y - y := by
        have hNy : N₁ y = 0 := by
          dsimp [y]
          rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hs, hs0,
            LinearMap.zero_apply]
        have hdef : A₁ (A₁ y) - (2 * c) • A₁ y + y = 0 := by
          simpa [N₁, pow_two] using hNy
        rw [sub_add_eq_add_sub, sub_eq_zero] at hdef
        exact eq_sub_of_add_eq hdef
      have hsum2b : ∑ j : Fin s, β j * (Φ (v (Sum.inr j))) (Sum.inr i) =
          β ⟨k, hks⟩ * (2 * c * φ (A₁ y) - φ y) := by
        rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
        · simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inr, LinearMap.comp_apply, v,
            Sum.elim_inr]
          rw [hcomm_pow, hexp]
          have his : i.1 + k = s - 1 := by dsimp [i]; omega
          rw [his]
          change β ⟨k, hks⟩ * φ (A₁ (A₁ y)) = β ⟨k, hks⟩ * (2 * c * φ (A₁ y) - φ y)
          rw [hy_A2, map_sub, map_smul, smul_eq_mul]
        · intro j _ hjne
          rcases Nat.lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with hlt | hgt
          · rw [(ih j.1 hlt (by omega)).2, zero_mul]
          · have hval : (Φ (v (Sum.inr j))) (Sum.inr i) = 0 := by
              simp only [Φ, LinearMap.pi_apply, ψ, Sum.elim_inr, LinearMap.comp_apply, v,
                Sum.elim_inr]
              rw [hcomm_pow, hexp, hpow_ge j hgt, LinearMap.zero_apply, map_zero, map_zero,
                map_zero]
            rw [hval, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1a, hsum1b] at heval1
      rw [hsum2a, hsum2b] at heval2
      change α ⟨k, hks⟩ * φ y + β ⟨k, hks⟩ * φ (A₁ y) = 0 at heval1
      change α ⟨k, hks⟩ * φ (A₁ y) + β ⟨k, hks⟩ * (2 * c * φ (A₁ y) - φ y) = 0 at heval2
      have hu₁ : φ y ≠ 0 := hφ
      have hdet_neg : φ y * (2 * c * φ (A₁ y) - φ y) - φ (A₁ y) ^ 2 < 0 := by
        have hpos1 : 0 < (φ y - c * φ (A₁ y)) ^ 2 + (1 - c ^ 2) * φ (A₁ y) ^ 2 := by
          by_cases h2 : φ (A₁ y) = 0
          · rw [h2, mul_zero, sub_zero, sq, zero_pow two_ne_zero, mul_zero, add_zero]
            exact mul_self_pos.mpr hu₁
          · have hsq1 : 0 ≤ (φ y - c * φ (A₁ y)) ^ 2 := sq_nonneg _
            have hsq2 : 0 < (1 - c ^ 2) * φ (A₁ y) ^ 2 :=
              mul_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero h2)
            linarith
        linarith
      have hβ0 : β ⟨k, hks⟩ = 0 := by
        have hcomb : β ⟨k, hks⟩ * (φ y * (2 * c * φ (A₁ y) - φ y) - φ (A₁ y) ^ 2) = 0 := by
          linear_combination φ y * heval2 - φ (A₁ y) * heval1
        exact (mul_eq_zero.mp hcomb).resolve_right hdet_neg.ne
      have hα0 : α ⟨k, hks⟩ = 0 := by
        rw [hβ0, zero_mul, add_zero] at heval1
        exact (mul_eq_zero.mp heval1).resolve_right hu₁
      exact ⟨hα0, hβ0⟩
    rintro (j | j)
    · exact (hzero j.1 j.2).1
    · exact (hzero j.1 j.2).2
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hspan : Submodule.span ℝ (Set.range fun j : (Fin s ⊕ Fin s) => Φ (v j)) = ⊤ :=
      hΦ_li.span_eq_top_of_card_eq_finrank (by
        rw [Module.finrank_fintype_fun_eq_card])
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, rfl⟩
  let eQ : (V₁ ⧸ U) ≃ₗ[ℝ] ((Fin s ⊕ Fin s) → ℝ) := Φ.quotKerEquivOfSurjective hΦ_surj
  have hfin : Module.finrank ℝ (V₁ ⧸ U) = 2 * s := by
    rw [eQ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      two_mul]
  have hmkQ_li : LinearIndependent ℝ (fun j : (Fin s ⊕ Fin s) => U.mkQ (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff' hcoeff'
    apply Fintype.linearIndependent_iff.mp hΦ_li coeff'
    have h1 := congrArg (U.liftQ Φ (le_refl _)) hcoeff'
    simpa [map_sum, map_smul, U, Φ] using h1
  have hmkQ_span : Submodule.span ℝ (Set.range fun j : (Fin s ⊕ Fin s) => U.mkQ (v j)) = ⊤ :=
    hmkQ_li.span_eq_top_of_card_eq_finrank (by
      rw [hfin, Fintype.card_sum, Fintype.card_fin, two_mul])
  refine ⟨U, hU_inv, hfin, ?_⟩
  rw [eq_top_iff, ← hmkQ_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  dsimp only
  let P_base : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C 1
  have hN₁_aeval : N₁ = aeval A₁ P_base := by
    simp [P_base, N₁, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  have hP_deg : P_base.natDegree ≤ 2 := by
    dsimp [P_base]
    compute_degree!
  rcases j with j | j
  · have hv_aeval : v (Sum.inl j) = (aeval A₁ (P_base ^ j.1)) b := by
      simp [v, hN₁_aeval]
    rw [hv_aeval, mkQ_aeval_apply A₁ U hU_inv]
    refine aeval_mem_span_pow_of_natDegree_lt _ (U.mkQ b) _ ?_
    calc (P_base ^ j.1).natDegree ≤ j.1 * P_base.natDegree := Polynomial.natDegree_pow_le
      _ ≤ j.1 * 2 := Nat.mul_le_mul_left _ hP_deg
      _ < 2 * s := by omega
  · have hv_aeval : v (Sum.inr j) = (aeval A₁ (Polynomial.X * P_base ^ j.1)) b := by
      simp [v, hN₁_aeval, map_mul, Module.End.mul_apply]
    rw [hv_aeval, mkQ_aeval_apply A₁ U hU_inv]
    refine aeval_mem_span_pow_of_natDegree_lt _ (U.mkQ b) _ ?_
    calc (Polynomial.X * P_base ^ j.1).natDegree
        ≤ Polynomial.X.natDegree + (P_base ^ j.1).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + j.1 * P_base.natDegree := by
          rw [Polynomial.natDegree_X]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
      _ ≤ 1 + j.1 * 2 := by gcongr
      _ < 2 * s := by omega

lemma single_input_pole_placement {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    [FiniteDimensional ℝ W₀] (C₁ : Module.End ℝ W₀) (b₀ : W₀)
    {d : ℕ} (hd : 1 ≤ d) (hfin : Module.finrank ℝ W₀ = d)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin d => (C₁ ^ i.1) b₀) = ⊤)
    (hC₁ : AllRootsInClosedDisk C₁.charpoly) (S_W : Finset W₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : W₀ →ₗ[ℝ] ℝ,
      (∀ w ∈ S_W, |κ w| < ε) ∧
      AllRootsInOpenDisk (C₁ - κ.smulRight b₀).charpoly := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P : ℝ[X] := C₁.charpoly
  have hP_monic : P.Monic := LinearMap.charpoly_monic C₁
  have hP_deg : P.natDegree = d := by rw [← hfin]; exact LinearMap.charpoly_natDegree C₁
  let c : ℕ → ℝ := P.coeff
  have hcd : c d = 1 := by
    dsimp [c]; rw [← hP_deg, Polynomial.coeff_natDegree, hP_monic.leadingCoeff]
  let f : Fin d → W₀ :=
    fun j => ∑ i ∈ Finset.Icc (j.1 + 1) d, c i • (C₁ ^ (i - (j.1 + 1))) b₀
  have hpow_in_span : ∀ m : ℕ, m < d →
      (C₁ ^ m) b₀ ∈ Submodule.span ℝ (Set.range f) := by
    intro m
    induction m using Nat.strong_induction_on with | h m ih =>
    intro hm
    let j : Fin d := ⟨d - 1 - m, by omega⟩
    have hj_succ : j.1 + 1 = d - m := by dsimp [j]; omega
    have hdm_le : d - m ≤ d := Nat.sub_le d m
    have hIcc : Finset.Icc (j.1 + 1) d = insert d (Finset.Ico (j.1 + 1) d) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hd_not_mem : d ∉ Finset.Ico (j.1 + 1) d := by simp
    have hfj : f j = (C₁ ^ m) b₀ +
        ∑ i ∈ Finset.Ico (j.1 + 1) d, c i • (C₁ ^ (i - (j.1 + 1))) b₀ := by
      dsimp [f]
      rw [hIcc, Finset.sum_insert hd_not_mem, hj_succ, hcd, one_smul]
      have hsub : d - (d - m) = m := by omega
      rw [hsub]
    have hsum_mem : (∑ i ∈ Finset.Ico (j.1 + 1) d, c i • (C₁ ^ (i - (j.1 + 1))) b₀) ∈
        Submodule.span ℝ (Set.range f) := by
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      rw [Finset.mem_Ico, hj_succ] at hi
      rw [hj_succ]
      exact ih (i - (d - m)) (by omega) (by omega)
    have hdiff : (C₁ ^ m) b₀ = f j -
        ∑ i ∈ Finset.Ico (j.1 + 1) d, c i • (C₁ ^ (i - (j.1 + 1))) b₀ :=
      eq_sub_of_add_eq hfj.symm
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) hsum_mem
  have hspan_f : Submodule.span ℝ (Set.range f) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hpow_in_span i.1 i.2
  let fb : Module.Basis (Fin d) ℝ W₀ :=
    basisOfTopLeSpanOfCardEqFinrank f hspan_f.ge (by rw [hfin, Fintype.card_fin])
  have hfb_coe : ∀ j : Fin d, fb j = f j := fun j =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank f hspan_f.ge (by rw [hfin, Fintype.card_fin])) j
  have hfb_last : fb ⟨d - 1, by omega⟩ = b₀ := by
    rw [hfb_coe]
    dsimp [f]
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub, Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero, Module.End.one_apply,
      hcd, one_smul]
  have hC₁_zero : C₁ (fb ⟨0, hd⟩) = -(c 0) • b₀ := by
    rw [hfb_coe]
    dsimp [f]
    rw [map_sum]
    have hmap_term : ∀ i ∈ Finset.Icc 1 d,
        C₁ (c i • (C₁ ^ (i - 1)) b₀) = c i • (C₁ ^ i) b₀ := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [map_smul, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hi.1]
    rw [Finset.sum_congr rfl hmap_term]
    have hCH : (aeval C₁ P) b₀ = 0 := by
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    have hP_sum : P = ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow P |> fun h => hP_deg ▸ h
    have hCH_sum : c 0 • b₀ + ∑ i ∈ Finset.Icc 1 d, c i • (C₁ ^ i) b₀ = 0 := by
      have h1 : (aeval C₁ P) b₀ =
          ∑ i ∈ Finset.range (d + 1), c i • (C₁ ^ i) b₀ := by
        conv_lhs => rw [hP_sum]
        simp [map_sum, Algebra.algebraMap_eq_smul_one]
      rw [h1, Finset.sum_range_succ'] at hCH
      have hshift : ∑ i ∈ Finset.range d, c (i + 1) • (C₁ ^ (i + 1)) b₀ =
          ∑ i ∈ Finset.Icc 1 d, c i • (C₁ ^ i) b₀ := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [pow_zero, Module.End.one_apply, hshift, add_comm] at hCH
      exact hCH
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hCH_sum
  have hC₁_succ : ∀ k : ℕ, ∀ hk : k + 1 < d,
      C₁ (fb ⟨k + 1, hk⟩) = fb ⟨k, by omega⟩ - c (k + 1) • b₀ := by
    intro k hk
    rw [hfb_coe, hfb_coe]
    dsimp [f]
    rw [map_sum]
    have hmap_term : ∀ i ∈ Finset.Icc (k + 2) d,
        C₁ (c i • (C₁ ^ (i - (k + 2))) b₀) = c i • (C₁ ^ (i - (k + 1))) b₀ := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hexp : i - (k + 2) + 1 = i - (k + 1) := by omega
      rw [map_smul, ← Module.End.mul_apply, ← pow_succ', hexp]
    rw [Finset.sum_congr rfl hmap_term]
    have hIcc : Finset.Icc (k + 1) d = insert (k + 1) (Finset.Icc (k + 2) d) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc (k + 2) d := by simp
    have hfk : f ⟨k, by omega⟩ = c (k + 1) • b₀ +
        ∑ i ∈ Finset.Icc (k + 2) d, c i • (C₁ ^ (i - (k + 1))) b₀ := by
      dsimp [f]
      rw [hIcc, Finset.sum_insert hnot, tsub_self, pow_zero, Module.End.one_apply]
    exact eq_sub_of_add_eq' hfk.symm
  let M_W : ℝ := 1 + ∑ w ∈ S_W, ∑ j : Fin d, |fb.repr w j|
  have hM_W : 0 < M_W := by
    have hnonneg : 0 ≤ ∑ w ∈ S_W, ∑ j : Fin d, |fb.repr w j| :=
      Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let M_c : ℝ := 1 + ∑ j : Fin d, |c j.1|
  have hM_c : 0 < M_c := by
    have hnonneg : 0 ≤ ∑ j : Fin d, |c j.1| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let η : ℝ := min (1 / 2) (ε / (2 * M_W * (d : ℝ) * M_c))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_bound : η ≤ ε / (2 * M_W * (d : ℝ) * M_c) := min_le_right _ _
  let r : ℝ := 1 - η
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hbernoulli : ∀ k : ℕ, 1 - r ^ k ≤ (k : ℝ) * η := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * η := by
        dsimp [r]; rw [pow_succ]; ring
      have hrpow_le : r ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
      have h2 : r ^ k * η ≤ η := mul_le_of_le_one_left hη_pos.le hrpow_le
      push_cast
      linarith
  let Q : ℝ[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.C (r ^ (d - j) * c j) * Polynomial.X ^ j
  have hQ_coeff : ∀ j : ℕ, Q.coeff j = if j ≤ d then r ^ (d - j) * c j else 0 := by
    intro j
    dsimp [Q]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [show j ≠ i by omega]
  have hQ_deg : Q.natDegree = d := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hQ_coeff m, if_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQ_coeff d, if_pos le_rfl, tsub_self, pow_zero, one_mul, hcd]
      exact one_ne_zero
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff d, if_pos le_rfl, tsub_self,
      pow_zero, one_mul, hcd]
  let κ : W₀ →ₗ[ℝ] ℝ := fb.constr ℝ fun j : Fin d => Q.coeff j.1 - c j.1
  refine ⟨κ, ?_, ?_⟩
  · intro w hw
    have hrepr : w = ∑ j : Fin d, fb.repr w j • fb j := (fb.sum_repr w).symm
    have hκw : κ w = ∑ j : Fin d, fb.repr w j * (Q.coeff j.1 - c j.1) := by
      conv_lhs => rw [hrepr]
      simp [κ, smul_eq_mul]
    rw [hκw]
    have hdiff_bound : ∀ j : Fin d, |Q.coeff j.1 - c j.1| ≤ ε / (2 * M_W) := by
      intro j
      rw [hQ_coeff j.1, if_pos j.2.le]
      have hfac : |r ^ (d - j.1) * c j.1 - c j.1| = (1 - r ^ (d - j.1)) * |c j.1| := by
        rw [show r ^ (d - j.1) * c j.1 - c j.1 = -(1 - r ^ (d - j.1)) * c j.1 by ring,
          abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt.le))]
      rw [hfac]
      have hb1 : 1 - r ^ (d - j.1) ≤ (d : ℝ) * η := by
        calc 1 - r ^ (d - j.1) ≤ ((d - j.1 : ℕ) : ℝ) * η := hbernoulli (d - j.1)
          _ ≤ (d : ℝ) * η := by
            gcongr
            exact Nat.sub_le d j.1
      have hcj_le : |c j.1| ≤ M_c := by
        have h1 : |c j.1| ≤ ∑ i : Fin d, |c i.1| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (c i.1)) (Finset.mem_univ j)
        linarith
      have hprod1 : (1 - r ^ (d - j.1)) * |c j.1| ≤ ((d : ℝ) * η) * M_c :=
        mul_le_mul hb1 hcj_le (abs_nonneg _) (by positivity)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hprod2 : ((d : ℝ) * η) * M_c ≤ ε / (2 * M_W) := by
        calc ((d : ℝ) * η) * M_c
            ≤ ((d : ℝ) * (ε / (2 * M_W * (d : ℝ) * M_c))) * M_c := by gcongr
          _ = ε / (2 * M_W) := by field_simp [hd_pos.ne', hM_W.ne', hM_c.ne']
      exact hprod1.trans hprod2
    have hsum_abs : |∑ j : Fin d, fb.repr w j * (Q.coeff j.1 - c j.1)| ≤
        ∑ j : Fin d, |fb.repr w j| * (ε / (2 * M_W)) := by
      calc |∑ j : Fin d, fb.repr w j * (Q.coeff j.1 - c j.1)|
          ≤ ∑ j : Fin d, |fb.repr w j * (Q.coeff j.1 - c j.1)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |fb.repr w j| * |Q.coeff j.1 - c j.1| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin d, |fb.repr w j| * (ε / (2 * M_W)) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff_bound j) (abs_nonneg _)
    rw [← Finset.sum_mul] at hsum_abs
    have hsum_w : ∑ j : Fin d, |fb.repr w j| < M_W := by
      have h1 : ∑ j : Fin d, |fb.repr w j| ≤ ∑ w' ∈ S_W, ∑ j : Fin d, |fb.repr w' j| :=
        Finset.single_le_sum (f := fun w' => ∑ j : Fin d, |fb.repr w' j|)
          (fun w' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hw
      linarith
    calc |∑ j : Fin d, fb.repr w j * (Q.coeff j.1 - c j.1)|
        ≤ (∑ j : Fin d, |fb.repr w j|) * (ε / (2 * M_W)) := hsum_abs
      _ < M_W * (ε / (2 * M_W)) := by
          exact mul_lt_mul_of_pos_right hsum_w (by positivity)
      _ = ε / 2 := by field_simp [hM_W.ne']
      _ < ε := by linarith
  · let C₁' : Module.End ℝ W₀ := C₁ - κ.smulRight b₀
    let a : ℕ → ℝ := Q.coeff
    have had : a d = 1 := by
      dsimp [a]; rw [← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff]
    have hC₁'_zero : C₁' (fb ⟨0, hd⟩) = -(a 0) • b₀ := by
      change C₁ (fb ⟨0, hd⟩) - (κ.smulRight b₀) (fb ⟨0, hd⟩) = -(a 0) • b₀
      rw [LinearMap.smulRight_apply, hC₁_zero, Module.Basis.constr_basis]
      rw [sub_eq_add_neg, ← neg_smul, ← add_smul]
      congr 1
      dsimp [a]
      ring
    have hC₁'_succ : ∀ k : ℕ, ∀ hk : k + 1 < d,
        C₁' (fb ⟨k + 1, hk⟩) = fb ⟨k, by omega⟩ - a (k + 1) • b₀ := by
      intro k hk
      change C₁ (fb ⟨k + 1, hk⟩) - (κ.smulRight b₀) (fb ⟨k + 1, hk⟩) = fb ⟨k, by omega⟩ - a (k + 1) • b₀
      rw [LinearMap.smulRight_apply, hC₁_succ k hk, Module.Basis.constr_basis]
      rw [sub_sub, ← add_smul]
      congr 2
      dsimp [a]
      ring
    let p_seg : ℕ → ℝ[X] :=
      fun k => ∑ i ∈ Finset.Icc (d - k) d, Polynomial.C (a i) * Polynomial.X ^ (i - (d - k))
    have hp_seg_0 : p_seg 0 = 1 := by
      dsimp [p_seg]
      simp [Finset.Icc_self, had]
    have hp_seg_d : p_seg d = Q := by
      dsimp [p_seg]
      rw [tsub_self]
      ext m
      simp only [tsub_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m ≤ d
      · rw [Finset.sum_eq_single m]
        · simp [a]
        · intro i _ him; simp [him.symm]
        · intro h; exfalso; apply h; rw [Finset.mem_Icc]; exact ⟨Nat.zero_le m, hm⟩
      · rw [Finset.sum_eq_zero]
        · have : Q.natDegree < m := by omega
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt this).symm
        · intro i hi
          rw [Finset.mem_Icc] at hi
          simp [show m ≠ i by omega]
    have hp_seg_step : ∀ k : ℕ, k < d →
        p_seg (k + 1) = Polynomial.X * p_seg k + Polynomial.C (a (d - (k + 1))) := by
      intro k hk
      dsimp [p_seg]
      have hIcc : Finset.Icc (d - (k + 1)) d = insert (d - (k + 1)) (Finset.Icc (d - k) d) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : d - (k + 1) ∉ Finset.Icc (d - k) d := by
        simp only [Finset.mem_Icc, not_and]; omega
      rw [hIcc, Finset.sum_insert hnot, tsub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [← mul_assoc, Polynomial.X_mul_C, mul_assoc, ← pow_succ']
      congr 2
      omega
    have hp_seg_eval : ∀ k : ℕ, ∀ hk : k ≤ d,
        (k < d → (aeval C₁' (p_seg k)) b₀ = fb ⟨d - 1 - k, by omega⟩) ∧
        (k = d → (aeval C₁' (p_seg k)) b₀ = 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨fun hlt => ?_, fun heq => by omega⟩
        rw [hp_seg_0, map_one, Module.End.one_apply]
        have hidx : (⟨d - 1 - 0, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext rfl
        rw [hidx, hfb_last]
      | succ k ih =>
        intro hk
        have ih_lt : (aeval C₁' (p_seg k)) b₀ = fb ⟨d - 1 - k, by omega⟩ :=
          (ih (by omega)).1 (by omega)
        rw [hp_seg_step k (by omega), map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
          ih_lt]
        simp only [Algebra.algebraMap_eq_smul_one, aeval_X, aeval_C, LinearMap.smul_apply,
          Module.End.one_apply]
        constructor
        · intro hlt
          have hpos : 0 < d - 1 - k := by omega
          have hidx : d - 1 - k = (d - 1 - (k + 1)) + 1 := by omega
          have heq1 : (⟨d - 1 - k, by omega⟩ : Fin d) = ⟨(d - 1 - (k + 1)) + 1, by omega⟩ :=
            Fin.ext hidx
          rw [heq1, hC₁'_succ (d - 1 - (k + 1)) (by omega)]
          have hidx2 : d - (k + 1) = (d - 1 - (k + 1)) + 1 := by omega
          rw [hidx2]
          abel
        · intro heq
          have hz : (⟨d - 1 - k, by omega⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
          have hz2 : d - (k + 1) = 0 := by omega
          rw [hz, hC₁'_zero, hz2, neg_smul, neg_add_cancel]
    have hfb_in_span : ∀ j : Fin d,
        fb j ∈ Submodule.span ℝ (Set.range fun i : Fin d => (C₁' ^ i.1) b₀) := by
      intro j
      have hev := (hp_seg_eval (d - 1 - j.1) (by omega)).1 (by omega)
      have hidx : (⟨d - 1 - (d - 1 - j.1), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      rw [hidx] at hev
      rw [← hev]
      refine aeval_mem_span_pow_of_natDegree_lt C₁' b₀ (p_seg (d - 1 - j.1)) ?_
      dsimp [p_seg]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hd, fun i hi => ?_⟩
      rw [Finset.mem_Icc] at hi
      calc (Polynomial.C (a i) * Polynomial.X ^ (i - (d - (d - 1 - j.1)))).natDegree
          ≤ (Polynomial.C (a i)).natDegree + (Polynomial.X ^ (i - (d - (d - 1 - j.1)))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (i - (d - (d - 1 - j.1))) := by simp
        _ < d := by omega
    have hspan_C₁' : Submodule.span ℝ (Set.range fun i : Fin d => (C₁' ^ i.1) b₀) = ⊤ := by
      rw [eq_top_iff, ← fb.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hfb_in_span j
    have hli_C₁' : LinearIndependent ℝ (fun i : Fin d => (C₁' ^ i.1) b₀) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan_C₁'.ge (by rw [hfin, Fintype.card_fin])
    have hQ_zero : aeval C₁' Q = 0 := by
      have hQd : (aeval C₁' Q) b₀ = 0 := by
        rw [← hp_seg_d]
        exact (hp_seg_eval d le_rfl).2 rfl
      refine LinearMap.ext fun x => ?_
      change (aeval C₁' Q) x = 0
      have hx : x ∈ Submodule.span ℝ (Set.range fun i : Fin d => (C₁' ^ i.1) b₀) :=
        hspan_C₁'.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨i, rfl⟩ := hy
        have hcomm : (aeval C₁' Q) ((C₁' ^ i.1) b₀) = (C₁' ^ i.1) ((aeval C₁' Q) b₀) := by
          have h1 : aeval C₁' Q * aeval C₁' (Polynomial.X ^ i.1 : ℝ[X]) =
              aeval C₁' (Polynomial.X ^ i.1 : ℝ[X]) * aeval C₁' Q := by
            rw [← map_mul, ← map_mul, mul_comm]
          simpa using LinearMap.congr_fun h1 b₀
        rw [hcomm, hQd, map_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul t x _ hx => rw [map_smul, hx, smul_zero]
    have hmin_dvd_Q : minpoly ℝ C₁' ∣ Q := minpoly.dvd ℝ C₁' hQ_zero
    have hmin_deg : d ≤ (minpoly ℝ C₁').natDegree := by
      by_contra hlt
      have hlt' : (minpoly ℝ C₁').natDegree < d := by omega
      have hmin_eval : (aeval C₁' (minpoly ℝ C₁')) b₀ = 0 := by
        rw [minpoly.aeval ℝ C₁', LinearMap.zero_apply]
      rw [Polynomial.as_sum_range' (minpoly ℝ C₁') d hlt'] at hmin_eval
      simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
        at hmin_eval
      rw [← Fin.sum_univ_eq_sum_range (fun i => (minpoly ℝ C₁').coeff i • (C₁' ^ i) b₀)] at hmin_eval
      have hcoeff0 := Fintype.linearIndependent_iff.mp hli_C₁' _ hmin_eval
      have hm_ne : minpoly ℝ C₁' ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral C₁')
      have hlc : (minpoly ℝ C₁').coeff (minpoly ℝ C₁').natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hm_ne
      exact hlc (hcoeff0 ⟨(minpoly ℝ C₁').natDegree, hlt'⟩)
    have hmin_eq_Q : minpoly ℝ C₁' = Q :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral C₁'))
        hQ_monic hmin_dvd_Q (by omega)).symm
    have hchar_eq_Q : C₁'.charpoly = Q := by
      refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_monic
        (LinearMap.charpoly_monic C₁') ?_ (by rw [hQ_deg, LinearMap.charpoly_natDegree, hfin])
      rw [← hmin_eq_Q]
      exact LinearMap.minpoly_dvd_charpoly C₁'
    rw [hchar_eq_Q]
    intro z hz
    have hQ_eval : (Q.map (algebraMap ℝ ℂ)).eval z =
        (r : ℂ) ^ d * (P.map (algebraMap ℝ ℂ)).eval (z / (r : ℂ)) := by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hP_sum : P = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j := by
        rw [← hP_deg]
        exact Polynomial.as_sum_range_C_mul_X_pow P
      dsimp [Q]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      conv_rhs => rw [hP_sum]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjle : j ≤ d := by omega
      have hpow_div : (r : ℂ) ^ (d - j) * z ^ j = (r : ℂ) ^ d * (z ^ j / (r : ℂ) ^ j) := by
        conv_rhs => rw [← Nat.sub_add_cancel hjle]
        rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j hr0)]
      simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow, div_pow]
      rw [mul_right_comm ((r : ℂ) ^ (d - j)), hpow_div]
      ring
    rw [Polynomial.IsRoot, hQ_eval, mul_eq_zero] at hz
    rcases hz with hr0 | hProot
    · exact absurd (eq_zero_of_pow_eq_zero hr0) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    · have hnorm_div : ‖z / (r : ℂ)‖ ≤ 1 := hC₁ (z / (r : ℂ)) hProot
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_one hr_pos] at hnorm_div
      exact hnorm_div.trans_lt hr_lt

lemma controllable_perturb {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (A : Module.End ℝ V) (B : (Fin m → ℝ) →ₗ[ℝ] V)
    (hAB : Controllable A B) (hA : AllRootsInClosedDisk A.charpoly)
    (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : V →ₗ[ℝ] (Fin m → ℝ),
      (∀ v ∈ S, ∀ i : Fin m, |K v i| < δ) ∧
      AllRootsInOpenDisk (A - B.comp K).charpoly := by
  suffices h : ∀ (N_unit : ℕ) (A : Module.End ℝ V),
      Controllable A B → AllRootsInClosedDisk A.charpoly → unitRootCount A.charpoly ≤ N_unit →
      ∀ (S : Finset V) (δ : ℝ), 0 < δ →
      ∃ K : V →ₗ[ℝ] (Fin m → ℝ),
        (∀ v ∈ S, ∀ i : Fin m, |K v i| < δ) ∧
        AllRootsInOpenDisk (A - B.comp K).charpoly from
    h (unitRootCount A.charpoly) A hAB hA le_rfl S δ hδ
  intro N_unit
  induction N_unit using Nat.strong_induction_on with | h N_unit ih =>
  intro A hAB hA hN_le S δ hδ
  by_cases hzero : unitRootCount A.charpoly = 0
  · refine ⟨0, fun v _ i => by simpa using hδ, ?_⟩
    rw [LinearMap.comp_zero, sub_zero]
    exact allRootsInOpenDisk_of_unitRootCount_zero (LinearMap.charpoly_monic A).ne_zero hA hzero
  · have hpos : 0 < unitRootCount A.charpoly := Nat.pos_of_ne_zero hzero
    obtain ⟨p, μ, hp_monic, hp_irr, hp_deg, hp_unit, hp_root, hμ_root, hμ_norm, hp_form, hdvd⟩ :=
      exists_unit_factor_of_unitRootCount_pos (LinearMap.charpoly_monic A).ne_zero hpos
    have hp_deg1 : 1 ≤ p.natDegree := by rcases hp_deg with h1 | h2 <;> omega
    obtain ⟨a, q, ha, hchar, hndvd⟩ :=
      exists_pow_mul_not_dvd (LinearMap.charpoly_monic A).ne_zero hp_deg1 hp_monic hdvd
    obtain ⟨hV₁_inv, hV₂_inv, hV₁V₂, hnontriv⟩ :=
      primary_split A hchar hp_irr hndvd hμ_root hp_root
    let V₁ : Submodule ℝ V := LinearMap.ker (aeval A (p ^ a))
    let V₂ : Submodule ℝ V := LinearMap.ker (aeval A q)
    let eV : (V₁ × V₂) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl V₁ V₂ hV₁V₂
    let π₁ : V →ₗ[ℝ] V₁ := LinearMap.fst ℝ V₁ V₂ ∘ₗ eV.symm.toLinearMap
    have hπ₁_left : ∀ x : V₁, π₁ (x : V) = x := fun x => by
      simp [π₁, eV]
    have hπ₁_right : ∀ x : V, x - (π₁ x : V) ∈ V₂ := fun x => by
      have hx : eV (eV.symm x) = x := eV.apply_symm_apply x
      have hsplit : x = ((eV.symm x).1 : V) + ((eV.symm x).2 : V) := by
        conv_lhs => rw [← hx]
        simp [eV, Submodule.coe_prodEquivOfIsCompl']
      have hsub : x - (π₁ x : V) = ((eV.symm x).2 : V) := by
        change x - ((eV.symm x).1 : V) = ((eV.symm x).2 : V)
        exact sub_eq_of_eq_add' hsplit
      rw [hsub]
      exact (eV.symm x).2.2
    let A₁ : Module.End ℝ V₁ := A.restrict hV₁_inv
    let B₁ : (Fin m → ℝ) →ₗ[ℝ] V₁ := π₁.comp B
    have hπ₁_comm : ∀ x : V, π₁ (A x) = A₁ (π₁ x) := by
      intro x
      have hx : x = (π₁ x : V) + (x - (π₁ x : V)) := by abel
      have hmem2 : A (x - (π₁ x : V)) ∈ V₂ := hV₂_inv _ (hπ₁_right x)
      have hmem1 : A (π₁ x : V) = ((A₁ (π₁ x)) : V) := rfl
      have heq : A x = ((A₁ (π₁ x)) : V) + A (x - (π₁ x : V)) := by
        conv_lhs => rw [hx, map_add, hmem1]
      have hsymm : eV.symm (A x) = (A₁ (π₁ x), ⟨A (x - (π₁ x : V)), hmem2⟩) := by
        rw [eV.symm_apply_eq]
        exact heq
      change (eV.symm (A x)).1 = A₁ (π₁ x)
      rw [hsymm]
    have hAB₁ : Controllable A₁ B₁ := by
      intro p₀ hp₀ hBp₀
      let p' : Submodule ℝ V := p₀.comap π₁
      have hp'_inv : ∀ x ∈ p', A x ∈ p' := by
        intro x hx
        rw [Submodule.mem_comap] at hx ⊢
        rw [hπ₁_comm]
        exact hp₀ _ hx
      have hBp' : LinearMap.range B ≤ p' := by
        rintro _ ⟨u, rfl⟩
        rw [Submodule.mem_comap]
        exact hBp₀ ⟨u, rfl⟩
      have htop := hAB p' hp'_inv hBp'
      rw [eq_top_iff]
      intro x _
      have hx : (x : V) ∈ p' := htop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_comap, hπ₁_left] at hx
      exact hx
    have hpa_zero : aeval A₁ (p ^ a) = 0 := by
      ext x
      have hcomm : ∀ (R : ℝ[X]) (y : V₁), ((aeval A₁ R) y : V) = (aeval A R) (y : V) := by
        intro R
        induction R using Polynomial.induction_on' with
        | add R₁ R₂ ih₁ ih₂ => intro y; simp [map_add, ih₁, ih₂]
        | monomial k c =>
          intro y
          have hpow : ∀ (e : ℕ) (z : V₁), ((A₁ ^ e) z : V) = (A ^ e) (z : V) := by
            intro e
            induction e with
            | zero => intro z; simp
            | succ e ihe => intro z; simp [pow_succ', Module.End.mul_apply, ihe, A₁]
          simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
      rw [hcomm (p ^ a) x, LinearMap.mem_ker.mp x.2]
      simp
    let N₁ : Module.End ℝ V₁ := aeval A₁ p
    have hN₁a : N₁ ^ a = 0 := by
      dsimp [N₁]
      rw [← map_pow, hpa_zero]
    have hex_nil : ∃ k : ℕ, N₁ ^ k = 0 := ⟨a, hN₁a⟩
    classical
    let s : ℕ := Nat.find hex_nil
    have hs0 : N₁ ^ s = 0 := Nat.find_spec hex_nil
    have hs1 : 1 ≤ s := by
      by_contra hlt
      have hs_eq0 : s = 0 := by omega
      rw [hs_eq0, pow_zero] at hs0
      exact one_ne_zero hs0
    have hsm1_ne0 : N₁ ^ (s - 1) ≠ 0 := Nat.find_min hex_nil (by omega)
    have hcomm_N : Commute (N₁ ^ (s - 1)) A₁ := by
      have h1 : N₁ ^ (s - 1) = aeval A₁ (p ^ (s - 1)) := (map_pow (aeval A₁) p (s - 1)).symm
      rw [h1]
      have h2 : aeval A₁ (p ^ (s - 1)) * aeval A₁ (Polynomial.X : ℝ[X]) =
          aeval A₁ (Polynomial.X : ℝ[X]) * aeval A₁ (p ^ (s - 1)) := by
        rw [← map_mul, ← map_mul, mul_comm]
      simpa [Commute, SemiconjBy] using h2
    have hNB_ne0 : (N₁ ^ (s - 1)).comp B₁ ≠ 0 :=
      controllable_commute_comp_ne_zero hAB₁ hcomm_N hsm1_ne0
    have hu_ex : ∃ u : Fin m → ℝ, (N₁ ^ (s - 1)) (B₁ u) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hNB_ne0
      exact LinearMap.ext fun u => hall u
    obtain ⟨u, hu⟩ := hu_ex
    let b₁ : V₁ := B₁ u
    let y : V₁ := (N₁ ^ (s - 1)) b₁
    let bV₁ := Module.finBasis ℝ V₁
    have hφ_ex : ∃ i₀ : Fin (Module.finrank ℝ V₁), bV₁.coord i₀ y ≠ 0 := by
      by_contra hall
      push Not at hall
      have hy0 : y ≠ 0 := hu
      apply hy0
      rw [← bV₁.sum_repr y]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← bV₁.coord_apply i y, hall i, zero_smul]
    obtain ⟨i₀, hφ⟩ := hφ_ex
    let φ : V₁ →ₗ[ℝ] ℝ := bV₁.coord i₀
    have hφ' : φ ((N₁ ^ (s - 1)) b₁) ≠ 0 := hφ
    have hquot : ∃ (U : Submodule ℝ V₁) (hU : ∀ x ∈ U, A₁ x ∈ U) (d : ℕ),
        1 ≤ d ∧ Module.finrank ℝ (V₁ ⧸ U) = d ∧
        Submodule.span ℝ (Set.range fun i : Fin d =>
          ((U.mapQ U A₁ (fun x hx => hU x hx)) ^ i.1) (U.mkQ b₁)) = ⊤ := by
      rcases hp_form with ⟨him, rfl⟩ | ⟨him, rfl⟩
      · have hN₁_eq : N₁ = A₁ - μ.re • (1 : Module.End ℝ V₁) := by
          simp [N₁, Algebra.algebraMap_eq_smul_one]
        rw [hN₁_eq] at hs0 hφ'
        obtain ⟨U, hU, hfin, hspan⟩ := cyclic_quotient_deg_one A₁ b₁ μ.re s hs1 hs0 φ hφ'
        exact ⟨U, hU, s, hs1, hfin, hspan⟩
      · have hnormSq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
          have h1 : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hμ_norm, one_pow]
          rwa [Complex.normSq_apply, ← sq, ← sq] at h1
        have hc2 : μ.re ^ 2 < 1 := by
          have : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him
          linarith
        have hN₁_eq : N₁ = A₁ ^ 2 - (2 * μ.re) • A₁ + (1 : Module.End ℝ V₁) := by
          simp [N₁, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
        rw [hN₁_eq] at hs0 hφ'
        obtain ⟨U, hU, hfin, hspan⟩ := cyclic_quotient_deg_two A₁ b₁ μ.re hc2 s hs1 hs0 φ hφ'
        exact ⟨U, hU, 2 * s, by omega, hfin, hspan⟩
    obtain ⟨U, hU_inv, d, hd1, hU_fin, hU_span⟩ := hquot
    let U' : Submodule ℝ V := U.map V₁.subtype ⊔ V₂
    have hU'_inv : ∀ x ∈ U', A x ∈ U' := by
      intro x hx
      rw [Submodule.mem_sup] at hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      rw [Submodule.mem_map] at hx₁
      obtain ⟨y₁, hy₁, rfl⟩ := hx₁
      rw [map_add]
      refine Submodule.add_mem_sup ?_ (hV₂_inv x₂ hx₂)
      exact Submodule.mem_map.mpr ⟨A₁ y₁, hU_inv y₁ hy₁, rfl⟩
    let fwd : (V₁ ⧸ U) →ₗ[ℝ] (V ⧸ U') := U.liftQ (U'.mkQ.comp V₁.subtype) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U').mpr]
      exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hx))
    let bwd : (V ⧸ U') →ₗ[ℝ] (V₁ ⧸ U) := U'.liftQ (U.mkQ.comp π₁) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).mpr]
      rw [Submodule.mem_sup] at hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      rw [Submodule.mem_map] at hx₁
      obtain ⟨y₁, hy₁, rfl⟩ := hx₁
      have hπ_sum : π₁ ((y₁ : V) + x₂) = y₁ := by
        rw [map_add, hπ₁_left]
        have hπ₂ : π₁ x₂ = 0 := by
          change (eV.symm x₂).1 = 0
          rw [Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero V₁ V₂ hV₁V₂]
          exact hx₂
        rw [hπ₂, add_zero]
      dsimp only [Submodule.coe_subtype]
      rwa [hπ_sum])
    have hfwd_bwd : ∀ z : V ⧸ U', fwd (bwd z) = z := by
      intro z
      obtain ⟨x, rfl⟩ := U'.mkQ_surjective z
      simp only [bwd, fwd, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.coe_subtype]
      rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← sub_eq_zero, ← map_sub,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr]
      exact Submodule.mem_sup_right (by simpa using (V₂.neg_mem (hπ₁_right x)))
    have hbwd_fwd : ∀ z : V₁ ⧸ U, bwd (fwd z) = z := by
      intro z
      obtain ⟨y₁, rfl⟩ := U.mkQ_surjective z
      simp [bwd, fwd, hπ₁_left]
    let qQU : (V₁ ⧸ U) ≃ₗ[ℝ] (V ⧸ U') := LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hfwd_bwd)
      (LinearMap.ext hbwd_fwd)
    let C₁ : Module.End ℝ (V₁ ⧸ U) := U.mapQ U A₁ (fun x hx => hU_inv x hx)
    let C' : Module.End ℝ (V ⧸ U') := U'.mapQ U' A (fun x hx => hU'_inv x hx)
    have hq_conj : qQU.conj C₁ = C' := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨x, rfl⟩ := U'.mkQ_surjective z
      change fwd (C₁ (bwd (U'.mkQ x))) = C' (U'.mkQ x)
      simp only [bwd, fwd, C₁, C', Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mapQ_apply]
      rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← sub_eq_zero, ← map_sub,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr]
      have hdiff : ((A₁ (π₁ x) : V) - A x) = -A (x - (π₁ x : V)) := by
        change A (π₁ x : V) - A x = -A (x - (π₁ x : V))
        rw [map_sub]; abel
      dsimp only [Submodule.coe_subtype]
      rw [hdiff]
      exact Submodule.mem_sup_right (V₂.neg_mem (hV₂_inv _ (hπ₁_right x)))
    have hC'_fin : Module.finrank ℝ (V ⧸ U') = d := by
      rw [← qQU.finrank_eq, hU_fin]
    have hC'_span : Submodule.span ℝ (Set.range fun i : Fin d => (C' ^ i.1) (U'.mkQ (B u))) = ⊤ := by
      have hq_b : qQU (U.mkQ b₁) = U'.mkQ (B u) := by
        change fwd (U.mkQ (π₁ (B u))) = U'.mkQ (B u)
        simp only [fwd, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          Submodule.coe_subtype]
        rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← sub_eq_zero, ← map_sub,
          Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr]
        exact Submodule.mem_sup_right (by simpa using (V₂.neg_mem (hπ₁_right (B u))))
      have hq_pow : ∀ i : ℕ, qQU ((C₁ ^ i) (U.mkQ b₁)) = (C' ^ i) (U'.mkQ (B u)) := by
        intro i
        rw [← hq_conj]
        induction i with
        | zero => simpa only [pow_zero, Module.End.one_apply] using hq_b
        | succ i ihi =>
          simp only [pow_succ', Module.End.mul_apply]
          rw [← ihi, LinearEquiv.conj_apply]
          simp
      have hmap_top : Submodule.map qQU.toLinearMap ⊤ = ⊤ := by
        rw [← LinearMap.range_eq_map]
        exact LinearMap.range_eq_top.mpr qQU.surjective
      rw [← hmap_top, ← hU_span, Submodule.map_span, ← Set.range_comp]
      congr 1
      ext x
      simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, hq_pow i.1⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, (hq_pow i.1).symm⟩
    have hA_fac : A.charpoly = C'.charpoly * (A.restrict hU'_inv).charpoly :=
      charpoly_eq_mul_of_invariant A U' hU'_inv
    have hC'_closed : AllRootsInClosedDisk C'.charpoly :=
      allRootsInClosedDisk_of_dvd (LinearMap.charpoly_monic A).ne_zero
        (hA_fac ▸ dvd_mul_right _ _) hA
    have hC'_unit : ∀ z : ℂ, Polynomial.IsRoot (C'.charpoly.map (algebraMap ℝ ℂ)) z → ‖z‖ = 1 := by
      intro z hz
      have hC₁_pa : aeval C₁ (p ^ a) = 0 := by
        refine LinearMap.ext fun y => ?_
        obtain ⟨x, rfl⟩ := U.mkQ_surjective y
        change (aeval C₁ (p ^ a)) (U.mkQ x) = 0
        rw [← mkQ_aeval_apply A₁ U hU_inv, hpa_zero, LinearMap.zero_apply, map_zero]
      have hconj_aeval : ∀ R : ℝ[X], aeval C' R = qQU.conj (aeval C₁ R) := by
        intro R
        induction R using Polynomial.induction_on' with
        | add R₁ R₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial k r =>
          have hpow_conj : ∀ e : ℕ, C' ^ e = qQU.conj (C₁ ^ e) := by
            intro e
            induction e with
            | zero => ext z; simp
            | succ e ihe =>
              rw [pow_succ, pow_succ, ihe, ← hq_conj]
              ext z; simp
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow_conj]
          ext z; simp
      have hC'_pa : aeval C' (p ^ a) = 0 := by
        rw [hconj_aeval, hC₁_pa, map_zero]
      have hz_pa := isRoot_of_aeval_eq_zero_of_isRoot_charpoly C' hC'_pa hz
      rw [Polynomial.IsRoot, Polynomial.map_pow, Polynomial.eval_pow, pow_eq_zero_iff] at hz_pa
      · exact hp_unit z hz_pa
      · omega
    have hC'_count : unitRootCount C'.charpoly = d := by
      rw [unitRootCount_eq_natDegree_of_unit (LinearMap.charpoly_monic C') hC'_unit,
        LinearMap.charpoly_natDegree, hC'_fin]
    let M_u : ℝ := 1 + ∑ i : Fin m, |u i|
    have hM_u : 0 < M_u := by
      have hnonneg : 0 ≤ ∑ i : Fin m, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    let ε : ℝ := δ / (2 * M_u)
    have hε : 0 < ε := by positivity
    obtain ⟨κ, hκ_small, hκ_open⟩ := single_input_pole_placement C' (U'.mkQ (B u)) hd1 hC'_fin
      hC'_span hC'_closed (S.image U'.mkQ) ε hε
    let K₁ : V →ₗ[ℝ] (Fin m → ℝ) := (κ.comp U'.mkQ).smulRight u
    have hK₁_small : ∀ v ∈ S, ∀ i : Fin m, |K₁ v i| < δ / 2 := by
      intro v hv i
      simp only [K₁, LinearMap.smulRight_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul]
      have hκ_lt : |κ (U'.mkQ v)| < ε := hκ_small (U'.mkQ v) (Finset.mem_image_of_mem _ hv)
      have hui_le : |u i| < M_u := by
        have h1 : |u i| ≤ ∑ j : Fin m, |u j| :=
          Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg (u j))
            (Finset.mem_univ i)
        linarith
      calc |κ (U'.mkQ v) * u i| = |κ (U'.mkQ v)| * |u i| := abs_mul _ _
        _ ≤ ε * |u i| := mul_le_mul_of_nonneg_right hκ_lt.le (abs_nonneg _)
        _ < ε * M_u := mul_lt_mul_of_pos_left hui_le hε
        _ = δ / 2 := by dsimp [ε]; field_simp [hM_u.ne']
    let A' : Module.End ℝ V := A - B.comp K₁
    have hU'_inv' : ∀ x ∈ U', A' x ∈ U' := by
      intro x hx
      have hK₁x : K₁ x = 0 := by
        simp [K₁, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr hx]
      simp [A', hK₁x, hU'_inv x hx]
    have hA'_res : A'.restrict hU'_inv' = A.restrict hU'_inv := by
      ext x
      have hK₁x : K₁ (x : V) = 0 := by
        simp [K₁, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr x.2]
      simp [A', hK₁x]
    have hA'_mapQ : U'.mapQ U' A' (fun x hx => hU'_inv' x hx) = C' - κ.smulRight (U'.mkQ (B u)) := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨x, rfl⟩ := U'.mkQ_surjective z
      change U'.mkQ (A' x) = C' (U'.mkQ x) - κ (U'.mkQ x) • U'.mkQ (B u)
      simp only [A', LinearMap.sub_apply, LinearMap.comp_apply, K₁, LinearMap.smulRight_apply,
        map_sub, map_smul, C', Submodule.mkQ_apply, Submodule.mapQ_apply]
    have hA'_char : A'.charpoly =
        (C' - κ.smulRight (U'.mkQ (B u))).charpoly * (A.restrict hU'_inv).charpoly := by
      rw [charpoly_eq_mul_of_invariant A' U' hU'_inv', hA'_mapQ, hA'_res]
    have hres_closed : AllRootsInClosedDisk (A.restrict hU'_inv).charpoly :=
      allRootsInClosedDisk_of_dvd (LinearMap.charpoly_monic A).ne_zero
        (hA_fac ▸ dvd_mul_left _ _) hA
    have hA'_closed : AllRootsInClosedDisk A'.charpoly := by
      intro z hz
      rw [hA'_char, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hz
      rcases hz with hz1 | hz2
      · exact (hκ_open z hz1).le
      · exact hres_closed z hz2
    have hA'_count : unitRootCount A'.charpoly < unitRootCount A.charpoly := by
      rw [hA'_char, hA_fac,
        unitRootCount_mul (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero,
        unitRootCount_mul (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero,
        unitRootCount_eq_zero_of_open hκ_open, hC'_count, zero_add]
      omega
    have hAB' : Controllable A' B := controllable_sub hAB K₁
    obtain ⟨K₂, hK₂_small, hK₂_open⟩ :=
      ih (unitRootCount A'.charpoly) (by omega) A' hAB' hA'_closed le_rfl S (δ / 2) (by linarith)
    refine ⟨K₁ + K₂, fun v hv i => ?_, ?_⟩
    · simp only [LinearMap.add_apply, Pi.add_apply]
      calc |K₁ v i + K₂ v i| ≤ |K₁ v i| + |K₂ v i| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hK₁_small v hv i) (hK₂_small v hv i)
        _ = δ := add_halves δ
    · rw [LinearMap.comp_add, sub_add_eq_sub_sub]
      exact hK₂_open

lemma closure_rho_lt_one_eq {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (_hN : N ≠ 0) (hE : {X : Matrix (Fin m) (Fin n) ℝ | OMA.S_mo_302001.rho (M - N * X) < 1}.Nonempty) :
    closure {X : Matrix (Fin m) (Fin n) ℝ | OMA.S_mo_302001.rho (M - N * X) < 1} =
      {X : Matrix (Fin m) (Fin n) ℝ | OMA.S_mo_302001.rho (M - N * X) ≤ 1} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun X (hX : OMA.S_mo_302001.rho (M - N * X) < 1) =>
      (le_of_lt hX : OMA.S_mo_302001.rho (M - N * X) ≤ 1)) ?_
    have hcont : Continuous (fun X : Matrix (Fin m) (Fin n) ℝ => M - N * X) := by
      refine continuous_const.sub ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
      exact (continuous_apply j).comp (continuous_apply k)
    exact isClosed_rho_le_one.preimage hcont
  · intro X₁ hX₁
    have happrox : ∀ δ : ℝ, 0 < δ → ∃ X : Matrix (Fin m) (Fin n) ℝ,
        OMA.S_mo_302001.rho (M - N * X) < 1 ∧ ∀ i j, |X i j - X₁ i j| < δ := by
      intro δ hδ
      obtain ⟨X₀, hX₀⟩ := hE
      let A₀ : Module.End ℝ (Fin n → ℝ) := (M - N * X₁).mulVecLin
      let B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := N.mulVecLin
      let C : Submodule ℝ (Fin n → ℝ) := ⨆ j : ℕ, LinearMap.range ((A₀ ^ j).comp B)
      have hBC : LinearMap.range B ≤ C := by
        have := le_iSup (fun j : ℕ => LinearMap.range ((A₀ ^ j).comp B)) 0
        simpa [Module.End.one_eq_id] using this
      have hC_inv : ∀ x ∈ C, A₀ x ∈ C := by
        intro x hx
        induction hx using Submodule.iSup_induction' with
        | mem j y hy =>
          obtain ⟨u, rfl⟩ := hy
          have hj : ((A₀ ^ (j + 1)).comp B) u = A₀ (((A₀ ^ j).comp B) u) := by
            simp [pow_succ']
          rw [← hj]
          exact Submodule.mem_iSup_of_mem (j + 1) ⟨u, rfl⟩
        | zero => simp
        | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add]; exact C.add_mem hx₁ hx₂
      let B_C : (Fin m → ℝ) →ₗ[ℝ] C := B.codRestrict C fun u => hBC ⟨u, rfl⟩
      have hAB_C : Controllable (A₀.restrict hC_inv) B_C := by
        intro p hp hBp
        let p' : Submodule ℝ (Fin n → ℝ) := p.map C.subtype
        have hp'_inv : ∀ x ∈ p', A₀ x ∈ p' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨(A₀.restrict hC_inv) x, hp x hx, rfl⟩
        have hBp' : LinearMap.range B ≤ p' := by
          rintro _ ⟨u, rfl⟩
          exact ⟨B_C u, hBp ⟨u, rfl⟩, rfl⟩
        have hC_le : C ≤ p' := by
          refine iSup_le fun j => ?_
          induction j with
          | zero => simpa [Module.End.one_eq_id] using hBp'
          | succ j ih =>
            rintro _ ⟨u, rfl⟩
            have : ((A₀ ^ (j + 1)).comp B) u = A₀ (((A₀ ^ j).comp B) u) := by simp [pow_succ']
            rw [this]
            exact hp'_inv _ (ih ⟨u, rfl⟩)
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy, hyx⟩ := hC_le x.2
        rwa [← Subtype.ext hyx]
      have hA₀_char : A₀.charpoly =
          (C.mapQ C A₀ (fun x hx => hC_inv x hx)).charpoly * (A₀.restrict hC_inv).charpoly :=
        charpoly_eq_mul_of_invariant A₀ C hC_inv
      have hA₀_closed : AllRootsInClosedDisk A₀.charpoly := by
        rw [Matrix.charpoly_mulVecLin]
        exact (rho_le_one_iff (M - N * X₁)).mp hX₁
      have hC_closed : AllRootsInClosedDisk (A₀.restrict hC_inv).charpoly := by
        apply allRootsInClosedDisk_of_dvd (LinearMap.charpoly_monic A₀).ne_zero
        · rw [hA₀_char]
          exact dvd_mul_left _ _
        · exact hA₀_closed
      obtain ⟨W, hCW⟩ := Submodule.exists_isCompl C
      let π_C : (Fin n → ℝ) →ₗ[ℝ] C := C.projectionOnto W hCW
      let S : Finset C := Finset.univ.image fun j : Fin n => π_C (Pi.single j 1)
      obtain ⟨K_C, hK_C_small, hK_C_open⟩ := controllable_perturb (A₀.restrict hC_inv) B_C hAB_C hC_closed S δ hδ
      let K : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := K_C.comp π_C
      let X : Matrix (Fin m) (Fin n) ℝ := X₁ + LinearMap.toMatrix' K
      refine ⟨X, ?_, ?_⟩
      · rw [rho_lt_one_iff, ← Matrix.charpoly_mulVecLin]
        have hmul : (M - N * X).mulVecLin = A₀ - B.comp K := by
          refine LinearMap.ext fun v => ?_
          dsimp only [X, A₀, B]
          have hKV : (N * LinearMap.toMatrix' K) *ᵥ v = N *ᵥ K v := by
            rw [← Matrix.mulVec_mulVec]
            congr 1
            rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
          rw [Matrix.mul_add, sub_add_eq_sub_sub, Matrix.mulVecLin_apply,
            LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
            Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.sub_mulVec, hKV]
        rw [hmul]
        have hC_inv' : ∀ x ∈ C, (A₀ - B.comp K) x ∈ C := by
          intro x hx
          exact C.sub_mem (hC_inv x hx) (hBC ⟨K x, rfl⟩)
        rw [charpoly_eq_mul_of_invariant (A₀ - B.comp K) C hC_inv']
        refine allRootsInOpenDisk_mul ?_ ?_
        · have hmapQ_eq : C.mapQ C (A₀ - B.comp K) (fun x hx => hC_inv' x hx) =
              C.mapQ C A₀ (fun x hx => hC_inv x hx) := by
            refine LinearMap.ext fun qx => Quotient.inductionOn qx fun x => ?_
            change C.mkQ ((A₀ - B.comp K) x) = C.mkQ (A₀ x)
            rw [LinearMap.sub_apply, map_sub, sub_eq_self, Submodule.mkQ_apply,
              LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero C).mpr (hBC ⟨K x, rfl⟩)]
          rw [hmapQ_eq]
          let A_sol : Module.End ℝ (Fin n → ℝ) := (M - N * X₀).mulVecLin
          have hA_sol_eq : A_sol = A₀ - B.comp (X₀ - X₁).mulVecLin := by
            refine LinearMap.ext fun v => funext fun i => ?_
            simp [A_sol, A₀, B, Matrix.mulVec_sub]
          have hC_inv_sol : ∀ x ∈ C, A_sol x ∈ C := by
            intro x hx
            rw [hA_sol_eq]
            exact C.sub_mem (hC_inv x hx) (hBC ⟨_, rfl⟩)
          have hmapQ_sol : C.mapQ C A_sol (fun x hx => hC_inv_sol x hx) =
              C.mapQ C A₀ (fun x hx => hC_inv x hx) := by
            refine LinearMap.ext fun qx => Quotient.inductionOn qx fun x => ?_
            change C.mkQ (A_sol x) = C.mkQ (A₀ x)
            rw [hA_sol_eq, LinearMap.sub_apply, map_sub, sub_eq_self, Submodule.mkQ_apply,
              LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero C).mpr (hBC ⟨_, rfl⟩)]
          apply allRootsInOpenDisk_of_dvd (Q := A_sol.charpoly)
          · rw [charpoly_eq_mul_of_invariant A_sol C hC_inv_sol, hmapQ_sol]
            exact dvd_mul_right _ _
          · rw [Matrix.charpoly_mulVecLin]
            exact (rho_lt_one_iff (M - N * X₀)).mp hX₀
        · have hres_eq : (A₀ - B.comp K).restrict hC_inv' =
              A₀.restrict hC_inv - B_C.comp K_C := by
            refine LinearMap.ext fun x => Subtype.ext ?_
            simp only [LinearMap.restrict_apply, LinearMap.sub_apply, LinearMap.comp_apply,
              B_C, Submodule.coe_sub, LinearMap.codRestrict_apply, K, π_C,
              Submodule.projectionOnto_apply_left]
          rw [hres_eq]
          exact hK_C_open
      · intro i j
        dsimp only [X, K]
        rw [Matrix.add_apply, add_sub_cancel_left, LinearMap.toMatrix'_apply]
        exact hK_C_small (π_C (Pi.single j 1)) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) i
    choose X_seq hX_mem hX_close using fun k : ℕ =>
      happrox (1 / ((k : ℝ) + 1)) (by positivity)
    refine mem_closure_of_tendsto (b := Filter.atTop) (f := X_seq) ?_ ?_
    · have hcont : Continuous (Matrix.of : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) :=
        continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
      have htend : Filter.Tendsto (fun k i j => X_seq k i j) Filter.atTop
          (𝓝 (fun i j => X₁ i j)) := by
        rw [tendsto_pi_nhds]
        intro i
        rw [tendsto_pi_nhds]
        intro j
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
        refine ⟨k₀, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by
          gcongr
        exact (hX_close k i j).trans_le (hk1.trans hk₀.le)
      exact (hcont.continuousAt (x := fun i j => X₁ i j)).tendsto.comp htend
    · exact Filter.Eventually.of_forall hX_mem

end Controllability

end OMA.Mo302001

theorem OMA.solution : type_of% @OMA.S_mo_302001.main := by
  intro n m M N hN hE
  exact OMA.Mo302001.closure_rho_lt_one_eq M N hN hE
