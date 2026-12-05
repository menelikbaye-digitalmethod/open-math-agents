import OMAStatements.S_mo_342016

namespace OMA.S_mo_342016

open Matrix Module Set Submodule

private theorem joined_cols {K : Type*} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin n) (Fin k) K) :
    range (fromCols X Y).col = range X.col ∪ range Y.col := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    cases j with
    | inl j => exact Or.inl ⟨j,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Sum.inl j,rfl⟩
    · exact ⟨Sum.inr j,rfl⟩

private theorem completion_rank_le {K : Type*} [Field K] {n m k : ℕ}
    (A : Matrix (Fin n) (Fin m) K) (d : Fin m → K) (U : Matrix (Fin n) (Fin k) K) :
    (completion A d U).rank ≤ A.rank+k := by
  have h : completion A d U = fromCols A U * fromRows (diagonal d * A.transpose) U.transpose := by
    simp [completion,fromCols_mul_fromRows,Matrix.mul_assoc]
  rw [h]
  apply (rank_mul_le_left _ _).trans
  rw [rank_eq_finrank_span_cols,joined_cols,span_union]
  exact (finrank_add_le_finrank_add_finrank _ _).trans
    (by rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols]; exact Nat.add_le_add_left U.rank_le_width _)

/-- When the upper bound is witnessed by explicit left-null relations, choose
their pivot columns as the first block of rows. Those rows can be dropped. -/
theorem omit_known_dependent_rows {K : Type*} [Field K] {k r m : ℕ}
    (P : Matrix (Fin k) (Fin k) K) (Q : Matrix (Fin k) (Fin r) K)
    (A₀ : Matrix (Fin k) (Fin m) K) (A₁ : Matrix (Fin r) (Fin m) K)
    (hP : IsUnit P) (relations : P*A₀+Q*A₁ = 0) : (fromRows A₀ A₁).rank = A₁.rank := by
  obtain ⟨e,rfl⟩ := hP
  have hp : (↑e : Matrix (Fin k) (Fin k) K)*A₀ = -(Q*A₁) := eq_neg_of_add_eq_zero_left relations
  have hl := congrArg (fun t : Matrix (Fin k) (Fin m) K => (↑e⁻¹ : Matrix (Fin k) (Fin k) K)*t) hp
  have hrow : A₀ = (-(↑e⁻¹ : Matrix (Fin k) (Fin k) K)*Q)*A₁ := by
    simpa [← Matrix.mul_assoc] using hl
  apply le_antisymm
  · calc (fromRows A₀ A₁).rank =
        ((fromRows (-(↑e⁻¹ : Matrix (Fin k) (Fin k) K)*Q) (1 : Matrix (Fin r) (Fin r) K))*A₁).rank := by
          rw [fromRows_mul,Matrix.one_mul,← hrow]
       _ ≤ A₁.rank := rank_mul_le_right _ _
  · exact (fromRows A₀ A₁).rank_submatrix_le Sum.inr id

private theorem map_completion {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n m k : ℕ} (A : Matrix (Fin n) (Fin m) R) (d : Fin m → R)
    (U : Matrix (Fin n) (Fin k) R) :
    (completion A d U).map φ = completion (A.map φ) (φ ∘ d) (U.map φ) := by
  ext i j
  simp [completion,Matrix.mul_apply,Matrix.diagonal_apply,Function.comp_def]

private theorem mapped_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map φ).det = φ M.det :=
  (RingHom.map_det φ M).symm

private theorem det_sound {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (d : Fin m → ℤ) (U : Matrix (Fin n) (Fin (n-r)) ℤ) (hr : r ≤ n)
    (upper : (A.map (Int.castRingHom ℚ)).rank ≤ r) (hdet : (completion A d U).det ≠ 0) :
    (A.map (Int.castRingHom ℚ)).rank = r := by
  let φ := Int.castRingHom ℚ
  have hn : ((completion A d U).map φ).det ≠ 0 := by
    rw [mapped_det]
    change ((completion A d U).det : ℚ) ≠ 0
    exact_mod_cast hdet
  rw [map_completion] at hn
  have heq := rank_of_det_ne_zero hn
  have hle := completion_rank_le (A.map φ) (φ ∘ d) (U.map φ)
  rw [heq,Fintype.card_fin] at hle
  change (A.map φ).rank ≤ r at upper
  change (A.map φ).rank = r
  omega

private theorem complement_columns {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℚ)
    (h : A.rank = r) :
    ∃ U : Matrix (Fin n) (Fin (n-r)) ℤ,
      (fromCols A (U.map (Int.castRingHom ℚ))).rank = n := by
  classical
  let V := Fin n → ℚ
  let S : Submodule ℚ V := span ℚ (range A.col)
  let b := Pi.basisFun ℚ (Fin n)
  let f : Fin n → V ⧸ S := S.mkQ ∘ b
  have hspan : span ℚ (range f) = ⊤ := by
    rw [show range f = S.mkQ '' range b by rw [← Set.range_comp],
      ← Submodule.map_span,b.span_eq,Submodule.map_top,S.range_mkQ]
  have hdim : finrank ℚ (span ℚ (range f)) = n-r := by
    have hdim' := S.finrank_quotient_add_finrank
    have hS : finrank ℚ S = r := A.rank_eq_finrank_span_cols.symm.trans h
    rw [hspan,finrank_top]
    rw [hS,show finrank ℚ V = n by simp [V]] at hdim'
    omega
  have existsv := Submodule.exists_fun_fin_finrank_span_eq ℚ (range f)
  rw [hdim] at existsv
  obtain ⟨v,hv,hvs,_⟩ := existsv
  choose ix hi using hv
  let U : Matrix (Fin n) (Fin (n-r)) ℤ := Matrix.of fun i j => if ix j=i then 1 else 0
  let U' := U.map (Int.castRingHom ℚ)
  have hU (j : Fin (n-r)) : U'.col j = b (ix j) := by
    ext i
    simp [U',U,b,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  have comp : S.mkQ ∘ U'.col = v := funext fun j => by
    change S.mkQ (U'.col j) = _
    rw [hU]
    exact hi j
  have top : S ⊔ span ℚ (range U'.col) = ⊤ := by
    apply (Submodule.map_mkQ_eq_top S _).mp
    rw [Submodule.map_span,← Set.range_comp,comp,hvs,hspan]
  refine ⟨U,?_⟩
  rw [rank_eq_finrank_span_cols,joined_cols,span_union]
  change finrank ℚ ↥(S ⊔ span ℚ (range U'.col)) = n
  rw [top,finrank_top]
  simp [V]

private theorem complete_det {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (h : (A.map (Int.castRingHom ℚ)).rank = r) :
    ∃ U : Matrix (Fin n) (Fin (n-r)) ℤ, (completion A (fun _ => 1) U).det ≠ 0 := by
  let φ := Int.castRingHom ℚ
  obtain ⟨U,hU⟩ := complement_columns (A.map φ) h
  let B := fromCols (A.map φ) (U.map φ)
  have heq : (completion A (fun _ => 1) U).map φ = B*B.transpose := by
    rw [map_completion]
    simp [B,transpose_fromCols,fromCols_mul_fromRows,completion,Function.comp_def,Matrix.diagonal_one]
  have hr : (B*B.transpose).rank = n := (rank_self_mul_transpose B).trans hU
  have top : LinearMap.range (B*B.transpose).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact hr.trans (by simp)
  have hunit := (Matrix.mulVec_surjective_iff_isUnit).mp (LinearMap.range_eq_top.mp top)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨U,fun bad => ?_⟩
  have hb := congrArg φ bad
  rw [← mapped_det,heq,map_zero] at hb
  exact hd.ne_zero hb

private theorem prime_detects {z : ℤ} (hz : z ≠ 0) : ∃ p : ℕ, p.Prime ∧ (z : ZMod p) ≠ 0 := by
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (z.natAbs+1)
  refine ⟨p,hp,fun bad => ?_⟩
  have hd := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp bad) hz
  simp only [Int.natAbs_natCast] at hd
  omega

private theorem hankel_factor {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    shiftedHankel B u v =
      (Matrix.of (fun (i : Fin n) => vecMul u (B^i.val))) * B *
      (Matrix.of (fun (j : Fin n) => (B^j.val).mulVec v)).transpose := by
  ext i j
  change moment B u v (i.val+j.val+1) =
    dotProduct (vecMul (vecMul u (B^i.val)) B) ((B^j.val).mulVec v)
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  unfold moment
  rw [show i.val+j.val+1=i.val+(1+j.val) by omega,pow_add,pow_add,pow_one]
  simp [Matrix.mul_assoc]

end OMA.S_mo_342016

open OMA.S_mo_342016 in
theorem OMA.solution : type_of% @OMA.S_mo_342016.main := by
  intro n m r A hr upper
  constructor
  · constructor
    · intro h
      obtain ⟨U,hU⟩ := complete_det A h
      obtain ⟨p,hp,hz⟩ := prime_detects hU
      exact ⟨U,fun _ => 1,p,hp,hz⟩
    · rintro ⟨U,d,p,_,h⟩
      exact det_sound A d U hr upper (fun bad => h (by rw [bad,Int.cast_zero]))
  · intro U d p _ T u v h
    apply det_sound A d U hr upper
    intro bad
    apply h
    rw [hankel_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,mapped_det,bad]
    simp
