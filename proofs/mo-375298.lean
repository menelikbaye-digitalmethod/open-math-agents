import OMAStatements.S_mo_375298

open Matrix Finset

namespace OMA.P_mo_375298

open OMA.S_mo_375298

/-- Cauchy-Binet in sequence form: `N! * det (A * B)` is the sum over all `N`-tuples of columns. -/
theorem cb_seq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (A : Matrix (Fin N) ι R) (B : Matrix ι (Fin N) R) :
    (N.factorial : R) * (A * B).det =
      ∑ p : Fin N → ι, (A.submatrix id p).det * (B.submatrix p id).det := by
  have h1 : (A * B).det = ∑ p : Fin N → ι, (∏ i, B (p i) i) * (A.submatrix id p).det := by
    simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
      submatrix_apply, id_eq, prod_mul_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hsq : ∀ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
    intro τ
    have h : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [← Int.cast_mul, h, Int.cast_one]
  have h2 : ∀ τ : Equiv.Perm (Fin N), (A * B).det =
      ∑ p : Fin N → ι, (∏ i, B (p (τ i)) i) *
        (((Equiv.Perm.sign τ : ℤ) : R) * (A.submatrix id p).det) := by
    intro τ
    rw [h1]
    refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl ι)) _ _ fun p => ?_
    have hdet : (A.submatrix id ((Equiv.arrowCongr τ (Equiv.refl ι)) p)).det =
        ((Equiv.Perm.sign τ : ℤ) : R) * (A.submatrix id p).det := by
      have : A.submatrix id ((Equiv.arrowCongr τ (Equiv.refl ι)) p) =
          (A.submatrix id p).submatrix id τ.symm := by
        ext r j; simp [Equiv.arrowCongr]
      rw [this, det_permute', Equiv.Perm.sign_symm]
    have hprod : ∏ i, B ((Equiv.arrowCongr τ (Equiv.refl ι)) p (τ i)) i = ∏ i, B (p i) i := by
      simp [Equiv.arrowCongr]
    beta_reduce
    rw [hdet, hprod]
    linear_combination (-(∏ i, B (p i) i) * (A.submatrix id p).det) * hsq τ
  have hN : (N.factorial : R) * (A * B).det = ∑ _τ : Equiv.Perm (Fin N), (A * B).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hN]
  calc ∑ _τ : Equiv.Perm (Fin N), (A * B).det
      = ∑ τ : Equiv.Perm (Fin N), ∑ p : Fin N → ι, (∏ i, B (p (τ i)) i) *
          (((Equiv.Perm.sign τ : ℤ) : R) * (A.submatrix id p).det) :=
        Finset.sum_congr rfl fun τ _ => h2 τ
    _ = ∑ p : Fin N → ι, ∑ τ : Equiv.Perm (Fin N), (∏ i, B (p (τ i)) i) *
          (((Equiv.Perm.sign τ : ℤ) : R) * (A.submatrix id p).det) := Finset.sum_comm
    _ = ∑ p : Fin N → ι, (A.submatrix id p).det * (B.submatrix p id).det := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [det_apply' (B.submatrix p id), Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [submatrix_apply, id_eq]
        ring

/-- A square integer matrix whose columns each have at most one `1` and at most one `-1`
(all other entries `0`) has determinant `0`, `1` or `-1`. -/
theorem net_det : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℤ),
    (∀ r j, B r j = 0 ∨ B r j = 1 ∨ B r j = -1) →
    (∀ j r r', B r j = 1 → B r' j = 1 → r = r') →
    (∀ j r r', B r j = -1 → B r' j = -1 → r = r') →
    B.det = 0 ∨ B.det = 1 ∨ B.det = -1 := by
  intro N
  induction N with
  | zero =>
    intro B _ _ _
    right; left
    exact det_isEmpty
  | succ N ih =>
    intro B h3 h1 h2
    by_cases hcol : ∃ j r, ∀ r', r' ≠ r → B r' j = 0
    · obtain ⟨j, r, hr⟩ := hcol
      rw [det_succ_column B j, Finset.sum_eq_single r]
      · have hm := ih (B.submatrix r.succAbove j.succAbove)
          (fun a b => h3 _ _)
          (fun b a a' ha ha' => Fin.succAbove_right_injective (h1 _ _ _ ha ha'))
          (fun b a a' ha ha' => Fin.succAbove_right_injective (h2 _ _ _ ha ha'))
        rcases neg_one_pow_eq_or ℤ ((r : ℕ) + (j : ℕ)) with hs | hs <;>
          rcases h3 r j with h | h | h <;> rcases hm with hm | hm | hm <;>
          simp [hs, h, hm]
      · intro i _ hi
        rw [hr i hi]; simp
      · intro h; exact absurd (Finset.mem_univ r) h
    · push Not at hcol
      left
      rw [← exists_vecMul_eq_zero_iff]
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext j
        simp only [vecMul, dotProduct, one_mul, Pi.zero_apply]
        obtain ⟨r1, hr1, hb1⟩ := hcol j 0
        obtain ⟨r2, hr2, hb2⟩ := hcol j r1
        have key : ∃ ra rb, ra ≠ rb ∧ B ra j = 1 ∧ B rb j = -1 := by
          rcases h3 r1 j with h | h | h
          · exact absurd h hb1
          · rcases h3 r2 j with h' | h' | h'
            · exact absurd h' hb2
            · exact absurd (h1 j r1 r2 h h').symm hr2
            · exact ⟨r1, r2, hr2.symm, h, h'⟩
          · rcases h3 r2 j with h' | h' | h'
            · exact absurd h' hb2
            · exact ⟨r2, r1, hr2, h', h⟩
            · exact absurd (h2 j r1 r2 h h').symm hr2
        obtain ⟨ra, rb, hab, ha, hb⟩ := key
        rw [Finset.sum_eq_add ra rb hab]
        · rw [ha, hb]; norm_num
        · intro c _ hc
          rcases h3 c j with h | h | h
          · exact h
          · exact absurd (h1 j c ra h ha) hc.1
          · exact absurd (h2 j c rb h hb) hc.2
        · intro h; exact absurd (Finset.mem_univ ra) h
        · intro h; exact absurd (Finset.mem_univ rb) h

/-- Linear independence of `N` vectors of `ℤ^N` is the same as a nonzero determinant. -/
theorem linInd_iff_det {N : ℕ} (v : Fin N → Fin N → ℤ) :
    LinearIndependent ℤ v ↔ (Matrix.of fun r j => v j r).det ≠ 0 := by
  rw [Fintype.linearIndependent_iff, Ne, ← exists_mulVec_eq_zero_iff]
  constructor
  · intro h ⟨c, hc, hmul⟩
    apply hc
    funext j
    refine h c ?_ j
    ext r
    simpa [mulVec, dotProduct, mul_comm, Finset.sum_apply] using congrFun hmul r
  · intro h g hg
    by_contra hne
    apply h
    refine ⟨g, fun hz => hne fun i => congrFun hz i, ?_⟩
    ext r
    simpa [mulVec, dotProduct, mul_comm, Finset.sum_apply] using congrFun hg r

/-- Counting injective sequences versus sets. -/
theorem card_seq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (P : Finset ι → Prop)
    (S : Finset (Fin N → ι))
    (hS : ∀ q, q ∈ S ↔ Function.Injective q ∧ P (Finset.univ.image q))
    (K : Finset (Finset ι)) (hK : ∀ M, M ∈ K ↔ M.card = N ∧ P M) :
    S.card = N.factorial * K.card := by
  classical
  have hS' : S = Finset.univ.filter fun q : Fin N → ι =>
      Function.Injective q ∧ P (Finset.univ.image q) := by
    ext q; simp [hS]
  have hK' : K = (Finset.univ.powersetCard N).filter P := by
    ext M; simp [hK, Finset.mem_powersetCard]
  subst hS' hK'
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Fin N → ι => Finset.univ.image q)
    (t := (Finset.univ.powersetCard N).filter P)]
  · rw [Finset.sum_const_nat (m := N.factorial), mul_comm]
    intro M hM
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hM
    obtain ⟨⟨-, hMc⟩, hPM⟩ := hM
    have hcard : Fintype.card M = N := by simpa using hMc
    let e₀ : M ≃ Fin N := Fintype.equivFinOfCardEq hcard
    have hE : Fintype.card (Fin N ≃ M) = N.factorial := by
      rw [Fintype.card_equiv e₀.symm, Fintype.card_fin]
    rw [← hE, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun e _ => fun j => ((e j : M) : ι)) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinj : Function.Injective (fun j => ((e j : M) : ι)) :=
        Subtype.val_injective.comp e.injective
      have himg : Finset.univ.image (fun j => ((e j : M) : ι)) = M := by
        ext m
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact (e j).2
        · intro hm; exact ⟨e.symm ⟨m, hm⟩, by simp⟩
      exact ⟨⟨hinj, by rw [himg]; exact hPM⟩, himg⟩
    · intro e1 _ e2 _ h
      exact Equiv.ext fun j => Subtype.ext (congrFun h j)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨⟨hinj, _⟩, himg⟩ := hq
      have hmem : ∀ j, q j ∈ M := by
        intro j; rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      let q' : Fin N → M := fun j => ⟨q j, hmem j⟩
      have hq'inj : Function.Injective q' := fun a b h => hinj (congrArg Subtype.val h)
      have hq'bij : Function.Bijective q' := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hq'inj, by simp [hcard]⟩
      exact ⟨Equiv.ofBijective q' hq'bij, Finset.mem_univ _, rfl⟩
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    obtain ⟨-, hinj, hP⟩ := hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj]; simp⟩, hP⟩

/-- A Lagrange-type identity for sums over pairs. -/
theorem lagrange (u w : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ range N, ∑ i ∈ range (j + 1), (u (j + 1) - u i) * (w (j + 1) - w i) =
      ((N : ℤ) + 1) * ∑ v ∈ range (N + 1), u v * w v -
        (∑ v ∈ range (N + 1), u v) * ∑ v ∈ range (N + 1), w v := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have e : ∀ i, (u (N + 1) - u i) * (w (N + 1) - w i) =
        u (N + 1) * w (N + 1) - u (N + 1) * w i - u i * w (N + 1) + u i * w i :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ (fun v => u v * w v) (N + 1), Finset.sum_range_succ u (N + 1),
      Finset.sum_range_succ w (N + 1)]
    push_cast
    ring

/-! ### The matrices attached to a family of intervals -/

/-- Column of the incidence matrix of the interval `[i, j]`: `+1` in row `j`, `-1` in row `i - 1`. -/
def colf (i j r : ℕ) : ℤ := if r = j then 1 else if r + 1 = i then -1 else 0

/-- Incidence matrix of a family of intervals (zero columns outside the family). -/
def Amat (N : ℕ) (F : Finset (Fin N × Fin N)) : Matrix (Fin N) (Fin N × Fin N) ℤ :=
  Matrix.of fun r x => if x ∈ F then colf x.1 x.2 r else 0

/-- The dimension vectors of a family of intervals as columns (zero columns outside the family). -/
def Aemat (N : ℕ) (F : Finset (Fin N × Fin N)) : Matrix (Fin N) (Fin N × Fin N) ℤ :=
  Matrix.of fun r x => if x ∈ F then dimVec N x r else 0

/-- The difference matrix (an upper unitriangular change of coordinates). -/
def Dmat (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun r k => (if r = k then 1 else 0) - (if (r : ℕ) + 1 = (k : ℕ) then 1 else 0)

theorem Dmat_det (N : ℕ) : (Dmat N).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [Dmat]
  · intro i j hji
    have hji' : (j : ℕ) < (i : ℕ) := hji
    have h1 : i ≠ j := ne_of_gt hji
    have h2 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [Dmat, h1, h2]

theorem sum_fin_succ_eq (N : ℕ) (r : Fin N) (a : Fin N → ℤ) :
    ∑ k : Fin N, (if (r : ℕ) + 1 = (k : ℕ) then a k else 0) =
      if h : (r : ℕ) + 1 < N then a ⟨(r : ℕ) + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(r : ℕ) + 1, h⟩]
    · simp
    · intro b _ hb
      have : ¬ ((r : ℕ) + 1 = (b : ℕ)) := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have : ¬ ((r : ℕ) + 1 = (k : ℕ)) := by have := k.2; omega
    simp [this]

theorem D_mul (N : ℕ) (F : Finset (Fin N × Fin N)) (hF : ∀ x ∈ F, x.1 ≤ x.2) :
    Dmat N * Aemat N F = Amat N F := by
  ext r x
  by_cases hx : x ∈ F
  · have hx1 := Fin.le_def.mp (hF x hx)
    have hxr := x.2.2
    have hr := r.2
    simp only [mul_apply, Dmat, Aemat, Amat, of_apply, hx, if_true, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, sum_fin_succ_eq]
    simp only [dimVec, colf, Fin.le_def, Fin.val_mk]
    by_cases h : (r : ℕ) + 1 < N
    · simp only [h, dif_pos]
      split_ifs <;> omega
    · simp only [h, dif_neg, not_false_eq_true]
      split_ifs <;> omega
  · simp [mul_apply, Aemat, Amat, hx]

theorem Amat_val (N : ℕ) (F : Finset (Fin N × Fin N)) (r : Fin N) (x : Fin N × Fin N) :
    Amat N F r x = 0 ∨ Amat N F r x = 1 ∨ Amat N F r x = -1 := by
  unfold Amat colf
  simp only [of_apply]
  split_ifs <;> simp

theorem Amat_one (N : ℕ) (F : Finset (Fin N × Fin N)) (r : Fin N) (x : Fin N × Fin N)
    (h : Amat N F r x = 1) : (r : ℕ) = (x.2 : ℕ) := by
  unfold Amat colf at h
  simp only [of_apply] at h
  split_ifs at h <;> first | omega | simp_all

theorem Amat_neg_one (N : ℕ) (F : Finset (Fin N × Fin N)) (r : Fin N) (x : Fin N × Fin N)
    (h : Amat N F r x = -1) : (r : ℕ) + 1 = (x.1 : ℕ) := by
  unfold Amat colf at h
  simp only [of_apply] at h
  split_ifs at h <;> first | omega | simp_all

theorem det_ne_iff (N : ℕ) (F : Finset (Fin N × Fin N)) (hF : ∀ x ∈ F, x.1 ≤ x.2)
    (q : Fin N → Fin N × Fin N) :
    ((Amat N F).submatrix id q).det ≠ 0 ↔
      (∀ j, q j ∈ F) ∧ LinearIndependent ℤ (fun j => dimVec N (q j)) := by
  by_cases hq : ∀ j, q j ∈ F
  · have hA : (Aemat N F).submatrix id q = Matrix.of fun r j => dimVec N (q j) r := by
      ext r j; simp [Aemat, hq j]
    have hmat : (Amat N F).submatrix id q = Dmat N * (Aemat N F).submatrix id q := by
      rw [← D_mul N F hF]; ext r j; simp [mul_apply]
    rw [hmat, det_mul, Dmat_det, one_mul, hA]
    exact ⟨fun h => ⟨hq, (linInd_iff_det _).mpr h⟩, fun h => (linInd_iff_det _).mp h.2⟩
  · push Not at hq
    obtain ⟨j, hj⟩ := hq
    have h0 : ((Amat N F).submatrix id q).det = 0 :=
      det_eq_zero_of_column_eq_zero j fun r => by simp [Amat, hj]
    simp only [h0, ne_eq, not_true_eq_false, false_iff]
    intro ⟨h, _⟩
    exact hj (h j)

theorem LI_image_iff (N : ℕ) (p : Fin N → Fin N × Fin N) (hinj : Function.Injective p) :
    LinearIndependent ℤ (fun j => dimVec N (p j)) ↔
      LinearIndependent ℤ (fun m : ↥(Finset.univ.image p) => dimVec N m.1) := by
  let e : Fin N ≃ ↥(Finset.univ.image p) :=
    Equiv.ofBijective (fun j => ⟨p j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨m, hm⟩ => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨j, rfl⟩⟩
  exact linearIndependent_equiv e (f := fun m : ↥(Finset.univ.image p) => dimVec N m.1)

open Classical in
/-- The K-number of a family of intervals is the determinant of the Gram matrix of its
incidence matrix. -/
theorem knum_eq_det (N : ℕ) (F : Finset (Fin N × Fin N)) (hF : ∀ x ∈ F, x.1 ≤ x.2) :
    (((F.powersetCard N).filter fun M : Finset (Fin N × Fin N) =>
        LinearIndependent ℤ fun m : M => dimVec N m.1).card : ℤ) =
      (Amat N F * (Amat N F)ᵀ).det := by
  have hcb := cb_seq N (Amat N F) (Amat N F)ᵀ
  have h1 : ∀ p : Fin N → Fin N × Fin N,
      ((Amat N F).submatrix id p).det * ((Amat N F)ᵀ.submatrix p id).det =
        if ((Amat N F).submatrix id p).det ≠ 0 then 1 else 0 := by
    intro p
    have e : (Amat N F)ᵀ.submatrix p id = ((Amat N F).submatrix id p)ᵀ := by
      ext i j; simp
    rw [e, det_transpose]
    rcases net_det N ((Amat N F).submatrix id p) (fun r j => Amat_val N F r (p j))
      (fun j r r' h h' => Fin.ext ((Amat_one N F r (p j) h).trans (Amat_one N F r' (p j) h').symm))
      (fun j r r' h h' => Fin.ext (by
        have h1 := Amat_neg_one N F r (p j) h
        have h2 := Amat_neg_one N F r' (p j) h'
        omega)) with h | h | h <;> simp [h]
  simp only [h1] at hcb
  rw [Finset.sum_boole] at hcb
  have hS : ∀ p : Fin N → Fin N × Fin N,
      p ∈ (Finset.univ.filter fun p : Fin N → Fin N × Fin N =>
        ((Amat N F).submatrix id p).det ≠ 0) ↔
      Function.Injective p ∧ (fun M : Finset (Fin N × Fin N) =>
        M ⊆ F ∧ LinearIndependent ℤ fun m : M => dimVec N m.1) (Finset.univ.image p) := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [det_ne_iff N F hF p]
    constructor
    · rintro ⟨hmem, hLI⟩
      have hinj : Function.Injective p := fun a b h => hLI.injective (congrArg (dimVec N) h)
      refine ⟨hinj, ?_, (LI_image_iff N p hinj).mp hLI⟩
      intro m hm
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
      exact hmem j
    · rintro ⟨hinj, hsub, hLI⟩
      exact ⟨fun j => hsub (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        (LI_image_iff N p hinj).mpr hLI⟩
  have hK : ∀ M : Finset (Fin N × Fin N),
      M ∈ ((F.powersetCard N).filter fun M : Finset (Fin N × Fin N) =>
        LinearIndependent ℤ fun m : M => dimVec N m.1) ↔
      M.card = N ∧ (fun M : Finset (Fin N × Fin N) =>
        M ⊆ F ∧ LinearIndependent ℤ fun m : M => dimVec N m.1) M := by
    intro M
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    tauto
  have hcs := card_seq_eq N _ _ hS _ hK
  rw [hcs] at hcb
  have hN : (N.factorial : ℤ) ≠ 0 := by positivity
  push_cast at hcb
  exact (mul_left_cancel₀ hN hcb).symm

/-! ### Gram matrices -/

theorem gram_entry (N : ℕ) (F : Finset (Fin N × Fin N)) (r s : Fin N) :
    (Amat N F * (Amat N F)ᵀ) r s = ∑ x ∈ F, colf x.1 x.2 r * colf x.1 x.2 s := by
  simp only [mul_apply, transpose_apply, Amat, of_apply]
  have h : ∀ x : Fin N × Fin N, (if x ∈ F then colf x.1 x.2 r else 0) *
      (if x ∈ F then colf x.1 x.2 s else 0) =
      if x ∈ F then colf x.1 x.2 r * colf x.1 x.2 s else 0 := by
    intro x; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- All intervals `[i, j]` with `i ≤ j` in `Fin N`. -/
def F1 (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun x => x.1 ≤ x.2

theorem F1_ge (N : ℕ) : ∀ x ∈ F1 N, x.1 ≤ x.2 := by
  intro x hx; simpa [F1] using hx

theorem gram_F1 (N : ℕ) (r s : Fin N) :
    ∑ x ∈ F1 N, colf x.1 x.2 r * colf x.1 x.2 s =
      ((N : ℤ) + 1) * (if r = s then 1 else 0) - 1 := by
  set u : ℕ → ℤ := fun v => if v = (r : ℕ) + 1 then 1 else 0 with hu
  set w : ℕ → ℤ := fun v => if v = (s : ℕ) + 1 then 1 else 0 with hw
  have hcol : ∀ i j : ℕ, i ≤ j →
      colf i j r * colf i j s = (u (j + 1) - u i) * (w (j + 1) - w i) := by
    intro i j hij
    simp only [colf, hu, hw]
    split_ifs <;> omega
  have hconv : ∑ x ∈ F1 N, colf x.1 x.2 r * colf x.1 x.2 s =
      ∑ j ∈ range N, ∑ i ∈ range (j + 1), colf i j r * colf i j s := by
    set g : ℕ → ℕ → ℤ := fun i j => colf i j r * colf i j s with hg
    have e1 : ∑ x ∈ F1 N, g x.1 x.2 =
        ∑ j : Fin N, ∑ i : Fin N, (if (i : ℕ) ≤ (j : ℕ) then g i j else 0) := by
      rw [F1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fin.le_def]
    have e2 : ∑ j : Fin N, ∑ i : Fin N, (if (i : ℕ) ≤ (j : ℕ) then g i j else 0) =
        ∑ j ∈ range N, ∑ i ∈ range N, (if i ≤ j then g i j else 0) := by
      calc ∑ j : Fin N, ∑ i : Fin N, (if (i : ℕ) ≤ (j : ℕ) then g i j else 0)
          = ∑ j : Fin N, ∑ i ∈ range N, (if i ≤ (j : ℕ) then g i j else 0) :=
            Finset.sum_congr rfl fun j _ =>
              Fin.sum_univ_eq_sum_range (fun i => (if i ≤ (j : ℕ) then g i j else 0)) N
        _ = ∑ j ∈ range N, ∑ i ∈ range N, (if i ≤ j then g i j else 0) :=
            Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range N, (if i ≤ j then g i j else 0)) N
    have e3 : ∀ j ∈ range N, ∑ i ∈ range N, (if i ≤ j then g i j else 0) =
        ∑ i ∈ range (j + 1), g i j := by
      intro j hj
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    exact e1.trans (e2.trans (Finset.sum_congr rfl e3))
  rw [hconv]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi =>
    hcol i j (by simpa [Nat.lt_succ_iff] using hi)]
  rw [lagrange u w N]
  have hu1 : ∑ v ∈ range (N + 1), u v = 1 := by
    rw [Finset.sum_eq_single ((r : ℕ) + 1)]
    · simp [hu]
    · intro b _ hb; simp [hu, hb]
    · intro h; exfalso; apply h; simp only [Finset.mem_range]; have := r.2; omega
  have hw1 : ∑ v ∈ range (N + 1), w v = 1 := by
    rw [Finset.sum_eq_single ((s : ℕ) + 1)]
    · simp [hw]
    · intro b _ hb; simp [hw, hb]
    · intro h; exfalso; apply h; simp only [Finset.mem_range]; have := s.2; omega
  have huw : ∑ v ∈ range (N + 1), u v * w v = if r = s then 1 else 0 := by
    rw [Finset.sum_eq_single ((r : ℕ) + 1)]
    · simp [hu, hw, Fin.ext_iff]
    · intro b _ hb; simp [hu, hb]
    · intro h; exfalso; apply h; simp only [Finset.mem_range]; have := r.2; omega
  rw [hu1, hw1, huw]
  ring

theorem Gram1_eq (N : ℕ) :
    Amat N (F1 N) * (Amat N (F1 N))ᵀ =
      Matrix.of fun r s : Fin N => ((N : ℤ) + 1) * (if r = s then 1 else 0) - 1 := by
  ext r s
  rw [gram_entry, gram_F1]
  rfl

/-- The all-ones matrix. -/
def Jm (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun _ _ => 1

theorem det_one_add_J (N : ℕ) : (1 + Jm N).det = (N : ℤ) + 1 := by
  have : Jm N = replicateCol Unit (fun _ : Fin N => (1 : ℤ)) *
      replicateRow Unit (fun _ : Fin N => (1 : ℤ)) := by
    ext i j; simp [Jm, replicateCol, replicateRow, mul_apply]
  rw [this, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  ring

theorem Gram1_mul (N : ℕ) :
    (Matrix.of fun r s : Fin N => ((N : ℤ) + 1) * (if r = s then 1 else 0) - 1) * (1 + Jm N) =
      ((N : ℤ) + 1) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  ext r s
  have hsum : ∑ k : Fin N, (((N : ℤ) + 1) * (if r = k then 1 else 0) - 1) = 1 := by
    simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [mul_apply]
  have h : ∀ k : Fin N, (Matrix.of fun r s : Fin N => ((N : ℤ) + 1) * (if r = s then 1 else 0) - 1) r k *
      (1 + Jm N) k s =
      ((N : ℤ) + 1) * (if r = k then 1 else 0) * (if k = s then 1 else 0) -
        (if k = s then 1 else 0) + (((N : ℤ) + 1) * (if r = k then 1 else 0) - 1) := by
    intro k
    simp only [of_apply, Matrix.add_apply, Jm, one_apply]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  simp only [mul_assoc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hrs : r = s <;> simp [hrs]

theorem det_gram_F1 (N : ℕ) (hN : 1 ≤ N) :
    (Amat N (F1 N) * (Amat N (F1 N))ᵀ).det = ((N : ℤ) + 1) ^ (N - 1) := by
  rw [Gram1_eq]
  have h := congrArg Matrix.det (Gram1_mul N)
  rw [det_mul, det_one_add_J, det_smul, det_one] at h
  simp only [Fintype.card_fin, mul_one] at h
  have hN1 : ((N : ℤ) + 1) ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply mul_right_cancel₀ hN1
  rw [h]
  push_cast
  ring

/-! ### The second family: all intervals except the full one -/

/-- All intervals of `Fin (n+1)` except the full interval `[0, n]`. -/
def F3 (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) := (F1 (n + 1)).erase (0, Fin.last n)

theorem F3_ge (n : ℕ) : ∀ x ∈ F3 n, x.1 ≤ x.2 := by
  intro x hx
  exact F1_ge (n + 1) x (Finset.mem_of_mem_erase hx)

theorem colf_top (n : ℕ) (t : Fin (n + 1)) :
    colf ((0 : Fin (n + 1)) : ℕ) ((Fin.last n : Fin (n + 1)) : ℕ) (t : ℕ) =
      if t = Fin.last n then 1 else 0 := by
  have h0 : ¬ ((t : ℕ) + 1 = ((0 : Fin (n + 1)) : ℕ)) := by simp
  unfold colf
  by_cases ht : t = Fin.last n
  · subst ht; simp
  · have : (t : ℕ) ≠ ((Fin.last n : Fin (n + 1)) : ℕ) := fun h => ht (Fin.ext h)
    rw [if_neg this, if_neg h0, if_neg ht]

theorem gram_F3 (n : ℕ) (r s : Fin (n + 1)) :
    (Amat (n + 1) (F3 n) * (Amat (n + 1) (F3 n))ᵀ) r s =
      ((n : ℤ) + 2) * (if r = s then 1 else 0) - 1 -
        (if r = Fin.last n ∧ s = Fin.last n then 1 else 0) := by
  rw [gram_entry, F3, Finset.sum_erase_eq_sub (by simp [F1]), gram_F1]
  rw [colf_top n r, colf_top n s]
  push_cast
  by_cases hr : r = Fin.last n <;> by_cases hs : s = Fin.last n <;> simp [hr, hs] <;> ring

/-- The matrix `Gram3 * (1 + J)`. -/
def M3 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r s => ((n : ℤ) + 2) * (if r = s then 1 else 0) -
    (if r = Fin.last n then ((if s = Fin.last n then 1 else 0) + 1) else 0)

theorem Gram3_mul (n : ℕ) :
    (Matrix.of fun r s : Fin (n + 1) => ((n : ℤ) + 2) * (if r = s then 1 else 0) - 1 -
        (if r = Fin.last n ∧ s = Fin.last n then 1 else 0)) * (1 + Jm (n + 1)) = M3 n := by
  ext r s
  have hsum : ∑ k : Fin (n + 1), (((n : ℤ) + 2) * (if r = k then 1 else 0) - 1 -
        (if r = Fin.last n ∧ k = Fin.last n then 1 else 0)) =
      1 - (if r = Fin.last n then 1 else 0) := by
    by_cases hr : r = Fin.last n
    · simp [hr, Finset.sum_sub_distrib]
    · simp [hr, Finset.sum_sub_distrib]
  rw [mul_apply]
  have h : ∀ k : Fin (n + 1),
      (Matrix.of fun r s : Fin (n + 1) => ((n : ℤ) + 2) * (if r = s then 1 else 0) - 1 -
        (if r = Fin.last n ∧ s = Fin.last n then 1 else 0)) r k * (1 + Jm (n + 1)) k s =
      (((n : ℤ) + 2) * (if r = k then 1 else 0) - 1 -
        (if r = Fin.last n ∧ k = Fin.last n then 1 else 0)) * (if k = s then 1 else 0) +
      (((n : ℤ) + 2) * (if r = k then 1 else 0) - 1 -
        (if r = Fin.last n ∧ k = Fin.last n then 1 else 0)) := by
    intro k
    simp only [of_apply, Matrix.add_apply, Jm, one_apply]
    ring
  simp only [h, Finset.sum_add_distrib, hsum]
  simp only [M3, of_apply]
  by_cases hr : r = Fin.last n <;> by_cases hs : s = Fin.last n <;> by_cases hrs : r = s <;>
    simp [hr, hs, hrs, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> subst_vars <;> simp_all <;> ring

theorem det_M3 (n : ℕ) : (M3 n).det = ((n : ℤ) + 2) ^ n * n := by
  rw [det_of_isLowerTriangular]
  · rw [Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin n, M3 n (Fin.castSucc i) (Fin.castSucc i) = (n : ℤ) + 2 := by
      intro i
      have : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_lt_last i |>.ne
      simp [M3, this]
    have h2 : M3 n (Fin.last n) (Fin.last n) = (n : ℤ) := by
      simp [M3]
    simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have hi : i ≠ Fin.last n := by
      intro h; subst h; exact absurd hij (not_lt.mpr (Fin.le_last j))
    have hne : i ≠ j := ne_of_lt hij
    simp [M3, hi, hne]

theorem det_gram_F3 (n : ℕ) (hn : 1 ≤ n) :
    (Amat (n + 1) (F3 n) * (Amat (n + 1) (F3 n))ᵀ).det = (n : ℤ) * ((n : ℤ) + 2) ^ (n - 1) := by
  have hG : Amat (n + 1) (F3 n) * (Amat (n + 1) (F3 n))ᵀ =
      Matrix.of fun r s : Fin (n + 1) => ((n : ℤ) + 2) * (if r = s then 1 else 0) - 1 -
        (if r = Fin.last n ∧ s = Fin.last n then 1 else 0) := by
    ext r s; rw [gram_F3]; rfl
  rw [hG]
  have h := congrArg Matrix.det (Gram3_mul n)
  rw [det_mul, det_one_add_J, det_M3] at h
  have hn2 : ((n : ℤ) + 2) ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply mul_right_cancel₀ hn2
  push_cast at h ⊢
  rw [show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring] at h
  linear_combination h

end OMA.P_mo_375298

open OMA.S_mo_375298 OMA.P_mo_375298

theorem OMA.solution : type_of% @OMA.S_mo_375298.main := by
  constructor
  · intro n hn
    have hF : indecomposables n (kupischA n) = F1 n := by
      ext x
      simp only [indecomposables, kupischA, F1, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def]
      have h1 := x.1.2
      have h2 := x.2.2
      omega
    have hK := knum_eq_det n (F1 n) (F1_ge n)
    rw [det_gram_F1 n hn] at hK
    unfold KNumber
    rw [hF]
    exact_mod_cast hK
  · intro n hn
    have hF : indecomposables (n + 1) (kupischB n) = F3 n := by
      ext x
      simp only [indecomposables, kupischB, F3, F1, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.le_def, ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.val_zero,
        Fin.val_last]
      have h1 := x.1.2
      have h2 := x.2.2
      split_ifs <;> omega
    have hK := knum_eq_det (n + 1) (F3 n) (F3_ge n)
    rw [det_gram_F3 n hn] at hK
    unfold KNumber
    rw [hF]
    have hA : A071720 (n + 2) = n * (n + 2) ^ (n - 1) := by
      simp only [A071720]
      have : n + 2 - 3 = n - 1 := by omega
      rw [this, Nat.add_sub_cancel]
    rw [hA]
    exact_mod_cast hK
