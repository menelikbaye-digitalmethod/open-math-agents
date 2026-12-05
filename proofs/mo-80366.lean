import OMAStatements.S_mo_80366

namespace SolPB80366

open Matrix OMA.S_mo_80366
open scoped Matrix

private lemma powerDiagonal {n : ℕ} (d : Fin n → ℝ) :
    diagonalColumns (diagonal d) = vandermonde d := by
  ext i k
  simp [diagonalColumns, vandermonde, diagonal_pow]

private lemma combination_diag {n : ℕ} (A : Square n) (c : Fin n → ℝ) :
    (powerCombination A c).diag = diagonalColumns A *ᵥ c := by
  funext i
  simp [powerCombination, diagonalColumns, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm]

private lemma diagonal_combination {n : ℕ} (d c : Fin n → ℝ) :
    powerCombination (diagonal d) c = diagonal (vandermonde d *ᵥ c) := by
  ext i j
  by_cases hij : i = j
  · subst j
    have h := congrFun (combination_diag (diagonal d) c) i
    simpa [powerDiagonal] using h
  · simp [powerCombination, Matrix.sum_apply, diagonal_pow, hij]

private lemma power_combination_commutes {n : ℕ} (A : Square n) (c : Fin n → ℝ) :
    Commute A (powerCombination A c) := by
  change A * powerCombination A c = powerCombination A c * A
  unfold powerCombination
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, Matrix.smul_mul, (Commute.refl A).pow_right _ |>.eq]

private lemma diagonal_of_commute {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d)
    {B : Square n} (h : Commute (diagonal d) B) : B = diagonal B.diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  have he := congrArg (fun M : Square n => M i j) h.eq
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have hdiff : (d i - d j) * B i j = 0 := by
    linear_combination he
  have hz : B i j = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hd.ne hij))
  simp [hij, hz]

private lemma combine_map {n : ℕ} (e : Square n ≃ₐ[ℝ] Square n) (A : Square n) (c : Fin n → ℝ) :
    powerCombination (e A) c = e (powerCombination A c) := by
  simp only [powerCombination, map_sum, map_smul, map_pow]

private lemma simple_decomposition {n : ℕ} {A : Square n} (hA : Simple A) :
    ∃ (e : Square n ≃ₐ[ℝ] Square n) (d : Fin n → ℝ),
      Function.Injective d ∧ A = e (diagonal d) := by
  obtain ⟨h, hd⟩ := hA
  refine ⟨(Unitary.conjStarAlgAut ℝ (Square n) h.eigenvectorUnitary).toAlgEquiv, h.eigenvalues, hd, ?_⟩
  simpa [RCLike.ofReal_real_eq_id] using h.spectral_theorem

private lemma combination_injective {n : ℕ} {A : Square n} (hA : Simple A) :
    Function.Injective (powerCombination A) := by
  obtain ⟨e, d, hd, rfl⟩ := simple_decomposition hA
  intro c c' h
  simp only [combine_map] at h
  have he := e.injective h
  simp only [diagonal_combination] at he
  have he' := congrArg Matrix.diag he
  simp only [diag_diagonal] at he'
  exact Matrix.mulVec_injective_of_det_ne_zero (det_vandermonde_ne_zero_iff.mpr hd) he'

private lemma combination_iff {n : ℕ} {A : Square n} (hA : Simple A) (B : Square n) :
    Commute A B ↔ ∃ c : Fin n → ℝ, powerCombination A c = B := by
  constructor
  · intro h
    obtain ⟨e, d, hd, hdiag⟩ := simple_decomposition hA
    have hc : Commute (diagonal d) (e.symm B) := by
      simpa only [hdiag, AlgEquiv.symm_apply_apply] using h.map e.symm
    have hr := diagonal_of_commute hd hc
    let V := vandermonde d
    let c := V⁻¹ *ᵥ (e.symm B).diag
    have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hd)
    have he : V *ᵥ c = (e.symm B).diag := by
      rw [show c = V⁻¹ *ᵥ (e.symm B).diag from rfl, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    refine ⟨c, ?_⟩
    rw [hdiag, combine_map, diagonal_combination, he, ← hr, AlgEquiv.apply_symm_apply]
  · rintro ⟨c, rfl⟩
    exact power_combination_commutes A c

private def entries {n : ℕ} (B : Square n) : Fin n × Fin n → ℝ := fun i => B i.1 i.2

private lemma entries_inj {n : ℕ} : Function.Injective (@entries n) := by
  intro A B he
  ext i j
  exact congrFun he (i, j)

private lemma columns_apply {n : ℕ} (A : Square n) (c : Fin n → ℝ) :
    powerColumns A *ᵥ c = entries (powerCombination A c) := by
  funext i
  simp [powerColumns, entries, powerCombination, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm]

private lemma gram_det {n : ℕ} {A : Square n} (hs : Simple A) : (powerGram A).det ≠ 0 := by
  have hc : Function.Injective (powerColumns A).mulVec := by
    intro x y he
    rw [columns_apply, columns_apply] at he
    exact combination_injective hs (entries_inj he)
  have hg : Function.Injective (powerGram A).mulVec := by
    change Function.Injective (powerGram A).mulVecLin
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker ((powerColumns A)ᵀ * powerColumns A).mulVecLin = ⊥
    rw [ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hc
  exact isUnit_iff_ne_zero.mp ((powerGram A).isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp hg))

private lemma gram_transpose {n : ℕ} (A : Square n) : (powerGram A)ᵀ = powerGram A := by
  unfold powerGram
  rw [transpose_mul, transpose_transpose]

private lemma invariant_transpose {n : ℕ} (A : Square n) : (invariant A)ᵀ = invariant A := by
  unfold invariant
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    gram_transpose, Matrix.mul_assoc]

private lemma invariant_fixes {n : ℕ} {A : Square n} (hA : Simple A) :
    invariant A * powerColumns A = powerColumns A := by
  have hu : IsUnit (powerGram A).det := isUnit_iff_ne_zero.mpr (gram_det hA)
  unfold invariant
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change powerColumns A * ((powerGram A)⁻¹ * powerGram A) = powerColumns A
  rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

private lemma invariant_idempotent {n : ℕ} {A : Square n} (hA : Simple A) :
    invariant A * invariant A = invariant A := by
  conv_lhs => arg 2; unfold invariant
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, invariant_fixes hA]
  rfl

private lemma invariant_range_subset {n : ℕ} (A : Square n) (z : Fin n × Fin n → ℝ) :
    ∃ c, invariant A *ᵥ z = entries (powerCombination A c) := by
  refine ⟨(powerGram A)⁻¹ *ᵥ ((powerColumns A)ᵀ *ᵥ z), ?_⟩
  simp only [← columns_apply, invariant, ← mulVec_mulVec]

private lemma fixes_entries {n : ℕ} {A B : Square n} (hA : Simple A) (hAB : Commute A B) :
    invariant A *ᵥ entries B = entries B := by
  obtain ⟨c, rfl⟩ := (combination_iff hA B).mp hAB
  rw [← columns_apply, mulVec_mulVec, invariant_fixes hA]

private lemma invariant_iff {n : ℕ} {A B : Square n} (hA : Simple A) (hB : Simple B) :
    invariant A = invariant B ↔ Commute A B := by
  constructor
  · intro he
    have hf := fixes_entries hB (Commute.refl B)
    rw [← he] at hf
    obtain ⟨c, hc⟩ := invariant_range_subset A (entries B)
    rw [hf] at hc
    exact (combination_iff hA B).mpr ⟨c, entries_inj hc.symm⟩
  · intro h
    have proj {C D : Square n} (hC : Simple C) (hDC : Commute C D) :
        invariant C * invariant D = invariant D := by
      apply Matrix.mulVec_injective
      funext z
      have ⟨c, hc⟩ := invariant_range_subset D z
      rw [← mulVec_mulVec, hc]
      apply fixes_entries hC
      unfold powerCombination
      change C * (∑ i : Fin n, c i • D ^ (i : ℕ)) = (∑ i : Fin n, c i • D ^ (i : ℕ)) * C
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_smul, Matrix.smul_mul, (hDC.pow_right _).eq]
    have h₁ := proj hA h
    have h₂ := proj hB h.symm
    have he := congrArg Matrix.transpose h₁
    simp only [transpose_mul, invariant_transpose, h₂] at he
    exact he

private lemma diag_representative {n : ℕ} {A : Square n} (d : Fin n → ℝ)
    (hA : (diagonalColumns A).det ≠ 0) : (representative d A).diag = d := by
  unfold representative
  rw [combination_diag, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]

private lemma unique_representative {n : ℕ} {A B : Square n} {d : Fin n → ℝ} (hA : Simple A)
    (hD : (diagonalColumns A).det ≠ 0) (h : Commute A B) (hd : B.diag = d) :
    representative d A = B := by
  obtain ⟨c, hc⟩ := (combination_iff hA B).mp h
  unfold representative
  rw [← hc]
  congr 1
  apply Matrix.mulVec_injective_of_det_ne_zero hD
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD), Matrix.one_mulVec,
    ← combination_diag, hc, hd]

private lemma commute_via_simple {n : ℕ} {A B C : Square n} (hC : Simple C)
    (hA : Commute C A) (hB : Commute C B) : Commute A B := by
  obtain ⟨a, rfl⟩ := (combination_iff hC A).mp hA
  obtain ⟨b, rfl⟩ := (combination_iff hC B).mp hB
  change powerCombination C a * powerCombination C b = powerCombination C b * powerCombination C a
  unfold powerCombination
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  simp only [← smul_assoc, smul_eq_mul, ← pow_add]
  rw [mul_comm (b j), Nat.add_comm]

private lemma same_chart {n : ℕ} (d : Fin n → ℝ) {A B : Square n}
    (hA : Simple A) (hB : Simple B) (hDA : (diagonalColumns A).det ≠ 0)
    (hDB : (diagonalColumns B).det ≠ 0) (hSA : Simple (representative d A))
    (hSB : Simple (representative d B)) :
    (∀ i j : Fin n, i < j → representative d A i j = representative d B i j) ↔ Commute A B := by
  have hAR : Commute A (representative d A) := power_combination_commutes _ _
  have hBR : Commute B (representative d B) := power_combination_commutes _ _
  constructor
  · intro h
    have he : representative d A = representative d B := by
      have sA := hSA.choose
      have sB := hSB.choose
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact h i j hij
      · exact congrFun ((diag_representative d hDA).trans (diag_representative d hDB).symm) i
      · rw [← sA.eq, ← sB.eq]
        simpa using h j i hij
    rw [← he] at hBR
    exact commute_via_simple hSA hAR.symm hBR.symm
  · intro h i j _
    have he := (invariant_iff hA hB).mpr h
    have hconj := fixes_entries hB hBR
    rw [← he] at hconj
    obtain ⟨c, hc⟩ := invariant_range_subset A (entries (representative d B))
    rw [hconj] at hc
    have hComm := (combination_iff hA _).mpr ⟨c, entries_inj hc.symm⟩
    rw [unique_representative hA hDA hComm (diag_representative d hDB)]

private lemma representative_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d) :
    (diagonalColumns (diagonal d)).det ≠ 0 ∧ representative d (diagonal d) = diagonal d := by
  have H := det_vandermonde_ne_zero_iff.mpr hd
  constructor
  · rwa [powerDiagonal]
  unfold representative
  rw [powerDiagonal, diagonal_combination, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H), Matrix.one_mulVec]

end SolPB80366

namespace SolPB80366

open Matrix OMA.S_mo_80366
open scoped Matrix

private lemma simple_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : Function.Injective d) :
    Simple (diagonal d) := by
  let hA := Matrix.isHermitian_diagonal d
  refine ⟨hA, ?_⟩
  have he : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hnd : ((diagonal d).charpoly.roots).Nodup := by
    rw [he]
    exact Finset.univ.nodup.map hd
  rw [hA.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp] at hnd
  intro i j hij
  exact Multiset.inj_on_of_nodup_map hnd i (by simp) j (by simp) hij

private def plane (a b : ℝ) : Square 2 := !![a, b; b, -a]

private lemma plane_simple (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : Simple (plane a b) := by
  have hA : (plane a b).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plane]
  refine ⟨hA, ?_⟩
  intro i j hij
  by_contra hn
  have h01 : hA.eigenvalues 0 = hA.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  let eigenvalue : ℝ := hA.eigenvalues 0
  have hE : hA.eigenvalues = fun _ => eigenvalue := by
    funext k
    fin_cases k
    · rfl
    · exact h01.symm
  have hs : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = algebraMap ℝ (Square 2) eigenvalue := by
    rw [hE, Matrix.algebraMap_eq_diagonal, RCLike.ofReal_real_eq_id, Function.id_comp]
    rfl
  have hscalar : plane a b = diagonal (fun _ => eigenvalue) := by
    let e := (Unitary.conjStarAlgAut ℝ (Square 2) hA.eigenvectorUnitary).toAlgEquiv
    calc
      _ = e (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
      _ = e (algebraMap ℝ (Square 2) eigenvalue) := congrArg e hs
      _ = algebraMap ℝ (Square 2) eigenvalue := e.commutes _
      _ = _ := Matrix.algebraMap_eq_diagonal _
  have ha := congrArg (fun M : Square 2 => M 0 0) hscalar
  have ha' := congrArg (fun M : Square 2 => M 1 1) hscalar
  have hb := congrArg (fun M : Square 2 => M 0 1) hscalar
  simp [plane] at ha ha' hb
  exact h.elim (fun h => h (by linarith)) (fun h => h hb)

private lemma plane_noncommute (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ¬ Commute (plane a b) (plane (-b) a) := by
  intro hc
  have he := congrArg (fun M : Square 2 => M 0 1) hc.eq
  simp [plane, Matrix.mul_apply, Fin.sum_univ_two] at he
  have hz : a ^ 2 + b ^ 2 = 0 := by nlinarith only [he]
  have hza : a ^ 2 = 0 := by nlinarith only [hz, sq_nonneg a, sq_nonneg b]
  have hzb : b ^ 2 = 0 := by nlinarith only [hz, sq_nonneg a, sq_nonneg b]
  exact h.elim (fun h => h (sq_eq_zero_iff.mp hza)) (fun h => h (sq_eq_zero_iff.mp hzb))

private lemma plane_continuous {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => plane (a t) (b t)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [plane] using ha
  · simpa [plane] using hb
  · simpa [plane] using hb
  · change Continuous (fun t => -a t)
    exact ha.neg

private lemma single_invariant_impossible :
    ¬ ∃ f : Square 2 → ℝ, ContinuousOn f {A | Simple A} ∧
      ∀ A B : Square 2, Simple A → Simple B → (f A = f B ↔ Commute A B) := by
  rintro ⟨f, hf, he⟩
  let A (t : ℝ) := plane (1 - t) t
  let B (t : ℝ) := plane (-t) (1 - t)
  have hn (t : ℝ) : 1 - t ≠ 0 ∨ t ≠ 0 := by
    by_cases h : t = 0 <;> simp [h]
  have hA (t : ℝ) : Simple (A t) := plane_simple _ _ (hn t)
  have hB (t : ℝ) : Simple (B t) := by
    apply plane_simple
    simpa [or_comm] using hn t
  have hAB (t : ℝ) : ¬ Commute (A t) (B t) := plane_noncommute _ _ (hn t)
  have hAcont : Continuous A := plane_continuous (continuous_const.sub continuous_id) continuous_id
  have hBcont : Continuous B := plane_continuous continuous_id.neg (continuous_const.sub continuous_id)
  let g (t : ℝ) := f (A t) - f (B t)
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    apply ContinuousOn.sub
    · exact hf.comp hAcont.continuousOn (fun t _ => hA t)
    · exact hf.comp hBcont.continuousOn (fun t _ => hB t)
  have h1 : A 1 = B 0 := by norm_num [A, B]
  have h2 : B 1 = -A 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, plane]
  have h3 : f (A 0) = f (B 1) := by
    apply (he _ _ (hA 0) (hB 1)).mpr
    rw [h2]
    exact (Commute.refl _).neg_right
  have hEnds : g 1 = -g 0 := by
    dsimp [g]
    rw [h1, ← h3]
    ring
  have hzero : (0 : ℝ) ∈ g '' Set.Icc 0 1 := by
    by_cases h : g 0 ≤ 0
    · apply intermediate_value_Icc (by norm_num) hg
      exact ⟨h, by linarith⟩
    · apply intermediate_value_Icc' (by norm_num) hg
      exact ⟨by linarith, le_of_not_ge h⟩
  obtain ⟨t, _, ht⟩ := hzero
  exact hAB t ((he _ _ (hA t) (hB t)).mp (sub_eq_zero.mp ht))

end SolPB80366

open Matrix OMA.S_mo_80366

theorem OMA.solution : type_of% @OMA.S_mo_80366.main := by
  refine ⟨?_, ?_, SolPB80366.single_invariant_impossible⟩
  · intro n A hA
    exact ⟨SolPB80366.gram_det hA, SolPB80366.invariant_transpose A,
      SolPB80366.invariant_idempotent hA, fun B => SolPB80366.invariant_iff hA⟩
  · intro n d
    exact ⟨fun hd => ⟨SolPB80366.simple_diagonal d hd, SolPB80366.representative_diagonal hd⟩,
      fun A B => SolPB80366.same_chart d⟩
