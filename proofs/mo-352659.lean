import OMAStatements.S_mo_352659

open Matrix
open OMA.S_mo_352659

namespace OMAUnitaryExample

variable {K : Type} [Field K]

private def shift (a : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, a; 1, 0, 0; 0, 1, 0]

private def hermitianMatrix (a : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, a ^ 2; 1, 1, 1; a, 1, 1]

private def e (i : Fin 3) : Fin 3 → K := Pi.single i 1

private def line (i : Fin 3) : Submodule K (Fin 3 → K) := Submodule.span K {e i}

private theorem e_mem (i : Fin 3) : e i ∈ (line i : Submodule K (Fin 3 → K)) :=
  Submodule.subset_span (Set.mem_singleton _)

private theorem form_single (σ : K ≃+* K) (A : Matrix (Fin 3) (Fin 3) K)
    (i j : Fin 3) (s t : K) :
    form σ A (Pi.single i s) (Pi.single j t) = s * A i j * σ t := by
  classical
  simp [form, Pi.single_apply, apply_ite σ, ite_mul, mul_ite]

private theorem line_internal : DirectSum.IsInternal (line (K := K)) := by
  classical
  let b := Pi.basisFun K (Fin 3)
  have hb (i : Fin 3) : b i = e i := Pi.basisFun_apply K (Fin 3) i
  have hline : line (K := K) = fun i => Submodule.span K {b i} := by
    funext i
    exact congrArg (fun x : Fin 3 → K => Submodule.span K {x}) (hb i).symm
  rw [hline]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact b.linearIndependent.iSupIndep_span_singleton
  · rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range]
    exact b.span_eq

private theorem gram_nondegenerate (a : K) (ha : a ≠ 1) (ha₂ : a ^ 2 ≠ 1) :
    (hermitianMatrix a).det ≠ 0 := by
  have h : (hermitianMatrix a).det = (a - 1) * (1 - a ^ 2) := by
    simp [Matrix.det_fin_three, hermitianMatrix]
    ring
  rw [h]
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr ha₂.symm)

private theorem shift_preserves (a : K) (σ : K ≃+* K) (ha : a ^ 3 = 1)
    (hs : σ a = a ^ 2) :
    ((shift a).transpose * hermitianMatrix a) * σ.toRingHom.mapMatrix (shift a) = hermitianMatrix a := by
  have hprod : a * a ^ 2 = 1 := by linear_combination ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, hermitianMatrix, Matrix.mul_apply, Fin.sum_univ_three, hs, hprod, mul_assoc]

private theorem shift_permutes (a : K) (ha : a ≠ 0) (i : Fin 3) :
    ∃ j, (line i).map (shift a).mulVecLin = line j := by
  have h (j : Fin 3) :
      (shift a).mulVecLin (e j) = (![1, 1, a] j) • e (![1, 2, 0] j) := by
    rw [Matrix.mulVecLin_apply, e, Matrix.mulVec_single_one]
    funext k
    fin_cases j <;> fin_cases k <;>
      simp [shift, Matrix.col_apply, e, Pi.smul_apply, smul_eq_mul]
  refine ⟨![1, 2, 0] i, ?_⟩
  have hu : IsUnit (![1, 1, a] i) := by fin_cases i <;> simp [ha]
  simp only [line, Submodule.map_span, Set.image_singleton, h]
  exact Submodule.span_singleton_smul_eq hu _

private def columns (a : K) (v : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => ![v, shift a *ᵥ v, shift a *ᵥ (shift a *ᵥ v)] j i

private theorem columns_det_ne_zero (a : K)
    (ha : a ≠ 0)
    (hsum : 1 + a + a ^ 2 = 0) (hthree : (3 : K) = 1)
    (hcube : ∀ x : K, x ≠ 0 → x ^ 3 = 1)
    (v : Fin 3 → K) (hv : v ≠ 0) : (columns a v).det ≠ 0 := by
  have hdet : (columns a v).det =
      v 0 ^ 3 + a * v 1 ^ 3 + a ^ 2 * v 2 ^ 3 - 3 * a * v 0 * v 1 * v 2 := by
    simp [Matrix.det_fin_three, columns, shift, dotProduct, Fin.sum_univ_three]
    ring
  have hsum₁ : 1 + a ≠ 0 := by
    intro h
    apply pow_ne_zero 2 ha
    linear_combination hsum - h
  have hsum₂ : 1 + a ^ 2 ≠ 0 := by
    intro h
    apply ha
    linear_combination hsum - h
  have hsum₃ : a + a ^ 2 ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination hsum - h
  rw [hdet, hthree, one_mul]
  by_cases h₀ : v 0 = 0 <;> by_cases h₁ : v 1 = 0 <;> by_cases h₂ : v 2 = 0
  · exact (hv (by funext i; fin_cases i <;> assumption)).elim
  · simpa [h₀, h₁, hcube _ h₂] using pow_ne_zero 2 ha
  · simpa [h₀, h₂, hcube _ h₁] using ha
  · simpa [h₀, hcube _ h₁, hcube _ h₂] using hsum₃
  · simp [h₁, h₂, hcube _ h₀]
  · simpa [h₁, hcube _ h₀, hcube _ h₂] using hsum₂
  · simpa [h₂, hcube _ h₀, hcube _ h₁] using hsum₁
  · simp only [hcube _ h₀, hcube _ h₁, hcube _ h₂, mul_one, hsum, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha h₀) h₁) h₂

private theorem shift_irreducible (a : K)
    (hdet : ∀ v : Fin 3 → K, v ≠ 0 → (columns a v).det ≠ 0)
    (W : Submodule K (Fin 3 → K))
    (hW : ∀ w ∈ W, shift a *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra! h
    exact hbot ((W.eq_bot_iff).mpr h)
  obtain ⟨v, hv, hv₀⟩ := hex
  have hv₁ := hW v hv
  have hv₂ := hW _ hv₁
  apply top_unique
  intro w _
  let B := columns a v
  let c := B⁻¹ *ᵥ w
  have hw : B *ᵥ c = w := by
    change B *ᵥ (B⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (hdet v hv₀)),
      Matrix.one_mulVec]
  rw [← hw]
  have hlin : B *ᵥ c = c 0 • v + c 1 • (shift a *ᵥ v) + c 2 • (shift a *ᵥ (shift a *ᵥ v)) := by
    funext i
    simp [B, columns, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  exact W.add_mem (W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hv₁)) (W.smul_mem _ hv₂)

private theorem group_preserves (σ : K ≃+* K) (A : Matrix (Fin 3) (Fin 3) K)
    (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (hg : (g.val.transpose * A) * σ.toRingHom.mapMatrix g.val = A) (n : ℕ) :
    ((g ^ n).val.transpose * A) * σ.toRingHom.mapMatrix (g ^ n).val = A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, Matrix.transpose_mul, map_mul]
    calc
      ((g.val.transpose * (g ^ n).val.transpose) * A) *
          (σ.toRingHom.mapMatrix (g ^ n).val * σ.toRingHom.mapMatrix g.val) =
        (g.val.transpose * (((g ^ n).val.transpose * A) *
          σ.toRingHom.mapMatrix (g ^ n).val)) * σ.toRingHom.mapMatrix g.val := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [ih, hg]

private theorem group_permutes (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (hg : ∀ i : Fin 3, ∃ j, (line i).map g.val.mulVecLin = line j)
    (n : ℕ) (i : Fin 3) : ∃ j, (line i).map (g ^ n).val.mulVecLin = line j := by
  induction n generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := hg i
    obtain ⟨k, hk⟩ := ih j
    exact ⟨k, by rw [pow_succ, Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hj, hk]⟩

end OMAUnitaryExample

open OMAUnitaryExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352659.main) := by
  classical
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 2
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := 2) (by decide)]
    decide
  have hsize : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by simp [hcard]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have ha₀ : a ≠ 0 := fun h0 => ha (by simp [h0])
  have ha₁ : a ≠ 1 := fun h1 => ha (by simp [h1])
  have hcube (x : K) (hx : x ≠ 0) : x ^ 3 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have ha₃ := hcube a ha₀
  have ha₂ : a ^ 2 ≠ 1 := by
    intro h2
    apply ha₁
    simpa only [pow_succ a 2, h2, one_mul] using ha₃
  have hsum : 1 + a + a ^ 2 = 0 := by
    have hprod : (a - 1) * (1 + a + a ^ 2) = 0 := by linear_combination ha₃
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ha₁)
  have htwo : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hthree : (3 : K) = 1 := by linear_combination htwo
  let σ : K ≃+* K := frobeniusEquiv K 2
  have hsquare (x : K) : σ x = x ^ 2 := rfl
  have hinv (x : K) : σ (σ x) = x := by
    rw [hsquare, hsquare, ← pow_mul]
    simpa [hcard] using FiniteField.pow_card x
  have hnontriv : σ a ≠ a := by
    intro he
    apply ha₁
    apply mul_right_cancel₀ ha₀
    simpa [hsquare, pow_two] using he
  let A := hermitianMatrix a
  have hherm (i j : Fin 3) : A j i = σ (A i j) := by
    have hsq : σ (a ^ 2) = a := by rw [← hsquare, hinv]
    fin_cases i <;> fin_cases j <;> simp [A, hermitianMatrix, hsquare a, hsq]
  have hshift_det : (shift a).det ≠ 0 := by
    simpa [Matrix.det_fin_three, shift] using ha₀
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (shift a) hshift_det
  let H := Subgroup.zpowers g
  have hg : g ∈ H := Subgroup.mem_zpowers g
  have hs (w : Matrix.GeneralLinearGroup (Fin 3) K) (hw : w ∈ H) : ∃ n : ℕ, g ^ n = w := by
    rw [mem_zpowers_iff_mem_range_orderOf] at hw
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hw
    exact ⟨n, hn⟩
  have hpres (w : Matrix.GeneralLinearGroup (Fin 3) K) (hw : w ∈ H) :
      (w.val.transpose * A) * σ.toRingHom.mapMatrix w.val = A := by
    obtain ⟨n, rfl⟩ := hs w hw
    exact group_preserves σ A g (shift_preserves a σ ha₃ (hsquare a)) n
  have hirr (W : Submodule K (Fin 3 → K))
      (hW : ∀ w ∈ H, ∀ v ∈ W, Matrix.mulVec (w : Matrix (Fin 3) (Fin 3) K) v ∈ W) :
      W = ⊥ ∨ W = ⊤ :=
    shift_irreducible a (columns_det_ne_zero a ha₀ hsum hthree hcube)
      W (hW g hg)
  have hline (i : Fin 3) : (line i : Submodule K (Fin 3 → K)) ≠ ⊥ := by
    rw [line, ne_eq, Submodule.span_singleton_eq_bot]
    simpa only [e, Pi.basisFun_apply] using (Pi.basisFun K (Fin 3)).linearIndependent.ne_zero i
  have hperm (w : Matrix.GeneralLinearGroup (Fin 3) K) (hw : w ∈ H) (i : Fin 3) :
      ∃ j, (line i).map w.val.mulVecLin = line j := by
    obtain ⟨n, rfl⟩ := hs w hw
    exact group_permutes g (shift_permutes a ha₀) n i
  have hnd (i : Fin 3) (v : Fin 3 → K) (hv : v ∈ (line i : Submodule K (Fin 3 → K)))
      (hvz : ∀ w ∈ (line i : Submodule K (Fin 3 → K)), form σ A v w = 0) : v = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc := hvz (e i) (e_mem i)
    have hc' : c • (e i : Fin 3 → K) = Pi.single i c := by
      funext j
      by_cases hji : j = i <;> simp [e, hji, Pi.smul_apply, smul_eq_mul]
    have hd (j : Fin 3) : A j j = 1 := by fin_cases j <;> rfl
    rw [hc', e, form_single, hd, map_one, mul_one, mul_one] at hc
    simp [hc]
  have hw := h K σ hinv ⟨a, hnontriv⟩ 3 A hherm (gram_nondegenerate a ha₁ ha₂)
    H hpres hirr 3 line (by decide) hline line_internal hperm hnd
    (0 : Fin 3) (1 : Fin 3) (by decide) (e 0) (e_mem 0) (e 1) (e_mem 1)
  change form σ A (Pi.single 0 1) (Pi.single 1 1) = 0 at hw
  rw [form_single, map_one, one_mul, mul_one] at hw
  exact one_ne_zero hw
