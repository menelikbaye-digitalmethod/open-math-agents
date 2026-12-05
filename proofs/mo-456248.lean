import OMAStatements.S_mo_456248

namespace OMA.P_mo_456248

open OMA.S_mo_456248
open scoped ComplexOrder

private abbrev Idx := Fin 15 × Fin 3

private def cG (p : Idx) : Idx := (p.1, if p.2 = 2 then 2 else 0)
private def cK (p : Idx) : Idx := (p.1, if p.2 = 0 then 0 else 1)

private def grpG : Subgroup (Equiv.Perm Idx) where
  carrier := {σ | ∀ i, cG (σ i) = cG i}
  mul_mem' {σ τ} hσ hτ i := by simp [hσ (τ i), hτ i]
  one_mem' _ := rfl
  inv_mem' {σ} hσ i := by
    have := hσ (σ⁻¹ i)
    simpa using this.symm

private def grpK : Subgroup (Equiv.Perm Idx) where
  carrier := {τ | ∀ i, cK (τ i) = cK i}
  mul_mem' {σ τ} hσ hτ i := by simp [hσ (τ i), hτ i]
  one_mem' _ := rfl
  inv_mem' {σ} hσ i := by
    have := hσ (σ⁻¹ i)
    simpa using this.symm

private lemma grpG_partition : IsPartitionGroup grpG := ⟨cG, fun _ => Iff.rfl⟩
private lemma grpK_partition : IsPartitionGroup grpK := ⟨cK, fun _ => Iff.rfl⟩

private def swap01 (b : Bool) (j : Fin 3) : Fin 3 :=
  if b then
    match j with
    | 0 => 1
    | 1 => 0
    | 2 => 2
  else j

private def swap12 (b : Bool) (j : Fin 3) : Fin 3 :=
  if b then
    match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
  else j

private lemma swap01_inv (b : Bool) (j : Fin 3) : swap01 b (swap01 b j) = j := by
  cases b <;> fin_cases j <;> rfl

private lemma swap12_inv (b : Bool) (j : Fin 3) : swap12 b (swap12 b j) = j := by
  cases b <;> fin_cases j <;> rfl

private def permG (f : Fin 15 → Bool) : Equiv.Perm Idx where
  toFun p := (p.1, swap01 (f p.1) p.2)
  invFun p := (p.1, swap01 (f p.1) p.2)
  left_inv p := by ext <;> simp [swap01_inv]
  right_inv p := by ext <;> simp [swap01_inv]

private def permK (g : Fin 15 → Bool) : Equiv.Perm Idx where
  toFun p := (p.1, swap12 (g p.1) p.2)
  invFun p := (p.1, swap12 (g p.1) p.2)
  left_inv p := by ext <;> simp [swap12_inv]
  right_inv p := by ext <;> simp [swap12_inv]

private lemma permG_mem (f : Fin 15 → Bool) : permG f ∈ grpG := by
  intro ⟨k, j⟩
  change cG (k, swap01 (f k) j) = cG (k, j)
  cases h : f k <;> fin_cases j <;> simp [cG, swap01, h]

private lemma permK_mem (g : Fin 15 → Bool) : permK g ∈ grpK := by
  intro ⟨k, j⟩
  change cK (k, swap12 (g k) j) = cK (k, j)
  cases h : g k <;> fin_cases j <;> simp [cK, swap12, h]

private def equivG : (Fin 15 → Bool) ≃ grpG where
  toFun f := ⟨permG f, permG_mem f⟩
  invFun σ k := decide (σ.val (k, 0) = (k, 1))
  left_inv f := by
    funext k
    cases h : f k <;> simp [permG, swap01, h]
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro ⟨k, j⟩
    apply Prod.ext
    · have h0 := σ.prop (k, j)
      have h1 : (σ.val (k, j)).1 = k := congrArg Prod.fst h0
      exact h1.symm
    · have h0 := σ.prop (k, 0)
      have h1 := σ.prop (k, 1)
      have h2 := σ.prop (k, 2)
      have h0_fst : (σ.val (k, 0)).1 = k := congrArg Prod.fst h0
      have h1_fst : (σ.val (k, 1)).1 = k := congrArg Prod.fst h1
      have h0_snd : (σ.val (k, 0)).2 ≠ 2 := by
        intro h; have := congrArg Prod.snd h0; simp [cG, h] at this
      have h1_snd : (σ.val (k, 1)).2 ≠ 2 := by
        intro h; have := congrArg Prod.snd h1; simp [cG, h] at this
      have h2_snd : (σ.val (k, 2)).2 = 2 := by
        have := congrArg Prod.snd h2
        dsimp [cG] at this
        split_ifs at this with h
        · exact h
        · exact absurd this (by decide)
      have hne : (σ.val (k, 0)).2 ≠ (σ.val (k, 1)).2 := by
        intro heq
        have hp : σ.val (k, 0) = σ.val (k, 1) := Prod.ext (by rw [h0_fst, h1_fst]) heq
        have h01 : (0 : Fin 3) = 1 := congrArg Prod.snd (σ.val.injective hp)
        exact absurd h01 (by decide)
      fin_cases j
      · change swap01 (decide (σ.val (k, 0) = (k, 1))) 0 = (σ.val (k, 0)).2
        have hcases : (σ.val (k, 0)).2 = 0 ∨ (σ.val (k, 0)).2 = 1 := by
          generalize (σ.val (k, 0)).2 = a at h0_snd ⊢
          fin_cases a <;> simp_all
        rcases hcases with ha | ha
        · have hne01 : σ.val (k, 0) ≠ (k, 1) := fun h => by
            have h10 : (1 : Fin 3) = 0 := (congrArg Prod.snd h).symm.trans ha
            exact absurd h10 (by decide)
          simp [hne01, swap01, ha]
        · have heq01 : σ.val (k, 0) = (k, 1) := Prod.ext h0_fst ha
          simp [heq01, swap01]
      · change swap01 (decide (σ.val (k, 0) = (k, 1))) 1 = (σ.val (k, 1)).2
        have hcases0 : (σ.val (k, 0)).2 = 0 ∨ (σ.val (k, 0)).2 = 1 := by
          generalize (σ.val (k, 0)).2 = a at h0_snd ⊢
          fin_cases a <;> simp_all
        have hcases1 : (σ.val (k, 1)).2 = 0 ∨ (σ.val (k, 1)).2 = 1 := by
          generalize (σ.val (k, 1)).2 = a at h1_snd ⊢
          fin_cases a <;> simp_all
        rcases hcases0 with ha | ha <;> rcases hcases1 with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · have hne01 : σ.val (k, 0) ≠ (k, 1) := fun h => by
            have h10 : (1 : Fin 3) = 0 := (congrArg Prod.snd h).symm.trans ha
            exact absurd h10 (by decide)
          simp [hne01, swap01, hb]
        · have heq01 : σ.val (k, 0) = (k, 1) := Prod.ext h0_fst ha
          simp [heq01, swap01, hb]
        · exact absurd (ha.trans hb.symm) hne
      · change swap01 (decide (σ.val (k, 0) = (k, 1))) 2 = (σ.val (k, 2)).2
        rw [h2_snd]
        cases decide (σ.val (k, 0) = (k, 1)) <;> rfl

private def equivK : (Fin 15 → Bool) ≃ grpK where
  toFun g := ⟨permK g, permK_mem g⟩
  invFun τ k := decide (τ.val (k, 1) = (k, 2))
  left_inv g := by
    funext k
    cases h : g k <;> simp [permK, swap12, h]
  right_inv τ := by
    apply Subtype.ext
    apply Equiv.ext
    intro ⟨k, j⟩
    apply Prod.ext
    · have h0 := τ.prop (k, j)
      have h1 : (τ.val (k, j)).1 = k := congrArg Prod.fst h0
      exact h1.symm
    · have h0 := τ.prop (k, 0)
      have h1 := τ.prop (k, 1)
      have h2 := τ.prop (k, 2)
      have h1_fst : (τ.val (k, 1)).1 = k := congrArg Prod.fst h1
      have h2_fst : (τ.val (k, 2)).1 = k := congrArg Prod.fst h2
      have h0_snd : (τ.val (k, 0)).2 = 0 := by
        have := congrArg Prod.snd h0
        dsimp [cK] at this
        split_ifs at this with h
        · exact h
        · exact absurd this (by decide)
      have h1_snd : (τ.val (k, 1)).2 ≠ 0 := by
        intro h; have := congrArg Prod.snd h1; simp [cK, h] at this
      have h2_snd : (τ.val (k, 2)).2 ≠ 0 := by
        intro h; have := congrArg Prod.snd h2; simp [cK, h] at this
      have hne : (τ.val (k, 1)).2 ≠ (τ.val (k, 2)).2 := by
        intro heq
        have hp : τ.val (k, 1) = τ.val (k, 2) := Prod.ext (by rw [h1_fst, h2_fst]) heq
        have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd (τ.val.injective hp)
        exact absurd h12 (by decide)
      fin_cases j
      · change swap12 (decide (τ.val (k, 1) = (k, 2))) 0 = (τ.val (k, 0)).2
        rw [h0_snd]
        cases decide (τ.val (k, 1) = (k, 2)) <;> rfl
      · change swap12 (decide (τ.val (k, 1) = (k, 2))) 1 = (τ.val (k, 1)).2
        have hcases : (τ.val (k, 1)).2 = 1 ∨ (τ.val (k, 1)).2 = 2 := by
          generalize (τ.val (k, 1)).2 = a at h1_snd ⊢
          fin_cases a <;> simp_all
        rcases hcases with ha | ha
        · have hne12 : τ.val (k, 1) ≠ (k, 2) := fun h => by
            have h21 : (2 : Fin 3) = 1 := (congrArg Prod.snd h).symm.trans ha
            exact absurd h21 (by decide)
          simp [hne12, swap12, ha]
        · have heq12 : τ.val (k, 1) = (k, 2) := Prod.ext h1_fst ha
          simp [heq12, swap12]
      · change swap12 (decide (τ.val (k, 1) = (k, 2))) 2 = (τ.val (k, 2)).2
        have hcases1 : (τ.val (k, 1)).2 = 1 ∨ (τ.val (k, 1)).2 = 2 := by
          generalize (τ.val (k, 1)).2 = a at h1_snd ⊢
          fin_cases a <;> simp_all
        have hcases2 : (τ.val (k, 2)).2 = 1 ∨ (τ.val (k, 2)).2 = 2 := by
          generalize (τ.val (k, 2)).2 = a at h2_snd ⊢
          fin_cases a <;> simp_all
        rcases hcases1 with ha | ha <;> rcases hcases2 with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · have hne12 : τ.val (k, 1) ≠ (k, 2) := fun h => by
            have h21 : (2 : Fin 3) = 1 := (congrArg Prod.snd h).symm.trans ha
            exact absurd h21 (by decide)
          simp [hne12, swap12, hb]
        · have heq12 : τ.val (k, 1) = (k, 2) := Prod.ext h1_fst ha
          simp [heq12, swap12, hb]
        · exact absurd (ha.trans hb.symm) hne

private def vec : Fin 3 → Fin 2 → ℂ
  | 0 => ![1, 0]
  | 1 => ![1, 1]
  | 2 => ![1, Complex.I]

private def matA : Matrix Idx (Fin 2) ℂ := fun p r => vec p.2 r
private def matH : Matrix Idx Idx ℂ := matA * matA.conjTranspose

private lemma matH_apply (p q : Idx) :
    matH p q = vec p.2 0 * star (vec q.2 0) + vec p.2 1 * star (vec q.2 1) := by
  simp [matH, matA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matH_posSemidef : matH.PosSemidef := by
  have h : matH = matA.conjTranspose.conjTranspose * matA.conjTranspose := by
    simp [matH]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self matA.conjTranspose

private lemma matH_rank : matH.rank = 2 := by
  apply le_antisymm
  · calc matH.rank = (matA * matA.conjTranspose).rank := rfl
      _ ≤ matA.rank := Matrix.rank_mul_le_left matA matA.conjTranspose
      _ ≤ 2 := by
        simpa [Matrix.rank] using LinearMap.finrank_range_le matA.mulVecLin
  · let w0 : Idx → ℂ := matH.mulVecLin (Pi.single (0, 0) 1)
    let w1 : Idx → ℂ := matH.mulVecLin (Pi.single (0, 1) 1)
    let v : Fin 2 → LinearMap.range matH.mulVecLin :=
      ![⟨w0, Pi.single (0, 0) 1, rfl⟩, ⟨w1, Pi.single (0, 1) 1, rfl⟩]
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : (∑ r : Fin 2, c r • (v r : Idx → ℂ)) (0, 0) = 0 := by
        have := congrArg Subtype.val hc
        simpa [Finset.sum_apply] using congrFun this (0, 0)
      have h1 : (∑ r : Fin 2, c r • (v r : Idx → ℂ)) (0, 1) = 0 := by
        have := congrArg Subtype.val hc
        simpa [Finset.sum_apply] using congrFun this (0, 1)
      have hw00 : w0 (0, 0) = 1 := by
        simp [w0, Matrix.mulVecLin_apply, Matrix.mulVec_single, matH_apply, vec]
      have hw10 : w1 (0, 0) = 1 := by
        simp [w1, Matrix.mulVecLin_apply, Matrix.mulVec_single, matH_apply, vec]
      have hw01 : w0 (0, 1) = 1 := by
        simp [w0, Matrix.mulVecLin_apply, Matrix.mulVec_single, matH_apply, vec]
      have hw11 : w1 (0, 1) = 2 := by
        simp [w1, Matrix.mulVecLin_apply, Matrix.mulVec_single, matH_apply, vec]
        norm_num
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw00, hw10, hw01, hw11] at h0 h1
      fin_cases i
      · change c 0 = 0; linear_combination 2 * h0 - h1
      · change c 1 = 0; linear_combination h1 - h0
    have hcard := hli.fintype_card_le_finrank
    simpa [Matrix.rank] using hcard

private lemma matH_diag_pos (p : Idx) : 0 < (matH p p).re := by
  rw [matH_apply]
  rcases p with ⟨k, j⟩
  fin_cases j <;> simp [vec] <;> norm_num

private def cellVal (b c : Bool) : ℂ :=
  ∏ j : Fin 3, (vec (swap01 b j) 0 * star (vec (swap12 c j) 0) +
                vec (swap01 b j) 1 * star (vec (swap12 c j) 1))

private lemma sum_cellVal : ∑ bc : Bool × Bool, cellVal bc.1 bc.2 = 9 + Complex.I := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cellVal, Fin.prod_univ_three, swap01, swap12, vec,
    Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, map_one, map_zero, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma twoSided_matH : twoSided matH grpG grpK = (9 + Complex.I) ^ 15 := by
  have hstep : ∀ (iG : Fintype grpG) (iK : Fintype grpK),
      @Finset.sum _ _ _ (@Finset.univ _ iG) (fun σ =>
        @Finset.sum _ _ _ (@Finset.univ _ iK) (fun τ =>
          ∏ i : Idx, matH (σ.val i) (τ.val i))) = (9 + Complex.I) ^ 15 := by
    intro iG iK
    letI := iG
    letI := iK
    refine Eq.trans (Fintype.sum_equiv equivG.symm _
      (fun f : Fin 15 → Bool => ∑ g : Fin 15 → Bool, ∏ k : Fin 15, cellVal (f k) (g k)) ?_) ?_
    · intro σ
      obtain ⟨f, rfl⟩ := equivG.surjective σ
      rw [Equiv.symm_apply_apply]
      refine Fintype.sum_equiv equivK.symm _
        (fun g : Fin 15 → Bool => ∏ k : Fin 15, cellVal (f k) (g k)) ?_
      intro τ
      obtain ⟨g, rfl⟩ := equivK.surjective τ
      rw [Equiv.symm_apply_apply, Fintype.prod_prod_type]
      congr 1; funext k
      simp only [equivG, equivK, Equiv.coe_fn_mk, permG, permK, matH_apply, cellVal]
    · let e : (Fin 15 → Bool × Bool) ≃ (Fin 15 → Bool) × (Fin 15 → Bool) :=
        { toFun := fun h => (fun k => (h k).1, fun k => (h k).2)
          invFun := fun fg k => (fg.1 k, fg.2 k)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 : (∑ f : Fin 15 → Bool, ∑ g : Fin 15 → Bool, ∏ k : Fin 15, cellVal (f k) (g k)) =
          ∑ fg : (Fin 15 → Bool) × (Fin 15 → Bool), ∏ k : Fin 15, cellVal (fg.1 k) (fg.2 k) :=
        (Fintype.sum_prod_type (fun fg : (Fin 15 → Bool) × (Fin 15 → Bool) =>
          ∏ k : Fin 15, cellVal (fg.1 k) (fg.2 k))).symm
      have h2 : (∑ fg : (Fin 15 → Bool) × (Fin 15 → Bool), ∏ k : Fin 15, cellVal (fg.1 k) (fg.2 k)) =
          ∑ h : Fin 15 → Bool × Bool, ∏ k : Fin 15, cellVal (h k).1 (h k).2 :=
        (Fintype.sum_equiv e (fun h => ∏ k : Fin 15, cellVal (h k).1 (h k).2)
          (fun fg => ∏ k : Fin 15, cellVal (fg.1 k) (fg.2 k)) (fun _ => rfl)).symm
      have h3 : (∑ h : Fin 15 → Bool × Bool, ∏ k : Fin 15, cellVal (h k).1 (h k).2) =
          ∏ k : Fin 15, ∑ bc : Bool × Bool, cellVal bc.1 bc.2 :=
        (Fintype.prod_sum (fun (_ : Fin 15) (bc : Bool × Bool) => cellVal bc.1 bc.2)).symm
      rw [h1, h2, h3]
      simp only [sum_cellVal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold twoSided
  exact hstep _ _

private lemma re_pow_15_neg : ((9 + Complex.I) ^ 15).re < 0 := by
  have h1 : (9 + Complex.I) ^ 2 = 80 + 18 * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have h2 : (9 + Complex.I) ^ 4 = 6076 + 2880 * Complex.I := by
    calc (9 + Complex.I) ^ 4 = ((9 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (80 + 18 * Complex.I) ^ 2 := by rw [h1]
      _ = 6076 + 2880 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  have h3 : (9 + Complex.I) ^ 8 = 28623376 + 34997760 * Complex.I := by
    calc (9 + Complex.I) ^ 8 = ((9 + Complex.I) ^ 4) ^ 2 := by ring
      _ = (6076 + 2880 * Complex.I) ^ 2 := by rw [h2]
      _ = 28623376 + 34997760 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  have h4 : (9 + Complex.I) ^ 15 = -20078071648128 + 224842906547072 * Complex.I := by
    calc (9 + Complex.I) ^ 15
        = (9 + Complex.I) ^ 8 * (9 + Complex.I) ^ 4 * (9 + Complex.I) ^ 2 * (9 + Complex.I) := by ring
      _ = (28623376 + 34997760 * Complex.I) * (6076 + 2880 * Complex.I) *
            (80 + 18 * Complex.I) * (9 + Complex.I) := by rw [h3, h2, h1]
      _ = -20078071648128 + 224842906547072 * Complex.I := by
          ring_nf
          simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
            show Complex.I ^ 4 = 1 by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
              _ = (-1) ^ 2 := by rw [Complex.I_sq]
              _ = 1 := by norm_num]
          ring
  rw [h4]
  norm_num

end OMA.P_mo_456248

theorem OMA.solution : type_of% @OMA.S_mo_456248.main := by
  intro hall
  obtain ⟨c, hc_pos, hc_le⟩ :=
    hall OMA.P_mo_456248.Idx OMA.P_mo_456248.grpG OMA.P_mo_456248.grpK
      OMA.P_mo_456248.grpG_partition OMA.P_mo_456248.grpK_partition
  have hbound := hc_le OMA.P_mo_456248.matH OMA.P_mo_456248.matH_posSemidef OMA.P_mo_456248.matH_rank
  have hprod_pos : 0 < ∏ i : OMA.P_mo_456248.Idx, (OMA.P_mo_456248.matH i i).re :=
    Finset.prod_pos (fun i _ => OMA.P_mo_456248.matH_diag_pos i)
  have hlhs_pos : 0 < c * ∏ i : OMA.P_mo_456248.Idx, (OMA.P_mo_456248.matH i i).re :=
    mul_pos hc_pos hprod_pos
  rw [OMA.P_mo_456248.twoSided_matH] at hbound
  linarith [OMA.P_mo_456248.re_pow_15_neg]
