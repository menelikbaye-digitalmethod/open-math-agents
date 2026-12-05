import OMAStatements.S_mo_251794

namespace OMA.P_mo_251794

noncomputable section

open OMA.S_mo_251794

private abbrev E : Type := Fin 3 → ℂ

private def I : Submodule ℂ E where
  carrier := {z | z 0 + z 1 + z 2 = 0}
  add_mem' {x y} hx hy := by
    change x 0 + x 1 + x 2 = 0 at hx
    change y 0 + y 1 + y 2 = 0 at hy
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = 0
    linear_combination hx + hy
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change x 0 + x 1 + x 2 = 0 at hx
    change c * x 0 + c * x 1 + c * x 2 = 0
    linear_combination c * hx

private abbrev AlgA : Type := ℂ × ↥I × E

private local instance : NonUnitalNormedRing AlgA :=
  { (inferInstance : NormedAddCommGroup (ℂ × ↥I × E)) with
    mul := fun p q => (0, 0, p.1 • (q.2.1 : E))
    left_distrib := fun p q r => by
      change ((0 : ℂ), (0 : ↥I), p.1 • ((q.2.1 + r.2.1 : ↥I) : E)) =
        (0 + 0, 0 + 0, p.1 • (q.2.1 : E) + p.1 • (r.2.1 : E))
      simp [smul_add]
    right_distrib := fun p q r => by
      change ((0 : ℂ), (0 : ↥I), (p.1 + q.1) • (r.2.1 : E)) =
        (0 + 0, 0 + 0, p.1 • (r.2.1 : E) + q.1 • (r.2.1 : E))
      simp [add_smul]
    zero_mul := fun _ => by
      change ((0 : ℂ), (0 : ↥I), (0 : ℂ) • _) = (0, 0, 0)
      simp
    mul_zero := fun _ => by
      change ((0 : ℂ), (0 : ↥I), _ • ((0 : ↥I) : E)) = (0, 0, 0)
      simp
    mul_assoc := fun _ _ _ => by
      change ((0 : ℂ), (0 : ↥I), (0 : ℂ) • _) = ((0 : ℂ), (0 : ↥I), _ • ((0 : ↥I) : E))
      simp
    norm_mul_le := fun p q => by
      change ‖((0 : ℂ), (0 : ↥I), p.1 • (q.2.1 : E))‖ ≤ ‖p‖ * ‖q‖
      have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have h2 : ‖q.2.1‖ ≤ ‖q‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmul : ‖((0 : ℂ), (0 : ↥I), p.1 • (q.2.1 : E))‖ = ‖p.1‖ * ‖q.2.1‖ := by
        simp only [Prod.norm_def, norm_zero, norm_smul]
        have hnn : 0 ≤ ‖p.1‖ * ‖q.2.1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        change max 0 (max 0 (‖p.1‖ * ‖q.2.1‖)) = ‖p.1‖ * ‖q.2.1‖
        rw [max_eq_right hnn, max_eq_right hnn]
      rw [hmul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _) }

private local instance : IsScalarTower ℂ AlgA AlgA where
  smul_assoc c p q := by
    change ((0 : ℂ), (0 : ↥I), (c • p.1) • (q.2.1 : E)) =
      (c • (0 : ℂ), c • (0 : ↥I), c • (p.1 • (q.2.1 : E)))
    exact Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm (mul_smul c p.1 (q.2.1 : E)))

private local instance : SMulCommClass ℂ AlgA AlgA where
  smul_comm c p q := by
    change (c • (0 : ℂ), c • (0 : ↥I), c • (p.1 • (q.2.1 : E))) =
      ((0 : ℂ), (0 : ↥I), p.1 • ((c • q.2.1 : ↥I) : E))
    exact Prod.ext (smul_zero c) (Prod.ext (smul_zero c) (by
      rw [Submodule.coe_smul_of_tower, smul_comm]))

private abbrev AlgB : Type := StrongDual ℂ ↥I

private local instance : NonUnitalNormedRing AlgB :=
  { (inferInstance : NormedAddCommGroup (StrongDual ℂ ↥I)) with
    mul := fun _ _ => 0
    left_distrib := fun _ _ _ => (add_zero 0).symm
    right_distrib := fun _ _ _ => (add_zero 0).symm
    zero_mul := fun _ => rfl
    mul_zero := fun _ => rfl
    mul_assoc := fun _ _ _ => rfl
    norm_mul_le := fun x y => by
      have h0 : ‖(0 : StrongDual ℂ ↥I)‖ = 0 := ContinuousLinearMap.opNorm_zero
      change ‖(0 : StrongDual ℂ ↥I)‖ ≤ ‖x‖ * ‖y‖
      rw [h0]
      exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg x) (ContinuousLinearMap.opNorm_nonneg y) }

private local instance : IsScalarTower ℂ AlgB AlgB where
  smul_assoc c _ _ := by
    change (0 : AlgB) = c • (0 : AlgB)
    simp

private local instance : SMulCommClass ℂ AlgB AlgB where
  smul_comm c _ _ := by
    change c • (0 : AlgB) = (0 : AlgB)
    simp

private def aElem : AlgA := (1, 0, 0)

private lemma aElem_mul (p : AlgA) : aElem * p = ((0 : ℂ), (0 : ↥I), (p.2.1 : E)) := by
  change ((0 : ℂ), (0 : ↥I), (1 : ℂ) • (p.2.1 : E)) = _
  simp

private lemma norm_aElem_mul (p : AlgA) : ‖aElem * p‖ = ‖p.2.1‖ := by
  rw [aElem_mul]
  simp [Prod.norm_def]

private def v₀ : ↥I := ⟨![1, -1, 0], by simp [I]⟩
private def v₁ : ↥I := ⟨![0, 1, -1], by simp [I]⟩

private def coord (k : Fin 3) : AlgB :=
  (ContinuousLinearMap.proj (R := ℂ) k).comp I.subtypeL

private lemma coord_apply (k : Fin 3) (z : ↥I) : coord k z = (z : E) k := rfl

private lemma norm_coord_le_one (k : Fin 3) : ‖coord k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  rw [one_mul, coord_apply]
  exact norm_le_pi_norm (z : E) k

private def f₀ : AlgB := coord 0
private def f₁ : AlgB := coord 1
private def f₂ : AlgB := coord 2

private def φ₀ : AlgB := f₀
private def φ₁ : AlgB := -f₂

private lemma f₁_eq : f₁ = -φ₀ + φ₁ := by
  ext z
  have hz : (z : E) 0 + (z : E) 1 + (z : E) 2 = 0 := z.2
  simp only [f₁, φ₀, φ₁, f₀, f₂, add_apply, neg_apply, coord_apply]
  linear_combination hz

private lemma f₂_eq : f₂ = -φ₁ := by
  simp [φ₁]

private def xSeq : ℕ → AlgA
  | 0 => (0, v₀, 0)
  | 1 => (0, v₁, 0)
  | _ + 2 => 0

private def ySeq : ℕ → AlgB
  | 0 => φ₀
  | 1 => φ₁
  | _ + 2 => 0

private lemma isRep_xy : IsRep xSeq ySeq := by
  refine summable_of_ne_finset_zero (s := {0, 1}) (fun n hn => ?_)
  match n with
  | 0 => simp at hn
  | 1 => simp at hn
  | _ + 2 => simp [xSeq, ySeq]

private def u₀ : E := ![-1, 1, 1]
private def u₁ : E := ![1, -1, 1]
private def u₂ : E := ![1, 1, -1]

private lemma norm_u₀_le : ‖u₀‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i <;> simp [u₀]

private lemma norm_u₁_le : ‖u₁‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i <;> simp [u₁]

private lemma norm_u₂_le : ‖u₂‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i <;> simp [u₂]

private def cSeq : ℕ → AlgA
  | 0 => (0, 0, (-1 / 2 : ℂ) • u₀)
  | 1 => (0, 0, (-1 / 2 : ℂ) • u₁)
  | 2 => (0, 0, (-1 / 2 : ℂ) • u₂)
  | _ + 3 => 0

private def dSeq : ℕ → AlgB
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂
  | _ + 3 => 0

private lemma isRep_cd : IsRep cSeq dSeq := by
  refine summable_of_ne_finset_zero (s := {0, 1, 2}) (fun n hn => ?_)
  match n with
  | 0 => simp at hn
  | 1 => simp at hn
  | 2 => simp at hn
  | _ + 3 => simp [cSeq, dSeq]

private lemma c0_sub_c1 : cSeq 0 - cSeq 1 = aElem * xSeq 0 := by
  rw [aElem_mul]
  simp only [cSeq, xSeq, Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and]
  ext i
  fin_cases i <;> norm_num [u₀, u₁, v₀]

private lemma c1_sub_c2 : cSeq 1 - cSeq 2 = aElem * xSeq 1 := by
  rw [aElem_mul]
  simp only [cSeq, xSeq, Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and]
  ext i
  fin_cases i <;> norm_num [u₁, u₂, v₁]

private lemma sameTensor_cd : SameTensor cSeq dSeq (fun n => aElem * xSeq n) ySeq := by
  intro β
  have hL : ∑' n, β (cSeq n) (dSeq n) =
      β (cSeq 0) f₀ + β (cSeq 1) f₁ + β (cSeq 2) f₂ := by
    rw [tsum_eq_sum (s := {0, 1, 2})]
    · simp [dSeq, add_assoc]
    · intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | 2 => simp at hn
      | _ + 3 => simp [cSeq, dSeq]
  have hR : ∑' n, β (aElem * xSeq n) (ySeq n) =
      β (aElem * xSeq 0) φ₀ + β (aElem * xSeq 1) φ₁ := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [ySeq]
    · intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | _ + 2 => simp [xSeq, ySeq]
  rw [hL, hR, ← c0_sub_c1, ← c1_sub_c2, f₁_eq, f₂_eq]
  change β (cSeq 0) φ₀ + β (cSeq 1) (-φ₀ + φ₁) + β (cSeq 2) (-φ₁) =
    β (cSeq 0 - cSeq 1) φ₀ + β (cSeq 1 - cSeq 2) φ₁
  simp only [map_add, map_neg, map_sub, sub_apply]
  ring

private lemma norm_cSeq_le (k : Fin 3) : ‖cSeq k‖ ≤ 1 / 2 := by
  have hhalf : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  fin_cases k
  · simp only [cSeq, Prod.norm_def, norm_zero, norm_smul, hhalf]
    exact max_le (by norm_num) (max_le (by norm_num) (by linarith [norm_u₀_le]))
  · simp only [cSeq, Prod.norm_def, norm_zero, norm_smul, hhalf]
    exact max_le (by norm_num) (max_le (by norm_num) (by linarith [norm_u₁_le]))
  · simp only [cSeq, Prod.norm_def, norm_zero, norm_smul, hhalf]
    exact max_le (by norm_num) (max_le (by norm_num) (by linarith [norm_u₂_le]))

private lemma projNorm_le : projNorm (fun n => aElem * xSeq n) ySeq ≤ 3 / 2 := by
  unfold projNorm
  have hbdd : BddBelow {r : ℝ | ∃ (c : ℕ → AlgA) (d : ℕ → AlgB),
      IsRep c d ∧ SameTensor c d (fun n => aElem * xSeq n) ySeq ∧
      r = ∑' n, ‖c n‖ * ‖d n‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨c, d, _, _, rfl⟩
    exact tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmem : (∑' n, ‖cSeq n‖ * ‖dSeq n‖) ∈ {r : ℝ | ∃ (c : ℕ → AlgA) (d : ℕ → AlgB),
      IsRep c d ∧ SameTensor c d (fun n => aElem * xSeq n) ySeq ∧
      r = ∑' n, ‖c n‖ * ‖d n‖} :=
    ⟨cSeq, dSeq, isRep_cd, sameTensor_cd, rfl⟩
  refine le_trans (csInf_le hbdd hmem) ?_
  have hsum : ∑' n, ‖cSeq n‖ * ‖dSeq n‖ =
      ‖cSeq 0‖ * ‖f₀‖ + ‖cSeq 1‖ * ‖f₁‖ + ‖cSeq 2‖ * ‖f₂‖ := by
    rw [tsum_eq_sum (s := {0, 1, 2})]
    · simp [dSeq, add_assoc]
    · intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | 2 => simp at hn
      | _ + 3 => simp [cSeq, dSeq]
  rw [hsum]
  have h0 : ‖cSeq 0‖ * ‖f₀‖ ≤ 1 / 2 := by
    calc ‖cSeq 0‖ * ‖f₀‖ ≤ (1 / 2) * 1 :=
          mul_le_mul (norm_cSeq_le 0) (norm_coord_le_one 0) (norm_nonneg _) (by positivity)
      _ = 1 / 2 := mul_one _
  have h1 : ‖cSeq 1‖ * ‖f₁‖ ≤ 1 / 2 := by
    calc ‖cSeq 1‖ * ‖f₁‖ ≤ (1 / 2) * 1 :=
          mul_le_mul (norm_cSeq_le 1) (norm_coord_le_one 1) (norm_nonneg _) (by positivity)
      _ = 1 / 2 := mul_one _
  have h2 : ‖cSeq 2‖ * ‖f₂‖ ≤ 1 / 2 := by
    calc ‖cSeq 2‖ * ‖f₂‖ ≤ (1 / 2) * 1 :=
          mul_le_mul (norm_cSeq_le 2) (norm_coord_le_one 2) (norm_nonneg _) (by positivity)
      _ = 1 / 2 := mul_one _
  linarith

private def β₀ : AlgA →L[ℂ] AlgB →L[ℂ] ℂ :=
  (NormedSpace.inclusionInDoubleDual ℂ ↥I).comp
    ((ContinuousLinearMap.fst ℂ ↥I E).comp (ContinuousLinearMap.snd ℂ ℂ (↥I × E)))

private lemma β₀_apply (p : AlgA) (φ : AlgB) : β₀ p φ = φ p.2.1 := rfl

private lemma tsum_β₀_xy : ∑' n, β₀ (xSeq n) (ySeq n) = (2 : ℂ) := by
  rw [tsum_eq_sum (s := {0, 1})]
  · simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, xSeq, ySeq, β₀_apply]
    simp [φ₀, φ₁, f₀, f₂, coord_apply, v₀, v₁]
    norm_num
  · intro n hn
    match n with
    | 0 => simp at hn
    | 1 => simp at hn
    | _ + 2 => simp [xSeq, ySeq]

private lemma two_le_twisted : (2 : ℝ) ≤ twisted aElem xSeq ySeq := by
  unfold twisted
  refine le_csInf ?_ ?_
  · exact ⟨∑' n, ‖aElem * xSeq n‖ * ‖ySeq n‖, xSeq, ySeq, isRep_xy, fun _ => rfl, rfl⟩
  · rintro r ⟨c, d, hrep, hsame, rfl⟩
    have hsum_eq : ∑' n, β₀ (c n) (d n) = (2 : ℂ) := by
      rw [hsame β₀, tsum_β₀_xy]
    have hterm : ∀ n, ‖β₀ (c n) (d n)‖ ≤ ‖aElem * c n‖ * ‖d n‖ := fun n => by
      rw [β₀_apply, norm_aElem_mul]
      calc ‖(d n) (c n).2.1‖ ≤ ‖d n‖ * ‖(c n).2.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(c n).2.1‖ * ‖d n‖ := mul_comm _ _
    have hsum_ad : Summable (fun n => ‖aElem * c n‖ * ‖d n‖) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun n => ?_) hrep
      rw [norm_aElem_mul]
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _)
    have hsum_β : Summable (fun n => ‖β₀ (c n) (d n)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum_ad
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖∑' n, β₀ (c n) (d n)‖ := by rw [hsum_eq]
      _ ≤ ∑' n, ‖β₀ (c n) (d n)‖ := norm_tsum_le_tsum_norm hsum_β
      _ ≤ ∑' n, ‖aElem * c n‖ * ‖d n‖ := hsum_β.tsum_le_tsum hterm hsum_ad

theorem disproof : ¬ (type_of% @OMA.S_mo_251794.main) := by
  intro h
  have heq := h AlgA AlgB aElem xSeq ySeq isRep_xy
  linarith [projNorm_le, two_le_twisted]

end

end OMA.P_mo_251794

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) :=
  OMA.P_mo_251794.disproof
