import OMAStatements.S_arxiv_2608_21507

open scoped BigOperators

namespace OMA.Arxiv260821507

open OMA.S_arxiv_2608_21507

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.descFactorial n k / Nat.factorial k

private lemma choose_eq_fastChoose (n k : ℕ) : Nat.choose n k = fastChoose n k :=
  Nat.choose_eq_descFactorial_div_factorial n k

private def singleCountFormula (k : ℕ) : ℕ :=
  (k + 1) * fastChoose (k + 29) 29 + (331 - k) * fastChoose (k + 14) 29

private def starFormula (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - k) * (fastChoose 59 (r - k) : ℤ) * ((singleCountFormula k : ℤ) ^ 2)

private lemma starFormula_non_unimodal :
    starFormula 26 < starFormula 25 ∧ starFormula 26 < starFormula 27 := by
  decide

noncomputable section

private def fin30 (r : ℕ) : Fin 30 :=
  ⟨r % 30, Nat.mod_lt _ (by decide)⟩

private def evenIdx (m : Fin 15) : Fin 30 :=
  ⟨2 * m.val, by omega⟩

private def oddIdx (m : Fin 15) : Fin 30 :=
  ⟨2 * m.val + 1, by omega⟩

private lemma fin30_succ (r : ℕ) : fin30 (r + 1) = fin30 r + 1 := by
  ext
  simp [fin30, Fin.val_add]

private lemma fin30_pred_succ (r : ℕ) : fin30 (r + 1) - 1 = fin30 r := by
  rw [fin30_succ, add_sub_cancel_right]

private lemma evenIdx_eq_oddIdx_sub_one (m : Fin 15) : evenIdx m = oddIdx m - 1 := by
  have h : oddIdx m = evenIdx m + 1 := by
    ext
    simp only [oddIdx, evenIdx, Fin.val_add, Fin.val_one]
    omega
  rw [h, add_sub_cancel_right]

private def parityEquiv : Fin 15 ⊕ Fin 15 ≃ Fin 30 where
  toFun
    | Sum.inl m => evenIdx m
    | Sum.inr m => oddIdx m
  invFun i :=
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
    else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl m =>
      simp only [evenIdx]
      have h1 : (2 * m.val) % 2 = 0 := by omega
      simp [h1]
    | inr m =>
      simp only [oddIdx]
      have h2 : (2 * m.val + 1) / 2 = m.val := by omega
      simp [h2]
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte, evenIdx]
      ext
      dsimp
      omega
    · simp only [h, ↓reduceIte, oddIdx]
      ext
      dsimp
      omega

private lemma sum_fin30_eq_even_odd {M : Type*} [AddCommMonoid M] (f : Fin 30 → M) :
    (∑ i : Fin 30, f i) = ∑ m : Fin 15, (f (evenIdx m) + f (oddIdx m)) := by
  rw [← Equiv.sum_comp parityEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma fin30_ne_succ (i : Fin 30) : i ≠ i + 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at hv
  omega

private lemma fin30_ne_add_two (i : Fin 30) : i + 1 + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at hv
  omega

private lemma gen_inj : Function.Injective (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 : ∀ k : Fin 30, (generator i₁ j₁).1 k = (generator i₂ j₂).1 k :=
    fun k => congrArg (fun x : SingleSpace => x.1 k) h
  have ha := h1 i₁
  have hb := h1 (i₁ + 1)
  simp only [generator, ↓reduceIte, fin30_ne_succ, (fin30_ne_succ i₁).symm] at ha hb
  have hi1 : i₁ = i₂ ∨ i₁ = i₂ + 1 := by
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at ha
  have hi2 : i₁ + 1 = i₂ ∨ i₁ + 1 = i₂ + 1 := by
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hb
  have hi : i₁ = i₂ := by
    rcases hi1 with rfl | h1eq
    · rfl
    · rcases hi2 with h2eq | h2eq
      · rw [h1eq] at h2eq
        exact absurd h2eq (fin30_ne_add_two i₂)
      · exact add_right_cancel h2eq
  subst hi
  have h2 := congrArg Prod.snd h
  simp only [generator, add_right_inj] at h2
  have hj : j₁.val = j₂.val := by exact_mod_cast h2
  exact Prod.ext rfl (Fin.ext hj)

private lemma gen_set_eq_finset :
    {x : SingleSpace | ∃ (i : Fin 30) (j : Fin 2), x = generator i j} =
      ↑(Finset.univ.image fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩

private lemma mem_Q_iff (y : SingleSpace) :
    y ∈ Q ↔
      ∃ w : Fin 30 × Fin 2 → ℝ,
        (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧ ∑ p, w p • generator p.1 p.2 = y := by
  rw [Q, gen_set_eq_finset, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, hwsum⟩
    refine ⟨fun p => w (generator p.1 p.2), ?_, ?_, ?_⟩
    · intro p
      exact hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · rw [Finset.sum_image (fun p _ q _ h => gen_inj h)] at hw1
      exact hw1
    · rw [Finset.sum_image (fun p _ q _ h => gen_inj h)] at hwsum
      exact hwsum
  · rintro ⟨w, hw0, hw1, hwsum⟩
    rw [← Finset.mem_convexHull', ← gen_set_eq_finset]
    have hcm : Finset.univ.centerMass w (fun p : Fin 30 × Fin 2 => generator p.1 p.2) = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact hwsum
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ (fun p _ => hw0 p) (by rw [hw1]; exact zero_lt_one)
      (fun p _ => ⟨p.1, p.2, rfl⟩)

private lemma gen_mem_Q (i : Fin 30) (j : Fin 2) : generator i j ∈ Q :=
  subset_convexHull ℝ _ ⟨i, j, rfl⟩

private lemma weighted_sum_gen_fst (w : Fin 30 × Fin 2 → ℝ) (m : Fin 30) :
    (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 m =
      (w (m - 1, 0) + w (m - 1, 1)) + (w (m, 0) + w (m, 1)) := by
  rw [Prod.fst_sum, Finset.sum_apply]
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, generator]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 30,
      (∑ j : Fin 2, w (i, j) * ((if m = i then (1 : ℝ) else 0) + (if m = i + 1 then 1 else 0))) =
      (w (i, 0) + w (i, 1)) * (if m = i then (1 : ℝ) else 0) +
      (w (i, 0) + w (i, 1)) * (if m = i + 1 then (1 : ℝ) else 0) := by
    intro i
    rw [Fin.sum_univ_two]
    ring
  simp_rw [hinner, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin 30, (w (i, 0) + w (i, 1)) * (if m = i then (1 : ℝ) else 0)) =
      w (m, 0) + w (m, 1) := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro h
      exact absurd (Finset.mem_univ m) h
  have hs2 : (∑ i : Fin 30, (w (i, 0) + w (i, 1)) * (if m = i + 1 then (1 : ℝ) else 0)) =
      w (m - 1, 0) + w (m - 1, 1) := by
    rw [Finset.sum_eq_single (m - 1)]
    · simp
    · intro i _ hne
      have hne' : m ≠ i + 1 := by
        intro heq
        apply hne
        rw [heq, add_sub_cancel_right]
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ (m - 1)) h
  rw [hs1, hs2, add_comm]

private lemma weighted_sum_gen_snd (w : Fin 30 × Fin 2 → ℝ) :
    (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).2 =
      332 * (w (0, 0) + w (0, 1)) + ∑ i : Fin 30, w (i, 1) := by
  rw [Prod.snd_sum]
  simp only [Prod.smul_snd, smul_eq_mul, generator]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 30,
      (∑ j : Fin 2, w (i, j) * ((if i = 0 then (332 : ℝ) else 0) + (j.val : ℝ))) =
      (w (i, 0) + w (i, 1)) * (if i = 0 then (332 : ℝ) else 0) + w (i, 1) := by
    intro i
    rw [Fin.sum_univ_two]
    by_cases h : i = 0
    · simp [h]; ring
    · simp [h]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hs0 : (∑ i : Fin 30, (w (i, 0) + w (i, 1)) * (if i = 0 then (332 : ℝ) else 0)) =
      332 * (w (0, 0) + w (0, 1)) := by
    rw [Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro i _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 30)) h
  rw [hs0]

/-! ### Part 1: Dimension 58 -/

private def parityLinSingle : SingleSpace →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (∑ m : Fin 15, v.1 (evenIdx m), ∑ m : Fin 15, v.1 (oddIdx m))
  map_add' u v := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' r v := by
    ext <;> simp [Finset.mul_sum]

private def altSumR (x : Fin 30 → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => x (fin30 (r + 1)) - altSumR x r

private lemma altSumR_even (x : Fin 30 → ℝ) :
    ∀ n : ℕ, n ≤ 15 →
      altSumR x (2 * n) =
        (∑ m ∈ Finset.range n, x (fin30 (2 * m + 2))) -
        (∑ m ∈ Finset.range n, x (fin30 (2 * m + 1)))
  | 0, _ => by simp [altSumR]
  | n + 1, hn => by
    have ih := altSumR_even x n (by omega)
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, altSumR, altSumR, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma altSumR_30 (x : Fin 30 → ℝ) :
    altSumR x 30 = (∑ m : Fin 15, x (evenIdx m)) - (∑ m : Fin 15, x (oddIdx m)) := by
  have h := altSumR_even x 15 le_rfl
  rw [h]
  have h1 : (∑ m ∈ Finset.range 15, x (fin30 (2 * m + 2))) = ∑ m : Fin 15, x (evenIdx m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hbij : (∑ m : Fin 15, x (fin30 (2 * m.val + 2))) = ∑ m : Fin 15, x (evenIdx (m + 1)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ext
      simp only [fin30, evenIdx, Fin.val_add, Fin.val_one]
      by_cases hm : m.val = 14
      · simp [hm]
      · have hlt : m.val + 1 < 15 := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hbij]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 15)) (fun m => x (evenIdx m))
  have h2 : (∑ m ∈ Finset.range 15, x (fin30 (2 * m + 1))) = ∑ m : Fin 15, x (oddIdx m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ext
    simp only [fin30, oddIdx]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]

private lemma gen_parityLin (i : Fin 30) (j : Fin 2) :
    parityLinSingle (generator i j) = (1, 1) := by
  have hev : (∑ m : Fin 15, (generator i j).1 (evenIdx m)) = 1 := by
    simp only [generator]
    rw [Finset.sum_add_distrib]
    by_cases h : i.val % 2 = 0
    · let m0 : Fin 15 := ⟨i.val / 2, by omega⟩
      have hm0 : evenIdx m0 = i := by
        ext; simp only [evenIdx, m0]; omega
      have h1 : (∑ m : Fin 15, if evenIdx m = i then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single m0]
        · simp [hm0]
        · intro m _ hne
          have : evenIdx m ≠ i := by
            intro heq
            apply hne
            ext
            have := congrArg Fin.val heq
            simp only [evenIdx, m0] at this ⊢
            omega
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ m0) hm
      have h2 : (∑ m : Fin 15, if evenIdx m = i + 1 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have : evenIdx m ≠ i + 1 := by
          intro heq
          have := congrArg Fin.val heq
          simp only [evenIdx, Fin.val_add, Fin.val_one] at this
          omega
        simp [this]
      rw [h1, h2, add_zero]
    · let m1 : Fin 15 := ⟨((i + 1 : Fin 30).val) / 2, by omega⟩
      have hi1_even : (i + 1 : Fin 30).val % 2 = 0 := by
        simp only [Fin.val_add, Fin.val_one]; omega
      have hm1 : evenIdx m1 = i + 1 := by
        ext; simp only [evenIdx, m1]; omega
      have h1 : (∑ m : Fin 15, if evenIdx m = i then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have : evenIdx m ≠ i := by
          intro heq
          have := congrArg Fin.val heq
          simp only [evenIdx] at this
          omega
        simp [this]
      have h2 : (∑ m : Fin 15, if evenIdx m = i + 1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single m1]
        · simp [hm1]
        · intro m _ hne
          have : evenIdx m ≠ i + 1 := by
            intro heq
            apply hne
            ext
            have := congrArg Fin.val heq
            simp only [evenIdx, m1] at this ⊢
            omega
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ m1) hm
      rw [h1, h2, zero_add]
  have htot : (∑ k : Fin 30, (generator i j).1 k) = 2 := by
    simp only [generator]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k : Fin 30, if k = i then (1 : ℝ) else 0) = 1 := by simp
    have h2 : (∑ k : Fin 30, if k = i + 1 then (1 : ℝ) else 0) = 1 := by simp
    rw [h1, h2]; norm_num
  have hodd : (∑ m : Fin 15, (generator i j).1 (oddIdx m)) = 1 := by
    rw [sum_fin30_eq_even_odd, Finset.sum_add_distrib, hev] at htot
    linarith
  exact Prod.ext hev hodd

private lemma direction_Q_eq_ker :
    (affineSpan ℝ Q).direction = LinearMap.ker parityLinSingle := by
  rw [Q, affineSpan_convexHull, direction_affineSpan]
  have hg0 : generator 0 0 ∈ {x : SingleSpace | ∃ (i : Fin 30) (j : Fin 2), x = generator i j} :=
    ⟨0, 0, rfl⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ hg0]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, j, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, gen_parityLin, sub_self]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hev0 : (∑ m : Fin 15, v.1 (evenIdx m)) = 0 := congrArg Prod.fst hv
    have hodd0 : (∑ m : Fin 15, v.1 (oddIdx m)) = 0 := congrArg Prod.snd hv
    set dir := Submodule.span ℝ ((fun x => x -ᵥ generator 0 0) ''
      {x : SingleSpace | ∃ (i : Fin 30) (j : Fin 2), x = generator i j})
    have hgen_sub : ∀ (i : Fin 30) (j : Fin 2), generator i j - generator 0 0 ∈ dir := fun i j =>
      Submodule.subset_span ⟨generator i j, ⟨i, j, rfl⟩, rfl⟩
    have huz : ((0 : Fin 30 → ℝ), (1 : ℝ)) ∈ dir := by
      have h := hgen_sub 0 1
      have heq : generator 0 1 - generator 0 0 = ((0 : Fin 30 → ℝ), (1 : ℝ)) := by
        ext k
        · simp [generator]
        · simp [generator]
      rwa [heq] at h
    have hwi : ∀ i : Fin 30,
        (fun k : Fin 30 => ((generator i 0).1 k - (generator 0 0).1 k), (0 : ℝ)) ∈ dir := by
      intro i
      have h1 := hgen_sub i 0
      have h2 := dir.smul_mem ((generator 0 0).2 - (generator i 0).2) huz
      have hadd := dir.add_mem h1 h2
      have heq : (generator i 0 - generator 0 0) +
          ((generator 0 0).2 - (generator i 0).2) • ((0 : Fin 30 → ℝ), (1 : ℝ)) =
          (fun k : Fin 30 => ((generator i 0).1 k - (generator 0 0).1 k), (0 : ℝ)) := by
        ext k
        · simp
        · simp
      rwa [heq] at hadd
    let c : Fin 30 → ℝ := fun i => altSumR v.1 i.val
    have hc_sum_adj : ∀ m : Fin 30, c (m - 1) + c m = v.1 m := by
      intro m
      by_cases hm0 : m.val = 0
      · have hm : m = 0 := Fin.ext hm0
        subst hm
        have hm1 : ((0 : Fin 30) - 1).val = 29 := by decide
        have h30 := altSumR_30 v.1
        rw [hev0, hodd0, sub_self] at h30
        have h30' : altSumR v.1 30 = v.1 0 - altSumR v.1 29 := rfl
        have hz0 : altSumR v.1 0 = 0 := rfl
        simp only [c, hm1, Fin.val_zero, hz0, add_zero]
        linarith
      · have hpos : 0 < m.val := Nat.pos_of_ne_zero hm0
        set r := m.val - 1
        have hm_eq : m.val = r + 1 := (Nat.sub_add_cancel hpos).symm
        have hm_fin : m = fin30 (r + 1) := by
          ext; simp only [fin30, hm_eq]; exact (Nat.mod_eq_of_lt (by omega)).symm
        have hm1_val : (m - 1).val = r := by
          rw [hm_fin, fin30_pred_succ]
          simp only [fin30]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [c, hm1_val, hm_eq, altSumR]
        rw [← hm_fin]
        ring
    have hcsum : (∑ i : Fin 30, c i) = 0 := by
      rw [sum_fin30_eq_even_odd]
      have hpair : ∀ m : Fin 15, c (evenIdx m) + c (oddIdx m) = v.1 (oddIdx m) := by
        intro m
        rw [evenIdx_eq_oddIdx_sub_one]
        exact hc_sum_adj (oddIdx m)
      simp_rw [hpair]
      exact hodd0
    have hv1_mem : (v.1, (0 : ℝ)) ∈ dir := by
      have hcomb := dir.sum_mem (t := Finset.univ) fun i _ => dir.smul_mem (c i) (hwi i)
      have heq : (∑ i : Fin 30,
          c i • (fun k : Fin 30 => ((generator i 0).1 k - (generator 0 0).1 k), (0 : ℝ))) =
          (v.1, (0 : ℝ)) := by
        ext k
        · rw [Prod.fst_sum, Finset.sum_apply]
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hcsum, zero_mul, sub_zero]
          simp only [generator, mul_add]
          rw [Finset.sum_add_distrib]
          have hs1 : (∑ i : Fin 30, c i * (if k = i then (1 : ℝ) else 0)) = c k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ k) h
          have hs2 : (∑ i : Fin 30, c i * (if k = i + 1 then (1 : ℝ) else 0)) = c (k - 1) := by
            rw [Finset.sum_eq_single (k - 1)]
            · simp
            · intro i _ hne
              have hne' : k ≠ i + 1 := by
                intro heq; apply hne; rw [heq, add_sub_cancel_right]
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ (k - 1)) h
          rw [hs1, hs2, add_comm, hc_sum_adj k]
        · simp [Prod.snd_sum]
      rwa [heq] at hcomb
    have hv_eq : v = (v.1, (0 : ℝ)) + v.2 • ((0 : Fin 30 → ℝ), (1 : ℝ)) := by
      ext k <;> simp
    rw [hv_eq]
    exact dir.add_mem hv1_mem (dir.smul_mem v.2 huz)

private def parityLinProd : Space →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun v := (parityLinSingle v.1, parityLinSingle v.2)
  map_add' u v := by ext <;> simp
  map_smul' r v := by ext <;> simp

private lemma direction_prod_eq_ker :
    (affineSpan ℝ productPolytope).direction = LinearMap.ker parityLinProd := by
  have hp0 : (generator 0 0, generator 0 0) ∈ productPolytope := ⟨gen_mem_Q 0 0, gen_mem_Q 0 0⟩
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp0]
  have hQ_ker : ∀ x ∈ Q, parityLinSingle (x - generator 0 0) = 0 := by
    intro x hx
    have hmem : x -ᵥ generator 0 0 ∈ (affineSpan ℝ Q).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hx)
        (subset_affineSpan ℝ Q (gen_mem_Q 0 0))
    rw [direction_Q_eq_ker, LinearMap.mem_ker] at hmem
    exact hmem
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, parityLinProd, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub]
    exact Prod.ext (hQ_ker x hx) (hQ_ker y hy)
  · intro ⟨u, v⟩ huv
    rw [LinearMap.mem_ker] at huv
    have hu : u ∈ (affineSpan ℝ Q).direction := by
      rw [direction_Q_eq_ker, LinearMap.mem_ker]
      exact congrArg Prod.fst huv
    have hv : v ∈ (affineSpan ℝ Q).direction := by
      rw [direction_Q_eq_ker, LinearMap.mem_ker]
      exact congrArg Prod.snd huv
    set dir := Submodule.span ℝ ((fun x => x -ᵥ (generator 0 0, generator 0 0)) '' productPolytope)
    have hleft : ∀ w ∈ (affineSpan ℝ Q).direction, (w, (0 : SingleSpace)) ∈ dir := by
      intro w hw
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (gen_mem_Q 0 0)] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨x, hx, rfl⟩
        exact Submodule.subset_span ⟨(x, generator 0 0), ⟨hx, gen_mem_Q 0 0⟩, by
          ext k <;> simp [vsub_eq_sub]⟩
      · exact dir.zero_mem
      · intro a b _ _ ha hb
        have h := dir.add_mem ha hb
        simpa using h
      · intro r a _ ha
        have h := dir.smul_mem r ha
        simpa using h
    have hright : ∀ w ∈ (affineSpan ℝ Q).direction, ((0 : SingleSpace), w) ∈ dir := by
      intro w hw
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (gen_mem_Q 0 0)] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, hy, rfl⟩
        exact Submodule.subset_span ⟨(generator 0 0, y), ⟨gen_mem_Q 0 0, hy⟩, by
          ext k <;> simp [vsub_eq_sub]⟩
      · exact dir.zero_mem
      · intro a b _ _ ha hb
        have h := dir.add_mem ha hb
        simpa using h
      · intro r a _ ha
        have h := dir.smul_mem r ha
        simpa using h
    have hsum := dir.add_mem (hleft u hu) (hright v hv)
    simpa using hsum

private lemma parityLinSingle_surj : Function.Surjective parityLinSingle := by
  rintro ⟨a, b⟩
  refine ⟨(fun k => if k = 0 then a else if k = 1 then b else 0, 0), ?_⟩
  ext
  · change (∑ m : Fin 15, if evenIdx m = 0 then a else if evenIdx m = 1 then b else 0) = a
    rw [Finset.sum_eq_single (0 : Fin 15)]
    · simp [evenIdx]
    · intro m _ hne
      have h0 : evenIdx m ≠ 0 := by
        intro h; apply hne; ext; have := congrArg Fin.val h; simp [evenIdx] at this; omega
      have h1 : evenIdx m ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp [evenIdx] at this
      simp [h0, h1]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 15)) h
  · change (∑ m : Fin 15, if oddIdx m = 0 then a else if oddIdx m = 1 then b else 0) = b
    rw [Finset.sum_eq_single (0 : Fin 15)]
    · simp [oddIdx]
    · intro m _ hne
      have h0 : oddIdx m ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp [oddIdx] at this
      have h1 : oddIdx m ≠ 1 := by
        intro h; apply hne; ext; have := congrArg Fin.val h; simp [oddIdx] at this; omega
      simp [h0, h1]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 15)) h

private lemma finrank_productPolytope :
    Module.finrank ℝ (affineSpan ℝ productPolytope).direction = 58 := by
  rw [direction_prod_eq_ker]
  have hsurj : Function.Surjective parityLinProd := by
    rintro ⟨p, q⟩
    rcases parityLinSingle_surj p with ⟨u, hu⟩
    rcases parityLinSingle_surj q with ⟨v, hv⟩
    exact ⟨(u, v), Prod.ext hu hv⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker parityLinProd
  have hrange : LinearMap.range parityLinProd = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at hrk
  have hcod : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = 4 := by
    simp [Module.finrank_prod, Module.finrank_self]
  have hdom : Module.finrank ℝ Space = 62 := by
    simp [Space, SingleSpace, Module.finrank_prod, Module.finrank_self]
  rw [hcod, hdom] at hrk
  exact Nat.add_left_cancel (n := 4) hrk

/-! ### Part 2: 3600 extreme points -/

private lemma extremePoints_Q_eq_range :
    Set.extremePoints ℝ Q = Set.range (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
  apply Set.Subset.antisymm
  · refine (extremePoints_convexHull_subset (𝕜 := ℝ)).trans ?_
    rintro _ ⟨i, j, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro _ ⟨⟨i₀, j₀⟩, rfl⟩
    rw [mem_extremePoints]
    refine ⟨gen_mem_Q i₀ j₀, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rw [mem_openSegment_iff_div] at hseg
    rcases hseg with ⟨a, b, ha, hb, hab_eq⟩
    rw [mem_Q_iff] at hy₁ hy₂
    rcases hy₁ with ⟨w₁, hw₁0, hw₁1, hw₁sum⟩
    rcases hy₂ with ⟨w₂, hw₂0, hw₂1, hw₂sum⟩
    set α := a / (a + b)
    set β := b / (a + b)
    have hα : 0 < α := div_pos ha (add_pos ha hb)
    have hβ : 0 < β := div_pos hb (add_pos ha hb)
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      rw [← add_div, div_self (ne_of_gt (add_pos ha hb))]
    let w : Fin 30 × Fin 2 → ℝ := fun p => α * w₁ p + β * w₂ p
    have hw0 : ∀ p, 0 ≤ w p := fun p =>
      add_nonneg (mul_nonneg hα.le (hw₁0 p)) (mul_nonneg hβ.le (hw₂0 p))
    have hw1 : (∑ p, w p) = 1 := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hαβ]
    have hwsum : (∑ p, w p • generator p.1 p.2) = generator i₀ j₀ := by
      simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hw₁sum, hw₂sum]
      exact hab_eq
    have hcoord0 : ∀ m : Fin 30, m ≠ i₀ → m ≠ i₀ + 1 →
        (w (m - 1, 0) + w (m - 1, 1)) + (w (m, 0) + w (m, 1)) = 0 := by
      intro m hne1 hne2
      have h := congrArg (fun x : SingleSpace => x.1 m) hwsum
      rw [weighted_sum_gen_fst] at h
      simpa [generator, hne1, hne2] using h
    have hwi0 : ∀ i : Fin 30, i ≠ i₀ → w (i, 0) = 0 ∧ w (i, 1) = 0 := by
      intro i hi
      by_cases h1 : i ≠ i₀ + 1
      · have h := hcoord0 i hi h1
        have h0a := hw0 (i - 1, 0); have h0b := hw0 (i - 1, 1)
        have h0c := hw0 (i, 0); have h0d := hw0 (i, 1)
        exact ⟨by linarith, by linarith⟩
      · push Not at h1
        have hne1 : i + 1 ≠ i₀ := by
          rw [h1]; exact fin30_ne_add_two i₀
        have hne2 : i + 1 ≠ i₀ + 1 := by
          rw [h1]; exact (fin30_ne_succ (i₀ + 1)).symm
        have h := hcoord0 (i + 1) hne1 hne2
        rw [add_sub_cancel_right] at h
        have h0a := hw0 (i, 0); have h0b := hw0 (i, 1)
        have h0c := hw0 (i + 1, 0); have h0d := hw0 (i + 1, 1)
        exact ⟨by linarith, by linarith⟩
    have hsum_i0 : w (i₀, 0) + w (i₀, 1) = 1 := by
      rw [← hw1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₀]
      · rw [Fin.sum_univ_two]
      · intro i _ hne
        rw [Fin.sum_univ_two, (hwi0 i hne).1, (hwi0 i hne).2, add_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hw_other : ∀ p : Fin 30 × Fin 2, p ≠ (i₀, j₀) → w p = 0 := by
      rintro ⟨i, j⟩ hne
      by_cases hi : i = i₀
      · subst i
        have hsnd := congrArg Prod.snd hwsum
        rw [weighted_sum_gen_snd] at hsnd
        have hw0_eq : w (0, 0) + w (0, 1) = if i₀ = 0 then 1 else 0 := by
          by_cases h0 : i₀ = 0
          · subst h0; simp [hsum_i0]
          · rw [if_neg h0, (hwi0 0 (Ne.symm h0)).1, (hwi0 0 (Ne.symm h0)).2, add_zero]
        have hsum1 : (∑ k : Fin 30, w (k, 1)) = w (i₀, 1) := by
          rw [Finset.sum_eq_single i₀]
          · intro k _ hk; exact (hwi0 k hk).2
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hw0_eq, hsum1] at hsnd
        have hwj : w (i₀, 1) = (j₀.val : ℝ) := by
          by_cases h0 : i₀ = 0 <;> simp [h0, generator] at hsnd ⊢ <;> linarith
        have hj : j ≠ j₀ := fun hj => hne (Prod.ext rfl hj)
        fin_cases j <;> fin_cases j₀
        · exact absurd rfl hj
        · dsimp only at hwj ⊢
          have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          simp only [h0, Nat.cast_one] at hwj ⊢
          linarith
        · dsimp only at hwj ⊢
          have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          simp only [h1, Nat.cast_zero] at hwj ⊢
          exact hwj
        · exact absurd rfl hj
      · fin_cases j
        · exact (hwi0 i hi).1
        · exact (hwi0 i hi).2
    have hw1_other : ∀ p, p ≠ (i₀, j₀) → w₁ p = 0 := by
      intro p hp
      have h0 := hw_other p hp
      dsimp [w] at h0
      have h1 := mul_nonneg hα.le (hw₁0 p)
      have h2 := mul_nonneg hβ.le (hw₂0 p)
      have hm : α * w₁ p = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hα)
    have hw2_other : ∀ p, p ≠ (i₀, j₀) → w₂ p = 0 := by
      intro p hp
      have h0 := hw_other p hp
      dsimp [w] at h0
      have h1 := mul_nonneg hα.le (hw₁0 p)
      have h2 := mul_nonneg hβ.le (hw₂0 p)
      have hm : β * w₂ p = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hβ)
    have hw1_one : w₁ (i₀, j₀) = 1 := by
      rw [← hw₁1, Finset.sum_eq_single (i₀, j₀)]
      · intro p _ hp; exact hw1_other p hp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw2_one : w₂ (i₀, j₀) = 1 := by
      rw [← hw₂1, Finset.sum_eq_single (i₀, j₀)]
      · intro p _ hp; exact hw2_other p hp
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · rw [← hw₁sum, Finset.sum_eq_single (i₀, j₀)]
      · simp [hw1_one]
      · intro p _ hp; simp [hw1_other p hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← hw₂sum, Finset.sum_eq_single (i₀, j₀)]
      · simp [hw2_one]
      · intro p _ hp; simp [hw2_other p hp]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma extremePoints_prod_eq :
    Set.extremePoints ℝ productPolytope = (Set.extremePoints ℝ Q) ×ˢ (Set.extremePoints ℝ Q) := by
  ext ⟨x, y⟩
  simp only [Set.mem_prod, mem_extremePoints, productPolytope, mem_openSegment_iff_div]
  constructor
  · rintro ⟨⟨hxQ, hyQ⟩, h⟩
    refine ⟨⟨hxQ, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, heq⟩ => ?_⟩,
      ⟨hyQ, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, heq⟩ => ?_⟩⟩
    · have h' := h (x₁, y) ⟨hx₁, hyQ⟩ (x₂, y) ⟨hx₂, hyQ⟩ ⟨a, b, ha, hb, by
        ext k
        · exact congrArg (fun z : SingleSpace => z.1 k) heq
        · exact congrArg Prod.snd heq
        · simp only [Prod.smul_snd, Prod.snd_add]
          rw [← add_smul, ← add_div, div_self (ne_of_gt (add_pos ha hb)), one_smul]
        · simp only [Prod.smul_snd, Prod.snd_add]
          rw [← add_smul, ← add_div, div_self (ne_of_gt (add_pos ha hb)), one_smul]⟩
      exact ⟨congrArg Prod.fst h'.1, congrArg Prod.fst h'.2⟩
    · have h' := h (x, y₁) ⟨hxQ, hy₁⟩ (x, y₂) ⟨hxQ, hy₂⟩ ⟨a, b, ha, hb, by
        ext k
        · simp only [Prod.smul_fst, Prod.fst_add]
          rw [← add_smul, ← add_div, div_self (ne_of_gt (add_pos ha hb)), one_smul]
        · simp only [Prod.smul_fst, Prod.fst_add]
          rw [← add_smul, ← add_div, div_self (ne_of_gt (add_pos ha hb)), one_smul]
        · exact congrArg (fun z : SingleSpace => z.1 k) heq
        · exact congrArg Prod.snd heq⟩
      exact ⟨congrArg Prod.snd h'.1, congrArg Prod.snd h'.2⟩
  · rintro ⟨⟨hxQ, hxE⟩, ⟨hyQ, hyE⟩⟩
    refine ⟨⟨hxQ, hyQ⟩, fun ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ⟨a, b, ha, hb, heq⟩ => ?_⟩
    have hx := hxE x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, congrArg Prod.fst heq⟩
    have hy := hyE y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, congrArg Prod.snd heq⟩
    exact ⟨Prod.ext hx.1 hy.1, Prod.ext hx.2 hy.2⟩

private lemma extremePoints_ncard :
    (Set.extremePoints ℝ productPolytope).ncard = 3600 := by
  rw [extremePoints_prod_eq, Set.ncard_prod, extremePoints_Q_eq_range,
    Set.ncard_range_of_injective gen_inj]
  simp

/-! ### Characterization of lattice points in dilates of Q -/

private def InSingleDilate (k : ℕ) (u : SingleLattice) : Prop :=
  ∃ y ∈ Q, (k : ℝ) • y = embedSingle u

private lemma inDilate_iff (k : ℕ) (z : LatticePoint) :
    InDilate k z ↔ InSingleDilate k z.1 ∧ InSingleDilate k z.2 := by
  constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, h⟩
    exact ⟨⟨y₁, hy₁, congrArg Prod.fst h⟩, ⟨y₂, hy₂, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
    exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, Prod.ext h₁ h₂⟩

private lemma inSingleDilate_iff_real (k : ℕ) (u : SingleLattice) :
    InSingleDilate k u ↔
      ∃ c : Fin 30 → ℝ,
        (∀ i, 0 ≤ c i) ∧
        (∑ i, c i = (k : ℝ)) ∧
        (∀ m : Fin 30, (u.1 m : ℝ) = c (m - 1) + c m) ∧
        332 * c 0 ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ 332 * c 0 + (k : ℝ) := by
  constructor
  · rintro ⟨y, hyQ, hky⟩
    rw [mem_Q_iff] at hyQ
    rcases hyQ with ⟨w, hw0, hw1, rfl⟩
    let c : Fin 30 → ℝ := fun i => (k : ℝ) * (w (i, 0) + w (i, 1))
    refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact mul_nonneg (Nat.cast_nonneg k) (add_nonneg (hw0 _) (hw0 _))
    · simp only [c, ← Finset.mul_sum]
      have hs : (∑ i : Fin 30, (w (i, 0) + w (i, 1))) = 1 := by
        rw [← hw1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
      rw [hs, mul_one]
    · intro m
      have hm := congrArg (fun x : SingleSpace => x.1 m) hky
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, embedSingle] at hm
      rw [weighted_sum_gen_fst] at hm
      dsimp [c]
      linarith
    · have hs := congrArg Prod.snd hky
      simp only [Prod.smul_snd, smul_eq_mul, embedSingle] at hs
      rw [weighted_sum_gen_snd] at hs
      have hnn : 0 ≤ (k : ℝ) * ∑ i : Fin 30, w (i, 1) :=
        mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun i _ => hw0 (i, 1))
      dsimp [c]
      linarith
    · have hs := congrArg Prod.snd hky
      simp only [Prod.smul_snd, smul_eq_mul, embedSingle] at hs
      rw [weighted_sum_gen_snd] at hs
      have hle : ∑ i : Fin 30, w (i, 1) ≤ 1 := by
        rw [← hw1, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.sum_univ_two]
        linarith [hw0 (i, 0)]
      have hkle : (k : ℝ) * ∑ i : Fin 30, w (i, 1) ≤ (k : ℝ) := by
        calc (k : ℝ) * ∑ i : Fin 30, w (i, 1) ≤ (k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
          _ = (k : ℝ) := mul_one _
      dsimp [c]
      linarith
  · rintro ⟨c, hc0, hcsum, hcadj, hz1, hz2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hci0 : ∀ i : Fin 30, c i = 0 := by
        have h : ∑ i : Fin 30, c i = 0 := by simpa using hcsum
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc0 j)).mp h i (Finset.mem_univ i)
      refine ⟨generator 0 0, gen_mem_Q 0 0, ?_⟩
      ext m
      · simp only [Nat.cast_zero, zero_smul, Prod.fst_zero, Pi.zero_apply, embedSingle]
        have := hcadj m
        rw [hci0 (m - 1), hci0 m, add_zero] at this
        linarith
      · simp only [Nat.cast_zero, zero_smul, Prod.snd_zero, embedSingle]
        simp only [hci0 0, mul_zero, Nat.cast_zero, add_zero] at hz1 hz2
        linarith
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      let α : ℝ := ((u.2 : ℝ) - 332 * c 0) / (k : ℝ)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hkpos.le
      have hα1 : α ≤ 1 := (div_le_one hkpos).mpr (by linarith)
      let w : Fin 30 × Fin 2 → ℝ := fun p =>
        if p.2 = 0 then (1 - α) * (c p.1 / (k : ℝ)) else α * (c p.1 / (k : ℝ))
      have hw0 : ∀ p, 0 ≤ w p := by
        rintro ⟨i, j⟩
        by_cases hj : j = 0
        · simp only [w, hj, ↓reduceIte]
          exact mul_nonneg (by linarith) (div_nonneg (hc0 i) hkpos.le)
        · simp only [w, hj, ↓reduceIte]
          exact mul_nonneg hα0 (div_nonneg (hc0 i) hkpos.le)
      have hw_pair : ∀ i : Fin 30, w (i, 0) + w (i, 1) = c i / (k : ℝ) := by
        intro i
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [w, ↓reduceIte, hne]
        ring
      have hw1 : (∑ p, w p) = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_two, hw_pair, ← Finset.sum_div, hcsum, div_self hkne]
      refine ⟨∑ p, w p • generator p.1 p.2, (mem_Q_iff _).mpr ⟨w, hw0, hw1, rfl⟩, ?_⟩
      ext m
      · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, embedSingle]
        rw [weighted_sum_gen_fst, hw_pair, hw_pair, mul_add, mul_div_cancel₀ _ hkne,
          mul_div_cancel₀ _ hkne, hcadj m]
      · simp only [Prod.smul_snd, smul_eq_mul, embedSingle]
        rw [weighted_sum_gen_snd, hw_pair]
        have hne : (1 : Fin 2) ≠ 0 := by decide
        have hs1 : (∑ i : Fin 30, w (i, 1)) = α := by
          simp only [w, hne, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_div, hcsum, div_self hkne,
            mul_one]
        rw [hs1, mul_add, ← mul_assoc, mul_comm (k : ℝ) 332, mul_assoc, mul_div_cancel₀ _ hkne]
        dsimp [α]
        rw [mul_div_cancel₀ _ hkne]
        ring

private def altSumZ (x : Fin 30 → ℤ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => x (fin30 (r + 1)) - altSumZ x r

private lemma altSumZ_cast (x : Fin 30 → ℤ) :
    ∀ r : ℕ, (altSumZ x r : ℝ) = altSumR (fun i => (x i : ℝ)) r
  | 0 => by simp [altSumZ, altSumR]
  | r + 1 => by simp [altSumZ, altSumR, altSumZ_cast x r]

private lemma c_eq_altSumR {c x : Fin 30 → ℝ} (h : ∀ m : Fin 30, x m = c (m - 1) + c m) :
    ∀ r : ℕ, c (fin30 r) = (-1 : ℝ) ^ r * c 0 + altSumR x r
  | 0 => by simp [fin30, altSumR]
  | r + 1 => by
    have ih := c_eq_altSumR h r
    have hstep := h (fin30 (r + 1))
    rw [fin30_pred_succ] at hstep
    rw [altSumR, pow_succ]
    linarith

private def lowerZ (x : Fin 30 → ℤ) : ℤ :=
  (Finset.univ.image fun m : Fin 15 => -altSumZ x (2 * m.val)).max'
    (Finset.univ_nonempty.image _)

private def upperZ (x : Fin 30 → ℤ) : ℤ :=
  (Finset.univ.image fun m : Fin 15 => altSumZ x (2 * m.val + 1)).min'
    (Finset.univ_nonempty.image _)

private lemma neg_altSumZ_le_lowerZ (x : Fin 30 → ℤ) (m : Fin 15) :
    -altSumZ x (2 * m.val) ≤ lowerZ x := by
  unfold lowerZ
  exact Finset.le_max' (Finset.univ.image fun m : Fin 15 => -altSumZ x (2 * m.val))
    (-altSumZ x (2 * m.val)) (Finset.mem_image_of_mem _ (Finset.mem_univ m))

private lemma lowerZ_le_iff (x : Fin 30 → ℤ) (t : ℤ) :
    lowerZ x ≤ t ↔ ∀ m : Fin 15, -altSumZ x (2 * m.val) ≤ t := by
  simp [lowerZ]

private lemma upperZ_le_altSumZ (x : Fin 30 → ℤ) (m : Fin 15) :
    upperZ x ≤ altSumZ x (2 * m.val + 1) := by
  unfold upperZ
  exact Finset.min'_le (Finset.univ.image fun m : Fin 15 => altSumZ x (2 * m.val + 1))
    (altSumZ x (2 * m.val + 1)) (Finset.mem_image_of_mem _ (Finset.mem_univ m))

private lemma le_upperZ_iff (x : Fin 30 → ℤ) (t : ℤ) :
    t ≤ upperZ x ↔ ∀ m : Fin 15, t ≤ altSumZ x (2 * m.val + 1) := by
  simp [upperZ]

private lemma lowerZ_nonneg (x : Fin 30 → ℤ) : 0 ≤ lowerZ x := by
  have h := neg_altSumZ_le_lowerZ x 0
  simpa [altSumZ] using h

private lemma exists_eq_lowerZ (x : Fin 30 → ℤ) :
    ∃ m : Fin 15, lowerZ x = -altSumZ x (2 * m.val) := by
  rcases Finset.mem_image.mp (Finset.max'_mem
      (Finset.univ.image fun m : Fin 15 => -altSumZ x (2 * m.val))
      (Finset.univ_nonempty.image _)) with ⟨m, _, hm⟩
  exact ⟨m, hm.symm⟩

private lemma exists_eq_upperZ (x : Fin 30 → ℤ) :
    ∃ m : Fin 15, upperZ x = altSumZ x (2 * m.val + 1) := by
  rcases Finset.mem_image.mp (Finset.min'_mem
      (Finset.univ.image fun m : Fin 15 => altSumZ x (2 * m.val + 1))
      (Finset.univ_nonempty.image _)) with ⟨m, _, hm⟩
  exact ⟨m, hm.symm⟩

private lemma inSingleDilate_iff_int (k : ℕ) (u : SingleLattice) :
    InSingleDilate k u ↔
      altSumZ u.1 30 = 0 ∧
      (∑ m : Fin 15, u.1 (oddIdx m)) = (k : ℤ) ∧
      lowerZ u.1 ≤ upperZ u.1 ∧
      332 * lowerZ u.1 ≤ u.2 ∧ u.2 ≤ 332 * upperZ u.1 + (k : ℤ) := by
  rw [inSingleDilate_iff_real]
  constructor
  · rintro ⟨c, hc0, hcsum, hcadj, hz1, hz2⟩
    have hc_eq := c_eq_altSumR hcadj
    have h30R : altSumR (fun i => (u.1 i : ℝ)) 30 = 0 := by
      have h := hc_eq 30
      have hf : fin30 30 = 0 := by decide
      rw [hf] at h
      have h1 : (-1 : ℝ) ^ 30 = 1 := by norm_num
      rw [h1, one_mul] at h
      linarith
    have h30 : altSumZ u.1 30 = 0 := by
      have : (altSumZ u.1 30 : ℝ) = (0 : ℤ) := by rw [altSumZ_cast, h30R]; simp
      exact Int.cast_injective this
    have hodd_sumR : (∑ m : Fin 15, (u.1 (oddIdx m) : ℝ)) = (k : ℝ) := by
      rw [← hcsum, sum_fin30_eq_even_odd]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [evenIdx_eq_oddIdx_sub_one, ← hcadj]
    have hodd_sum : (∑ m : Fin 15, u.1 (oddIdx m)) = (k : ℤ) := by
      have : ((∑ m : Fin 15, u.1 (oddIdx m) : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by
        simpa using hodd_sumR
      exact Int.cast_injective this
    have hL_le : (lowerZ u.1 : ℝ) ≤ c 0 := by
      rcases exists_eq_lowerZ u.1 with ⟨m, hL⟩
      rw [hL]
      have hcm := hc_eq (2 * m.val)
      have hpow : (-1 : ℝ) ^ (2 * m.val) = 1 := by rw [pow_mul]; norm_num
      rw [hpow, one_mul, ← altSumZ_cast] at hcm
      have hnn := hc0 (fin30 (2 * m.val))
      rw [Int.cast_neg]
      linarith
    have hU_ge : c 0 ≤ (upperZ u.1 : ℝ) := by
      rcases exists_eq_upperZ u.1 with ⟨m, hU⟩
      rw [hU]
      have hcm := hc_eq (2 * m.val + 1)
      have hpow : (-1 : ℝ) ^ (2 * m.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow, neg_one_mul, ← altSumZ_cast] at hcm
      have hnn := hc0 (fin30 (2 * m.val + 1))
      linarith
    have hLU : lowerZ u.1 ≤ upperZ u.1 := by
      have : (lowerZ u.1 : ℝ) ≤ (upperZ u.1 : ℝ) := le_trans hL_le hU_ge
      exact_mod_cast this
    have hz1' : 332 * lowerZ u.1 ≤ u.2 := by
      have : ((332 * lowerZ u.1 : ℤ) : ℝ) ≤ (u.2 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hz2' : u.2 ≤ 332 * upperZ u.1 + (k : ℤ) := by
      have : (u.2 : ℝ) ≤ ((332 * upperZ u.1 + (k : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨h30, hodd_sum, hLU, hz1', hz2'⟩
  · rintro ⟨h30, hodd_sum, hLU, hz1, hz2⟩
    let t : ℝ := max (lowerZ u.1 : ℝ) (((u.2 : ℝ) - (k : ℝ)) / 332)
    have htL : (lowerZ u.1 : ℝ) ≤ t := le_max_left _ _
    have htU : t ≤ (upperZ u.1 : ℝ) := by
      refine max_le (by exact_mod_cast hLU) ?_
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 332)]
      have hz2R : (u.2 : ℝ) ≤ 332 * (upperZ u.1 : ℝ) + (k : ℝ) := by exact_mod_cast hz2
      linarith
    let c : Fin 30 → ℝ := fun i => (-1 : ℝ) ^ i.val * t + (altSumZ u.1 i.val : ℝ)
    have hc0_eq : c 0 = t := by simp [c, altSumZ]
    have hc_adj : ∀ m : Fin 30, (u.1 m : ℝ) = c (m - 1) + c m := by
      intro m
      by_cases hm0 : m.val = 0
      · have hm : m = 0 := Fin.ext hm0
        subst hm
        have hm1 : ((0 : Fin 30) - 1).val = 29 := by decide
        have h30' : u.1 0 - altSumZ u.1 29 = 0 := h30
        have h30R : (u.1 0 : ℝ) - (altSumZ u.1 29 : ℝ) = 0 := by exact_mod_cast h30'
        have hz0 : altSumZ u.1 0 = 0 := rfl
        have hpow : (-1 : ℝ) ^ 29 = -1 := by norm_num
        simp only [c, hm1, Fin.val_zero, hz0, pow_zero, one_mul, add_zero, Int.cast_zero, hpow]
        linarith
      · have hpos : 0 < m.val := Nat.pos_of_ne_zero hm0
        set r := m.val - 1
        have hm_eq : m.val = r + 1 := (Nat.sub_add_cancel hpos).symm
        have hm_fin : m = fin30 (r + 1) := by
          ext; simp only [fin30, hm_eq]; exact (Nat.mod_eq_of_lt (by omega)).symm
        have hm1_val : (m - 1).val = r := by
          rw [hm_fin, fin30_pred_succ]
          simp only [fin30]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [c, hm1_val, hm_eq, altSumZ, pow_succ, Int.cast_sub]
        rw [← hm_fin]
        ring
    refine ⟨c, ?_, ?_, hc_adj, ?_, ?_⟩
    · intro i
      by_cases hev : i.val % 2 = 0
      · let m : Fin 15 := ⟨i.val / 2, by omega⟩
        have hi : i.val = 2 * m.val := by simp [m]; omega
        have hpow : (-1 : ℝ) ^ (2 * m.val) = 1 := by rw [pow_mul]; norm_num
        have hle : (-altSumZ u.1 (2 * m.val) : ℝ) ≤ (lowerZ u.1 : ℝ) := by
          have := neg_altSumZ_le_lowerZ u.1 m
          exact_mod_cast this
        simp only [c, hi, hpow, one_mul]
        linarith
      · let m : Fin 15 := ⟨i.val / 2, by omega⟩
        have hi : i.val = 2 * m.val + 1 := by simp [m]; omega
        have hpow : (-1 : ℝ) ^ (2 * m.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have hle : (upperZ u.1 : ℝ) ≤ (altSumZ u.1 (2 * m.val + 1) : ℝ) := by
          have := upperZ_le_altSumZ u.1 m
          exact_mod_cast this
        simp only [c, hi, hpow, neg_one_mul]
        linarith
    · rw [sum_fin30_eq_even_odd]
      have hpair : ∀ m : Fin 15, c (evenIdx m) + c (oddIdx m) = (u.1 (oddIdx m) : ℝ) := by
        intro m
        rw [evenIdx_eq_oddIdx_sub_one, ← hc_adj]
      simp_rw [hpair]
      exact_mod_cast hodd_sum
    · rw [hc0_eq]
      have hz1R : 332 * (lowerZ u.1 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hz1
      have h1 : (lowerZ u.1 : ℝ) ≤ (u.2 : ℝ) / 332 := by linarith
      have h2 : ((u.2 : ℝ) - (k : ℝ)) / 332 ≤ (u.2 : ℝ) / 332 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hmax : t ≤ (u.2 : ℝ) / 332 := max_le h1 h2
      linarith
    · rw [hc0_eq]
      have hge : ((u.2 : ℝ) - (k : ℝ)) / 332 ≤ t := le_max_right _ _
      linarith

/-! ### Part 3: Very ample (HasDecomposition for all k ≥ 332) -/

private def genLat (i : Fin 30) (j : Fin 2) : SingleLattice :=
  (fun k => (if k = i then 1 else 0) + (if k = i + 1 then 1 else 0),
    (if i = 0 then 332 else 0) + (j.val : ℤ))

private lemma embedSingle_genLat (i : Fin 30) (j : Fin 2) :
    embedSingle (genLat i j) = generator i j := by
  ext k
  · simp [embedSingle, genLat, generator]
  · simp [embedSingle, genLat, generator]

private lemma decompose_single {k : ℕ} (hk : 332 ≤ k) (u : SingleLattice)
    (hu : InSingleDilate k u) :
    ∃ v : Fin k → SingleLattice,
      (∀ r : Fin k, embedSingle (v r) ∈ Q) ∧ (∑ r : Fin k, v r) = u := by
  rw [inSingleDilate_iff_int] at hu
  rcases hu with ⟨h30, hodd_sum, hLU, hz1, hz2⟩
  let t₀ : ℤ := min (upperZ u.1) (u.2 / 332)
  have htL : lowerZ u.1 ≤ t₀ := by
    refine le_min hLU ?_
    omega
  have htU : t₀ ≤ upperZ u.1 := min_le_left _ _
  have hzt1 : 332 * t₀ ≤ u.2 := by
    have h1 : t₀ ≤ u.2 / 332 := min_le_right _ _
    omega
  have hzt2 : u.2 ≤ 332 * t₀ + (k : ℤ) := by
    by_cases h : upperZ u.1 ≤ u.2 / 332
    · have : t₀ = upperZ u.1 := min_eq_left h
      rw [this]
      exact hz2
    · have : t₀ = u.2 / 332 := min_eq_right (le_of_not_ge h)
      rw [this]
      omega
  let cZ : Fin 30 → ℤ := fun i => (-1 : ℤ) ^ i.val * t₀ + altSumZ u.1 i.val
  have hcZ_nonneg : ∀ i : Fin 30, 0 ≤ cZ i := by
    intro i
    by_cases hev : i.val % 2 = 0
    · let m : Fin 15 := ⟨i.val / 2, by omega⟩
      have hi : i.val = 2 * m.val := by simp [m]; omega
      have hpow : (-1 : ℤ) ^ (2 * m.val) = 1 := by rw [pow_mul]; norm_num
      have hle := neg_altSumZ_le_lowerZ u.1 m
      simp only [cZ, hi, hpow, one_mul]
      omega
    · let m : Fin 15 := ⟨i.val / 2, by omega⟩
      have hi : i.val = 2 * m.val + 1 := by simp [m]; omega
      have hpow : (-1 : ℤ) ^ (2 * m.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have hle := upperZ_le_altSumZ u.1 m
      simp only [cZ, hi, hpow, neg_one_mul]
      omega
  let c : Fin 30 → ℕ := fun i => (cZ i).toNat
  have hc_cast : ∀ i : Fin 30, (c i : ℤ) = cZ i := fun i => Int.toNat_of_nonneg (hcZ_nonneg i)
  have hc_adj : ∀ m : Fin 30, (c (m - 1) : ℤ) + (c m : ℤ) = u.1 m := by
    intro m
    rw [hc_cast, hc_cast]
    by_cases hm0 : m.val = 0
    · have hm : m = 0 := Fin.ext hm0
      subst hm
      have hm1 : ((0 : Fin 30) - 1).val = 29 := by decide
      have h30' : u.1 0 - altSumZ u.1 29 = 0 := h30
      have hz0 : altSumZ u.1 0 = 0 := rfl
      have hpow : (-1 : ℤ) ^ 29 = -1 := by norm_num
      simp only [cZ, hm1, Fin.val_zero, hz0, pow_zero, one_mul, add_zero, hpow]
      omega
    · have hpos : 0 < m.val := Nat.pos_of_ne_zero hm0
      set r := m.val - 1
      have hm_eq : m.val = r + 1 := (Nat.sub_add_cancel hpos).symm
      have hm_fin : m = fin30 (r + 1) := by
        ext; simp only [fin30, hm_eq]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hm1_val : (m - 1).val = r := by
        rw [hm_fin, fin30_pred_succ]
        simp only [fin30]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [cZ, hm1_val, hm_eq, altSumZ, pow_succ]
      rw [← hm_fin]
      ring
  have hcsum : (∑ i : Fin 30, c i) = k := by
    have hZ : ((∑ i : Fin 30, c i : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_sum, sum_fin30_eq_even_odd]
      have hpair : ∀ m : Fin 15, (c (evenIdx m) : ℤ) + (c (oddIdx m) : ℤ) = u.1 (oddIdx m) := by
        intro m
        rw [evenIdx_eq_oddIdx_sub_one, hc_adj]
      simp_rw [hpair]
      exact hodd_sum
    exact Int.ofNat.inj hZ
  have hc0 : (c 0 : ℤ) = t₀ := by simp [hc_cast, cZ, altSumZ]
  let s : ℕ := (u.2 - 332 * t₀).toNat
  have hs_cast : (s : ℤ) = u.2 - 332 * t₀ := Int.toNat_of_nonneg (by omega)
  have hs_le : s ≤ k := by omega
  let e : (Σ i : Fin 30, Fin (c i)) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hcsum])
  let idx : Fin k → Fin 30 := fun r => (e.symm r).1
  let jfn : Fin k → Fin 2 := fun r => if r.val < s then 1 else 0
  refine ⟨fun r => genLat (idx r) (jfn r), fun r => ?_, ?_⟩
  · rw [embedSingle_genLat]
    exact gen_mem_Q _ _
  · have hsum_idx : ∀ g : Fin 30 → ℤ, (∑ r : Fin k, g (idx r)) = ∑ i : Fin 30, (c i : ℤ) * g i := by
      intro g
      have h1 : (∑ r : Fin k, g (idx r)) = ∑ x : (Σ i : Fin 30, Fin (c i)), g x.1 := by
        simpa [idx] using Equiv.sum_comp e.symm (fun x : (Σ i : Fin 30, Fin (c i)) => g x.1)
      rw [h1, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.sum_const]
    ext m
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp only [genLat]
      rw [hsum_idx (fun i => (if m = i then (1 : ℤ) else 0) + (if m = i + 1 then 1 else 0))]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hs1 : (∑ i : Fin 30, (c i : ℤ) * (if m = i then 1 else 0)) = (c m : ℤ) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ m) h
      have hs2 : (∑ i : Fin 30, (c i : ℤ) * (if m = i + 1 then 1 else 0)) = (c (m - 1) : ℤ) := by
        rw [Finset.sum_eq_single (m - 1)]
        · simp
        · intro i _ hne
          have hne' : m ≠ i + 1 := by
            intro heq; apply hne; rw [heq, add_sub_cancel_right]
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ (m - 1)) h
      rw [hs1, hs2, add_comm, hc_adj m]
    · rw [Prod.snd_sum]
      simp only [genLat, Finset.sum_add_distrib]
      rw [hsum_idx (fun i => if i = 0 then (332 : ℤ) else 0)]
      have hs0 : (∑ i : Fin 30, (c i : ℤ) * (if i = 0 then (332 : ℤ) else 0)) = 332 * (c 0 : ℤ) := by
        rw [Finset.sum_eq_single 0]
        · simp [mul_comm]
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ (0 : Fin 30)) h
      have hsj : (∑ r : Fin k, ((jfn r).val : ℤ)) = (s : ℤ) := by
        have h1 : ∀ r : Fin k, ((jfn r).val : ℤ) = if r.val < s then 1 else 0 := by
          intro r
          dsimp [jfn]
          split_ifs <;> simp
        simp_rw [h1]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter fun r : Fin k => r.val < s).card = s := by
          conv_rhs => rw [← Finset.card_range s]
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_range.mpr hr
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a < s := Finset.mem_range.mp ha
            exact ⟨⟨a, by omega⟩, by simp [ha'], rfl⟩
        rw [hcard]
      rw [hs0, hc0, hsj, hs_cast]
      ring

private lemma very_ample : ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → HasDecomposition k := by
  refine ⟨332, by decide, fun k hk z hz => ?_⟩
  rw [inDilate_iff] at hz
  rcases decompose_single hk z.1 hz.1 with ⟨v₁, hv₁Q, hv₁sum⟩
  rcases decompose_single hk z.2 hz.2 with ⟨v₂, hv₂Q, hv₂sum⟩
  refine ⟨fun r => (v₁ r, v₂ r), fun r => ⟨hv₁Q r, hv₂Q r⟩, ?_⟩
  exact Prod.ext (by simpa [Prod.fst_sum] using hv₁sum) (by simpa [Prod.snd_sum] using hv₂sum)

/-! ### Part 4: Failure of IDP at k = 15 -/

private lemma single_lattice_snd_band (u : SingleLattice) (hu : embedSingle u ∈ Q) :
    ∃ b : ℕ, 332 * (b : ℤ) ≤ u.2 ∧ u.2 ≤ 332 * (b : ℤ) + 1 := by
  have h1 : InSingleDilate 1 u := ⟨embedSingle u, hu, by simp⟩
  rw [inSingleDilate_iff_int] at h1
  rcases h1 with ⟨_, hodd_sum, hLU, hz1, hz2⟩
  have h15 : 15 * (upperZ u.1 - lowerZ u.1) ≤ 1 := by
    have hdiff : ∀ m : Fin 15, upperZ u.1 - lowerZ u.1 ≤ u.1 (oddIdx m) := by
      intro m
      have hL := neg_altSumZ_le_lowerZ u.1 m
      have hU := upperZ_le_altSumZ u.1 m
      have hf : fin30 (2 * m.val + 1) = oddIdx m := by
        ext
        simp only [fin30, oddIdx]
        exact Nat.mod_eq_of_lt (by omega)
      have hstep : altSumZ u.1 (2 * m.val + 1) = u.1 (oddIdx m) - altSumZ u.1 (2 * m.val) := by
        rw [altSumZ, hf]
      omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 15))) (fun m _ => hdiff m)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hodd_sum] at hsum
    simpa using hsum
  have heq : upperZ u.1 = lowerZ u.1 := by omega
  have hnn : 0 ≤ lowerZ u.1 := lowerZ_nonneg u.1
  refine ⟨(lowerZ u.1).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hnn]; exact hz1
  · rw [Int.toNat_of_nonneg hnn, ← heq]; exact hz2

private lemma not_idp : ∃ k : ℕ, 2 ≤ k ∧ ¬ HasDecomposition k := by
  refine ⟨15, by decide, fun hdec => ?_⟩
  let u₀ : SingleLattice := (fun _ => 1, 166)
  have hu₀ : InSingleDilate 15 u₀ := by
    rw [inSingleDilate_iff_real]
    refine ⟨fun _ => (1 / 2 : ℝ), fun _ => by norm_num, ?_, fun _ => by norm_num [u₀],
      by norm_num [u₀], by norm_num [u₀]⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hz₀ : InDilate 15 (u₀, u₀) := (inDilate_iff 15 (u₀, u₀)).mpr ⟨hu₀, hu₀⟩
  rcases hdec (u₀, u₀) hz₀ with ⟨v, hvQ, hvsum⟩
  have hband : ∀ r : Fin 15, ∃ b : ℕ, 332 * (b : ℤ) ≤ (v r).1.2 ∧ (v r).1.2 ≤ 332 * (b : ℤ) + 1 :=
    fun r => single_lattice_snd_band (v r).1 (hvQ r).1
  choose b hb1 hb2 using hband
  have hsum_snd : (∑ r : Fin 15, (v r).1.2) = 166 := by
    have h := congrArg (fun p : LatticePoint => p.1.2) hvsum
    simpa [Prod.fst_sum, Prod.snd_sum, u₀] using h
  have hlow := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 15))) (fun r _ => hb1 r)
  have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 15))) (fun r _ => hb2 r)
  rw [hsum_snd, ← Finset.mul_sum] at hlow
  rw [hsum_snd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hhigh
  set B : ℤ := ∑ r : Fin 15, (b r : ℤ)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  simp only [nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hhigh
  omega

/-! ### Part 5: Exact Ehrhart counts for k ≤ 27 and non-unimodality of h* -/

private def compFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter (fun c => ∑ i, c i = k)

private lemma mem_compFinset {n k : ℕ} {c : Fin n → ℕ} :
    c ∈ compFinset n k ↔ (∑ i : Fin n, c i) = k := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : c i ≤ ∑ j : Fin n, c j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma hockey_stick (n : ℕ) :
    ∀ k : ℕ, (∑ m ∈ Finset.range (k + 1), Nat.choose (m + n) n) = Nat.choose (k + n + 1) (n + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, hockey_stick n k]
    have h1 : k + 1 + n = k + n + 1 := by omega
    rw [h1, Nat.choose_succ_succ (k + n + 1) n, add_comm]

private lemma card_compFinset :
    ∀ (n k : ℕ), (compFinset (n + 1) k).card = Nat.choose (k + n) n
  | 0, k => by
    have h : compFinset 1 k = {fun _ : Fin 1 => k} := by
      ext c
      simp only [mem_compFinset, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro hc
        ext i
        fin_cases i
        exact hc
      · rintro rfl; rfl
    rw [h, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | n + 1, k => by
    let fcons : ℕ → (Fin (n + 1) → ℕ) → (Fin (n + 2) → ℕ) :=
      fun j c' => Fin.cons (α := fun _ => ℕ) j c'
    have hsplit : compFinset (n + 2) k =
        (Finset.range (k + 1)).biUnion fun j =>
          (compFinset (n + 1) (k - j)).image (fcons j) := by
      ext c
      simp only [mem_compFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hc
        rw [Fin.sum_univ_succ] at hc
        refine ⟨c 0, by omega, Fin.tail c, ?_, Fin.cons_self_tail c⟩
        change (∑ i : Fin (n + 1), c i.succ) = k - c 0
        omega
      · rintro ⟨j, hj, c', hc', rfl⟩
        rw [Fin.sum_univ_succ]
        have h0 : fcons j c' 0 = j := Fin.cons_zero (α := fun _ => ℕ) j c'
        have htail : (∑ i : Fin (n + 1), fcons j c' i.succ) = ∑ i : Fin (n + 1), c' i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Fin.cons_succ (α := fun _ => ℕ) j c' i
        rw [h0, htail, hc']
        omega
    rw [hsplit, Finset.card_biUnion]
    · have hterm : ∀ j ∈ Finset.range (k + 1),
          ((compFinset (n + 1) (k - j)).image (fcons j)).card = Nat.choose (k - j + n) n := by
        intro j _
        rw [Finset.card_image_of_injective]
        · exact card_compFinset n (k - j)
        · intro a b hab
          have := congrArg Fin.tail hab
          simpa [fcons] using this
      rw [Finset.sum_congr rfl hterm]
      have hrefl : (∑ j ∈ Finset.range (k + 1), Nat.choose (k - j + n) n) =
          ∑ m ∈ Finset.range (k + 1), Nat.choose (m + n) n := by
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have := Finset.mem_range.mp hj₁
          have := Finset.mem_range.mp hj₂
          omega
        · intro m hm
          have := Finset.mem_range.mp hm
          exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hrefl, hockey_stick n k, add_assoc]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨a₂, _, h⟩
      have h0 := congrArg (fun f : Fin (n + 2) → ℕ => f 0) h
      simp [fcons] at h0
      exact hne h0.symm

private def allEvenPos (k : ℕ) : Finset (Fin 30 → ℕ) :=
  (compFinset 30 k).filter (fun c => ∀ m : Fin 15, 1 ≤ c (evenIdx m))

private def allOddPos (k : ℕ) : Finset (Fin 30 → ℕ) :=
  (compFinset 30 k).filter (fun c => ∀ m : Fin 15, 1 ≤ c (oddIdx m))

private def canonFinset (k : ℕ) : Finset (Fin 30 → ℕ) :=
  (compFinset 30 k).filter (fun c => ∃ m : Fin 15, c (evenIdx m) = 0)

private lemma card_allEvenPos (k : ℕ) : (allEvenPos k).card = Nat.choose (k + 14) 29 := by
  by_cases hk : k < 15
  · have hemp : allEvenPos k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      simp only [allEvenPos, Finset.mem_filter, mem_compFinset] at hc
      have hsum : 15 ≤ ∑ i : Fin 30, c i := by
        rw [sum_fin30_eq_even_odd]
        calc 15 = ∑ _m : Fin 15, 1 := by simp
          _ ≤ ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) :=
              Finset.sum_le_sum fun m _ => by have := hc.2 m; omega
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hge : 15 ≤ k := Nat.le_of_not_lt hk
    have hcard : (allEvenPos k).card = (compFinset 30 (k - 15)).card := by
      refine Finset.card_bij (fun c _ => fun i : Fin 30 => if i.val % 2 = 0 then c i - 1 else c i)
        ?_ ?_ ?_
      · intro c hc
        simp only [allEvenPos, Finset.mem_filter, mem_compFinset] at hc ⊢
        rw [sum_fin30_eq_even_odd]
        have heq : (∑ m : Fin 15,
            ((if (evenIdx m).val % 2 = 0 then c (evenIdx m) - 1 else c (evenIdx m)) +
             (if (oddIdx m).val % 2 = 0 then c (oddIdx m) - 1 else c (oddIdx m)))) + 15 =
            ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) := by
          have h15 : (15 : ℕ) = ∑ _m : Fin 15, 1 := by simp
          conv_lhs => arg 2; rw [h15]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have he : (evenIdx m).val % 2 = 0 := by simp [evenIdx]
          have ho : ¬ (oddIdx m).val % 2 = 0 := by simp [oddIdx]
          simp only [he, ho, ↓reduceIte]
          have := hc.2 m
          omega
        rw [← sum_fin30_eq_even_odd, hc.1] at heq
        omega
      · intro c₁ hc₁ c₂ hc₂ h
        simp only [allEvenPos, Finset.mem_filter] at hc₁ hc₂
        ext i
        have hi := congrFun h i
        by_cases he : i.val % 2 = 0
        · simp only [he, ↓reduceIte] at hi
          let m : Fin 15 := ⟨i.val / 2, by omega⟩
          have hm : evenIdx m = i := by ext; simp [evenIdx, m]; omega
          have h1 := hc₁.2 m; have h2 := hc₂.2 m
          rw [hm] at h1 h2
          omega
        · simpa [he] using hi
      · intro d hd
        rw [mem_compFinset] at hd
        refine ⟨fun i : Fin 30 => if i.val % 2 = 0 then d i + 1 else d i, ?_, ?_⟩
        · simp only [allEvenPos, Finset.mem_filter, mem_compFinset]
          refine ⟨?_, fun m => ?_⟩
          · rw [sum_fin30_eq_even_odd]
            have heq : (∑ m : Fin 15,
                ((if (evenIdx m).val % 2 = 0 then d (evenIdx m) + 1 else d (evenIdx m)) +
                 (if (oddIdx m).val % 2 = 0 then d (oddIdx m) + 1 else d (oddIdx m)))) =
                (∑ m : Fin 15, (d (evenIdx m) + d (oddIdx m))) + 15 := by
              have h15 : (15 : ℕ) = ∑ _m : Fin 15, 1 := by simp
              conv_rhs => arg 2; rw [h15]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              have he : (evenIdx m).val % 2 = 0 := by simp [evenIdx]
              have ho : ¬ (oddIdx m).val % 2 = 0 := by simp [oddIdx]
              simp only [he, ho, ↓reduceIte]
              omega
            rw [heq, ← sum_fin30_eq_even_odd, hd]
            omega
          · have he : (evenIdx m).val % 2 = 0 := by simp [evenIdx]
            simp only [he, ↓reduceIte]
            omega
        · ext i
          by_cases he : i.val % 2 = 0 <;> simp [he]
    rw [hcard, card_compFinset 29 (k - 15)]
    congr 1; omega

private lemma card_allOddPos (k : ℕ) : (allOddPos k).card = Nat.choose (k + 14) 29 := by
  by_cases hk : k < 15
  · have hemp : allOddPos k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      simp only [allOddPos, Finset.mem_filter, mem_compFinset] at hc
      have hsum : 15 ≤ ∑ i : Fin 30, c i := by
        rw [sum_fin30_eq_even_odd]
        calc 15 = ∑ _m : Fin 15, 1 := by simp
          _ ≤ ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) :=
              Finset.sum_le_sum fun m _ => by have := hc.2 m; omega
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hge : 15 ≤ k := Nat.le_of_not_lt hk
    have hcard : (allOddPos k).card = (compFinset 30 (k - 15)).card := by
      refine Finset.card_bij (fun c _ => fun i : Fin 30 => if i.val % 2 = 0 then c i else c i - 1)
        ?_ ?_ ?_
      · intro c hc
        simp only [allOddPos, Finset.mem_filter, mem_compFinset] at hc ⊢
        rw [sum_fin30_eq_even_odd]
        have heq : (∑ m : Fin 15,
            ((if (evenIdx m).val % 2 = 0 then c (evenIdx m) else c (evenIdx m) - 1) +
             (if (oddIdx m).val % 2 = 0 then c (oddIdx m) else c (oddIdx m) - 1))) + 15 =
            ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) := by
          have h15 : (15 : ℕ) = ∑ _m : Fin 15, 1 := by simp
          conv_lhs => arg 2; rw [h15]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have he : (evenIdx m).val % 2 = 0 := by simp [evenIdx]
          have ho : ¬ (oddIdx m).val % 2 = 0 := by simp [oddIdx]
          simp only [he, ho, ↓reduceIte]
          have := hc.2 m
          omega
        rw [← sum_fin30_eq_even_odd, hc.1] at heq
        omega
      · intro c₁ hc₁ c₂ hc₂ h
        simp only [allOddPos, Finset.mem_filter] at hc₁ hc₂
        ext i
        have hi := congrFun h i
        by_cases he : i.val % 2 = 0
        · simpa [he] using hi
        · simp only [he, ↓reduceIte] at hi
          let m : Fin 15 := ⟨i.val / 2, by omega⟩
          have hm : oddIdx m = i := by ext; simp [oddIdx, m]; omega
          have h1 := hc₁.2 m; have h2 := hc₂.2 m
          rw [hm] at h1 h2
          omega
      · intro d hd
        rw [mem_compFinset] at hd
        refine ⟨fun i : Fin 30 => if i.val % 2 = 0 then d i else d i + 1, ?_, ?_⟩
        · simp only [allOddPos, Finset.mem_filter, mem_compFinset]
          refine ⟨?_, fun m => ?_⟩
          · rw [sum_fin30_eq_even_odd]
            have heq : (∑ m : Fin 15,
                ((if (evenIdx m).val % 2 = 0 then d (evenIdx m) else d (evenIdx m) + 1) +
                 (if (oddIdx m).val % 2 = 0 then d (oddIdx m) else d (oddIdx m) + 1))) =
                (∑ m : Fin 15, (d (evenIdx m) + d (oddIdx m))) + 15 := by
              have h15 : (15 : ℕ) = ∑ _m : Fin 15, 1 := by simp
              conv_rhs => arg 2; rw [h15]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              have he : (evenIdx m).val % 2 = 0 := by simp [evenIdx]
              have ho : ¬ (oddIdx m).val % 2 = 0 := by simp [oddIdx]
              simp only [he, ho, ↓reduceIte]
              omega
            rw [heq, ← sum_fin30_eq_even_odd, hd]
            omega
          · have ho : ¬ (oddIdx m).val % 2 = 0 := by simp [oddIdx]
            simp only [ho, ↓reduceIte]
            omega
        · ext i
          by_cases he : i.val % 2 = 0 <;> simp [he]
    rw [hcard, card_compFinset 29 (k - 15)]
    congr 1; omega

private lemma card_canonFinset (k : ℕ) :
    (canonFinset k).card + Nat.choose (k + 14) 29 = Nat.choose (k + 29) 29 := by
  have hsub : allEvenPos k ⊆ compFinset 30 k := Finset.filter_subset _ _
  have hsdiff : compFinset 30 k \ allEvenPos k = canonFinset k := by
    ext c
    simp only [Finset.mem_sdiff, allEvenPos, canonFinset, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hnot⟩
      refine ⟨hc, ?_⟩
      by_contra hno
      apply hnot
      refine ⟨hc, fun m => ?_⟩
      by_contra hlt
      apply hno
      exact ⟨m, by omega⟩
    · rintro ⟨hc, ⟨m, hm⟩⟩
      exact ⟨hc, fun h => by have := h.2 m; omega⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, card_allEvenPos, card_compFinset 29 k] at hcard
  exact hcard

private def xOfC (c : Fin 30 → ℕ) : Fin 30 → ℤ :=
  fun m => (c (m - 1) : ℤ) + (c m : ℤ)

private lemma altSumZ_xOfC (c : Fin 30 → ℕ) :
    ∀ r : ℕ, altSumZ (xOfC c) r = (c (fin30 r) : ℤ) - (-1 : ℤ) ^ r * (c 0 : ℤ)
  | 0 => by simp [altSumZ, fin30]
  | r + 1 => by
    rw [altSumZ, altSumZ_xOfC c r]
    simp only [xOfC, fin30_pred_succ, pow_succ]
    ring

private def minOdd (c : Fin 30 → ℕ) : ℕ :=
  (Finset.univ.image fun m : Fin 15 => c (oddIdx m)).min' (Finset.univ_nonempty.image _)

private lemma minOdd_le (c : Fin 30 → ℕ) (m : Fin 15) : minOdd c ≤ c (oddIdx m) := by
  unfold minOdd
  exact Finset.min'_le (Finset.univ.image fun m : Fin 15 => c (oddIdx m))
    (c (oddIdx m)) (Finset.mem_image_of_mem _ (Finset.mem_univ m))

private lemma exists_eq_minOdd (c : Fin 30 → ℕ) : ∃ m : Fin 15, minOdd c = c (oddIdx m) := by
  rcases Finset.mem_image.mp (Finset.min'_mem
      (Finset.univ.image fun m : Fin 15 => c (oddIdx m))
      (Finset.univ_nonempty.image _)) with ⟨m, _, hm⟩
  exact ⟨m, hm.symm⟩

private lemma lowerZ_xOfC {k : ℕ} {c : Fin 30 → ℕ} (hc : c ∈ canonFinset k) :
    lowerZ (xOfC c) = (c 0 : ℤ) := by
  simp only [canonFinset, Finset.mem_filter] at hc
  apply le_antisymm
  · rw [lowerZ_le_iff]
    intro m
    rw [altSumZ_xOfC]
    have hpow : (-1 : ℤ) ^ (2 * m.val) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul]
    omega
  · rcases hc.2 with ⟨m₀, hm₀⟩
    have h := neg_altSumZ_le_lowerZ (xOfC c) m₀
    rw [altSumZ_xOfC] at h
    have hpow : (-1 : ℤ) ^ (2 * m₀.val) = 1 := by rw [pow_mul]; norm_num
    have hf : fin30 (2 * m₀.val) = evenIdx m₀ := by
      ext; simp [fin30, evenIdx, Nat.mod_eq_of_lt (by omega : 2 * m₀.val < 30)]
    rw [hpow, one_mul, hf, hm₀] at h
    omega

private lemma upperZ_xOfC (c : Fin 30 → ℕ) :
    upperZ (xOfC c) = (c 0 : ℤ) + (minOdd c : ℤ) := by
  apply le_antisymm
  · rcases exists_eq_minOdd c with ⟨m₀, hm₀⟩
    have h := upperZ_le_altSumZ (xOfC c) m₀
    rw [altSumZ_xOfC] at h
    have hpow : (-1 : ℤ) ^ (2 * m₀.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hf : fin30 (2 * m₀.val + 1) = oddIdx m₀ := by
      ext; simp [fin30, oddIdx, Nat.mod_eq_of_lt (by omega : 2 * m₀.val + 1 < 30)]
    rw [hpow, neg_one_mul, hf, ← hm₀] at h
    omega
  · rw [le_upperZ_iff]
    intro m
    rw [altSumZ_xOfC]
    have hpow : (-1 : ℤ) ^ (2 * m.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hf : fin30 (2 * m.val + 1) = oddIdx m := by
      ext; simp [fin30, oddIdx, Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 < 30)]
    rw [hpow, neg_one_mul, hf]
    have hle := minOdd_le c m
    omega

private lemma xOfC_injOn {k : ℕ} {c₁ c₂ : Fin 30 → ℕ}
    (h₁ : c₁ ∈ canonFinset k) (h₂ : c₂ ∈ canonFinset k) (heq : xOfC c₁ = xOfC c₂) :
    c₁ = c₂ := by
  have hc0Z : (c₁ 0 : ℤ) = (c₂ 0 : ℤ) := by
    rw [← lowerZ_xOfC h₁, ← lowerZ_xOfC h₂, heq]
  ext i
  have h := congrArg (fun x => altSumZ x i.val) heq
  rw [altSumZ_xOfC, altSumZ_xOfC, hc0Z] at h
  have hf : fin30 i.val = i := by
    ext; simp [fin30, Nat.mod_eq_of_lt i.isLt]
  rw [hf] at h
  have hiZ : (c₁ i : ℤ) = (c₂ i : ℤ) := by omega
  exact Int.ofNat.inj hiZ

private def singleDilateFinset (k : ℕ) : Finset SingleLattice :=
  (canonFinset k).biUnion fun c =>
    (Finset.Icc (332 * (c 0 : ℤ)) (332 * ((c 0 : ℤ) + (minOdd c : ℤ)) + (k : ℤ))).image
      fun z => (xOfC c, z)

private lemma singleDilateFinset_coe (k : ℕ) :
    (singleDilateFinset k : Set SingleLattice) = {u | InSingleDilate k u} := by
  ext ⟨x, z⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, singleDilateFinset, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, inSingleDilate_iff_int]
  constructor
  · rintro ⟨c, hc, z', ⟨hz1, hz2⟩, rfl, rfl⟩
    have hc_sum : (∑ i : Fin 30, c i) = k := mem_compFinset.mp (Finset.mem_filter.mp hc).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [altSumZ_xOfC]
      have hf : fin30 30 = 0 := by decide
      have hpow : (-1 : ℤ) ^ 30 = 1 := by norm_num
      rw [hf, hpow, one_mul, sub_self]
    · have hpair : ∀ m : Fin 15, xOfC c (oddIdx m) = (c (evenIdx m) : ℤ) + (c (oddIdx m) : ℤ) := by
        intro m
        simp only [xOfC, ← evenIdx_eq_oddIdx_sub_one]
      simp_rw [hpair]
      rw [← sum_fin30_eq_even_odd (fun i => (c i : ℤ)), ← Nat.cast_sum, hc_sum]
    · rw [lowerZ_xOfC hc, upperZ_xOfC]; omega
    · rw [lowerZ_xOfC hc]; exact hz1
    · rw [upperZ_xOfC]; exact hz2
  · rintro ⟨h30, hodd_sum, hLU, hz1, hz2⟩
    let cZ : Fin 30 → ℤ := fun i => (-1 : ℤ) ^ i.val * lowerZ x + altSumZ x i.val
    have hcZ_nonneg : ∀ i : Fin 30, 0 ≤ cZ i := by
      intro i
      by_cases hev : i.val % 2 = 0
      · let m : Fin 15 := ⟨i.val / 2, by omega⟩
        have hi : i.val = 2 * m.val := by simp [m]; omega
        have hpow : (-1 : ℤ) ^ (2 * m.val) = 1 := by rw [pow_mul]; norm_num
        have hle := neg_altSumZ_le_lowerZ x m
        simp only [cZ, hi, hpow, one_mul]
        omega
      · let m : Fin 15 := ⟨i.val / 2, by omega⟩
        have hi : i.val = 2 * m.val + 1 := by simp [m]; omega
        have hpow : (-1 : ℤ) ^ (2 * m.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have hle := upperZ_le_altSumZ x m
        simp only [cZ, hi, hpow, neg_one_mul]
        omega
    let c : Fin 30 → ℕ := fun i => (cZ i).toNat
    have hc_cast : ∀ i : Fin 30, (c i : ℤ) = cZ i := fun i => Int.toNat_of_nonneg (hcZ_nonneg i)
    have hx_eq : xOfC c = x := by
      ext m
      simp only [xOfC, hc_cast]
      by_cases hm0 : m.val = 0
      · have hm : m = 0 := Fin.ext hm0
        subst hm
        have hm1 : ((0 : Fin 30) - 1).val = 29 := by decide
        have h30' : x 0 - altSumZ x 29 = 0 := h30
        have hz0 : altSumZ x 0 = 0 := rfl
        have hpow : (-1 : ℤ) ^ 29 = -1 := by norm_num
        simp only [cZ, hm1, Fin.val_zero, hz0, pow_zero, one_mul, add_zero, hpow]
        omega
      · have hpos : 0 < m.val := Nat.pos_of_ne_zero hm0
        set r := m.val - 1
        have hm_eq : m.val = r + 1 := (Nat.sub_add_cancel hpos).symm
        have hm_fin : m = fin30 (r + 1) := by
          ext; simp only [fin30, hm_eq]; exact (Nat.mod_eq_of_lt (by omega)).symm
        have hm1_val : (m - 1).val = r := by
          rw [hm_fin, fin30_pred_succ]
          simp only [fin30]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [cZ, hm1_val, hm_eq, altSumZ, pow_succ]
        rw [← hm_fin]
        ring
    have hc_canon : c ∈ canonFinset k := by
      simp only [canonFinset, Finset.mem_filter, mem_compFinset]
      refine ⟨?_, ?_⟩
      · have hZ : ((∑ i : Fin 30, c i : ℕ) : ℤ) = (k : ℤ) := by
          rw [Nat.cast_sum, sum_fin30_eq_even_odd]
          have hpair : ∀ m : Fin 15, (c (evenIdx m) : ℤ) + (c (oddIdx m) : ℤ) = x (oddIdx m) := by
            intro m
            rw [evenIdx_eq_oddIdx_sub_one]
            exact congrFun hx_eq (oddIdx m)
          simp_rw [hpair]
          exact hodd_sum
        exact Int.ofNat.inj hZ
      · rcases exists_eq_lowerZ x with ⟨m₀, hL⟩
        refine ⟨m₀, ?_⟩
        have hZ : (c (evenIdx m₀) : ℤ) = 0 := by
          rw [hc_cast]
          have hpow : (-1 : ℤ) ^ (2 * m₀.val) = 1 := by rw [pow_mul]; norm_num
          simp only [cZ, evenIdx, hpow, one_mul]
          omega
        exact Int.ofNat.inj hZ
    have hc0 : (c 0 : ℤ) = lowerZ x := by
      have hz0 : altSumZ x 0 = 0 := rfl
      simp only [hc_cast, cZ, Fin.val_zero, pow_zero, one_mul, hz0, add_zero]
    have hU : (c 0 : ℤ) + (minOdd c : ℤ) = upperZ x := by
      rw [← upperZ_xOfC c, hx_eq]
    have hz1' : 332 * (c 0 : ℤ) ≤ z := by rw [hc0]; exact hz1
    have hz2' : z ≤ 332 * ((c 0 : ℤ) + (minOdd c : ℤ)) + (k : ℤ) := by rw [hU]; exact hz2
    exact ⟨c, hc_canon, z, ⟨hz1', hz2'⟩, hx_eq, rfl⟩

private lemma card_singleDilateFinset {k : ℕ} (hk : k ≤ 27) :
    (singleDilateFinset k).card =
      (k + 1) * Nat.choose (k + 29) 29 + (331 - k) * Nat.choose (k + 14) 29 := by
  have hdisj : Set.PairwiseDisjoint (canonFinset k : Set (Fin 30 → ℕ))
      (fun c => (Finset.Icc (332 * (c 0 : ℤ))
        (332 * ((c 0 : ℤ) + (minOdd c : ℤ)) + (k : ℤ))).image fun z => (xOfC c, z)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨z₂, _, h⟩
    have hx : xOfC c₁ = xOfC c₂ := (Prod.mk.inj h).1.symm
    exact hne (xOfC_injOn hc₁ hc₂ hx)
  rw [singleDilateFinset, Finset.card_biUnion hdisj]
  have hfiber : ∀ c ∈ canonFinset k,
      ((Finset.Icc (332 * (c 0 : ℤ))
        (332 * ((c 0 : ℤ) + (minOdd c : ℤ)) + (k : ℤ))).image fun z => (xOfC c, z)).card =
      (k + 1) + (if c ∈ allOddPos k then 332 else 0) := by
    intro c hc
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Int.card_Icc]
    have hcsum : (∑ i : Fin 30, c i) = k := mem_compFinset.mp (Finset.mem_filter.mp hc).1
    have hmin : minOdd c = if c ∈ allOddPos k then 1 else 0 := by
      by_cases hodd : c ∈ allOddPos k
      · rw [if_pos hodd]
        have hall : ∀ m : Fin 15, 1 ≤ c (oddIdx m) := (Finset.mem_filter.mp hodd).2
        have hge1 : 1 ≤ minOdd c := by
          rcases exists_eq_minOdd c with ⟨m₀, hm₀⟩
          rw [hm₀]; exact hall m₀
        have hle1 : minOdd c ≤ 1 := by
          by_contra hgt
          have hge2 : ∀ m : Fin 15, 2 ≤ c (oddIdx m) := by
            intro m
            have hm := minOdd_le c m
            omega
          have h30 : 30 ≤ ∑ i : Fin 30, c i := by
            rw [sum_fin30_eq_even_odd]
            calc 30 = ∑ _m : Fin 15, 2 := by simp
              _ ≤ ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) :=
                  Finset.sum_le_sum fun m _ => by have := hge2 m; omega
          omega
        omega
      · rw [if_neg hodd]
        have hex : ∃ m : Fin 15, c (oddIdx m) = 0 := by
          by_contra hno
          apply hodd
          simp only [allOddPos, Finset.mem_filter, mem_compFinset]
          refine ⟨hcsum, fun m => ?_⟩
          by_contra hlt
          apply hno
          exact ⟨m, by omega⟩
        rcases hex with ⟨m₀, hm₀⟩
        have hle0 : minOdd c ≤ 0 := by
          have := minOdd_le c m₀
          omega
        omega
    rw [hmin]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hfiber, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite_mem]
  have hsub : allOddPos k ⊆ canonFinset k := by
    intro c hc
    simp only [allOddPos, canonFinset, Finset.mem_filter, mem_compFinset] at hc ⊢
    refine ⟨hc.1, ?_⟩
    by_contra hno
    have hev : ∀ m : Fin 15, 1 ≤ c (evenIdx m) := by
      intro m
      by_contra hlt
      apply hno
      exact ⟨m, by omega⟩
    have h30 : 30 ≤ ∑ i : Fin 30, c i := by
      rw [sum_fin30_eq_even_odd]
      calc 30 = ∑ _m : Fin 15, 2 := by simp
        _ ≤ ∑ m : Fin 15, (c (evenIdx m) + c (oddIdx m)) :=
            Finset.sum_le_sum fun m _ => by have := hev m; have := hc.2 m; omega
    omega
  rw [Finset.inter_eq_right.mpr hsub, Finset.sum_const, smul_eq_mul, card_allOddPos]
  have hcan := card_canonFinset k
  zify [(by omega : k ≤ 331)] at hcan ⊢
  linear_combination (k + 1 : ℤ) * hcan

private lemma ncard_inDilate {k : ℕ} (hk : k ≤ 27) :
    {z : LatticePoint | InDilate k z}.ncard = (singleCountFormula k) ^ 2 := by
  have hset : {z : LatticePoint | InDilate k z} =
      {u : SingleLattice | InSingleDilate k u} ×ˢ {u : SingleLattice | InSingleDilate k u} := by
    ext ⟨u₁, u₂⟩
    exact inDilate_iff k (u₁, u₂)
  rw [hset, Set.ncard_prod, ← singleDilateFinset_coe, Set.ncard_coe_finset,
    card_singleDilateFinset hk, sq, singleCountFormula, choose_eq_fastChoose, choose_eq_fastChoose]

private lemma starCoefficient_eq_formula {r : ℕ} (hr : r ≤ 27) :
    starCoefficient r = starFormula r := by
  unfold starCoefficient starFormula
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ 27 := by
    have := Finset.mem_range.mp hk
    omega
  rw [ncard_inDilate hk_le, Nat.cast_pow, choose_eq_fastChoose]

private lemma star_non_unimodal :
    starCoefficient 26 < starCoefficient 25 ∧ starCoefficient 26 < starCoefficient 27 := by
  rw [starCoefficient_eq_formula (by decide), starCoefficient_eq_formula (by decide),
    starCoefficient_eq_formula (by decide)]
  exact starFormula_non_unimodal

end

end OMA.Arxiv260821507

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21507.main :=
  ⟨OMA.Arxiv260821507.finrank_productPolytope,
   OMA.Arxiv260821507.extremePoints_ncard,
   OMA.Arxiv260821507.very_ample,
   OMA.Arxiv260821507.not_idp,
   OMA.Arxiv260821507.star_non_unimodal⟩
