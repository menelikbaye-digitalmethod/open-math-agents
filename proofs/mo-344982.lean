import OMAStatements.S_mo_344982

open Finset OMA.S_mo_344982

private theorem binary_cap {s a : ℕ} (hs : 0 < s) (x : Fin s → Fin a) (y : Fin s → Fin 2)
    (hy : fair y) : information x y ≤ Real.log 2 := by
  have bound (i : Fin s) : Real.log (likelihoodRatio x y i : ℝ) ≤ Real.log 2 := by
    let A := univ.filter (fun j => x j = x i)
    let J := univ.filter (fun j => x j = x i ∧ y j = y i)
    have hpos : 0 < J.card := card_pos.mpr ⟨i, by simp [J]⟩
    have hle : J.card ≤ A.card := card_le_card (by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩)
    have hA : 0 < A.card := hpos.trans_le hle
    have eqRatio : likelihoodRatio x y i = (J.card / (s : ℚ)) / ((A.card / (s : ℚ)) * (1/2)) := by
      unfold likelihoodRatio
      rw [hy]
      rfl
    have sp : 0 < (s : ℚ) := by exact_mod_cast hs
    have ap : 0 < (A.card : ℚ) := by exact_mod_cast hA
    have jp : 0 < (J.card : ℚ) := by exact_mod_cast hpos
    have ratio : likelihoodRatio x y i = 2 * J.card / A.card := by
      rw [eqRatio]
      field_simp
    rw [ratio]
    apply Real.log_le_log
    · exact_mod_cast (show 0 < 2 * (J.card : ℚ) / A.card by positivity)
    · exact_mod_cast (show (2 * (J.card : ℚ)) / A.card ≤ 2 from
        (div_le_iff₀ ap).mpr (by exact_mod_cast (Nat.mul_le_mul_left 2 hle)))
  rw [information, div_le_iff₀ (by exact_mod_cast hs : 0 < (s : ℝ))]
  simpa [nsmul_eq_mul, mul_comm] using sum_le_sum (s := (univ : Finset (Fin s))) (fun i _ => bound i)

private theorem constant_information {s a b : ℕ} (hs : 0 < s) (x : Fin s → Fin a) (y : Fin s → Fin b)
    (r : ℚ) (h : ∀ i, likelihoodRatio x y i = r) : information x y = Real.log (r : ℝ) := by
  simp [information, h, nsmul_eq_mul, (by exact_mod_cast hs.ne' : (s:ℝ) ≠ 0)]

private theorem mass_nonnegative {s k : ℕ} (x : Fin s → Fin k) (v : Fin k) : 0 ≤ mass x v := by
  unfold mass
  positivity

private theorem zero_transport {k : ℕ} (p q : Fin k → ℚ) (hp : ∀ i, 0 ≤ p i) (h : ∀ i, p i = q i) :
    Wasserstein p q 0 := by
  let w (i j : Fin k) : ℝ := if i = j then p i else 0
  have hw : IsPlan p q w := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · dsimp [w]; split_ifs <;> positivity [hp i]
    · simp [w]
    · simpa [w] using congrArg (fun z : ℚ => (z:ℝ)) (h j)
  refine ⟨⟨w, hw, ?_⟩, ?_⟩
  · simp [cost, w, ite_mul]
  · rintro c ⟨v,hv,rfl⟩
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hv.1 i j) (abs_nonneg _)

private theorem difference_le_cost {k : ℕ} {p q : Fin k → ℚ} {w : Fin k → Fin k → ℝ}
    (hw : IsPlan p q w) :
    (∑ i, (p i : ℝ) * i.val) - (∑ j, (q j : ℝ) * j.val) ≤ cost w := by
  calc
    _ = (∑ i, ∑ j, w i j * i.val) - (∑ i, ∑ j, w i j * j.val) := by
      congr 1
      · simp_rw [← sum_mul, hw.2.1]
      · rw [Finset.sum_comm]
        simp_rw [← sum_mul, hw.2.2]
    _ = ∑ i, ∑ j, w i j * ((i.val : ℝ) - j.val) := by simp [mul_sub, sum_sub_distrib]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_abs_self _) (hw.1 i j)

private def x8 (i : Fin 16) : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide +kernel)⟩
private def y8 (i : Fin 16) : Fin 8 :=
  ⟨4*(i.val/8%2) + 2*(i.val%2) + (i.val/2%2), by omega⟩
private def x3 (i : Fin 4) : Fin 3 := ⟨1+i.val%2, by omega⟩
private def yNear (i : Fin 4) : Fin 3 := ⟨1+i.val/2, by omega⟩
private def yFar (i : Fin 4) : Fin 3 := ⟨i.val%2, by omega⟩

private theorem far_transport : Wasserstein (mass x3) (mass yFar) 1 := by
  have px : ∀ i, mass x3 i = if i.val=0 then 0 else 1/2 := by decide +kernel
  have py : ∀ j, mass yFar j = if j.val=2 then 0 else 1/2 := by decide +kernel
  let w (i j : Fin 3) : ℝ := if (i.val=1 ∧ j.val=0) ∨ (i.val=2 ∧ j.val=1) then 1/2 else 0
  have plan : IsPlan (mass x3) (mass yFar) w := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · dsimp [w]; split_ifs <;> norm_num
    · rw [px]; fin_cases i <;> norm_num [w, Fin.sum_univ_succ]
    · rw [py]; fin_cases j <;> norm_num [w, Fin.sum_univ_succ]
  refine ⟨⟨w, plan, ?_⟩, ?_⟩
  · norm_num [cost, w, Fin.sum_univ_succ]
  · rintro c ⟨v,hv,rfl⟩
    have z := difference_le_cost hv
    norm_num [Fin.sum_univ_succ, px, py] at z
    exact z

private theorem mean_eq_count {s k : ℕ} (x : Fin s → Fin k) :
    mean x = ((∑ i, (x i).val : ℕ):ℝ)/s := by simp [mean]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_344982.main := by
  refine ⟨fun hs x y hy => binary_cap hs x y hy, by decide +kernel, ?_, ?_⟩
  · have uniform : ∀ j, mass x8 j = 1/8 ∧ mass y8 j = 1/8 := by decide +kernel
    have same : ∀ j, mass x8 j = mass y8 j := fun j => (uniform j).1.trans (uniform j).2.symm
    refine ⟨x8, y8, uniform, (by unfold fair; decide +kernel), (by unfold fair; decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      zero_transport _ _ (mass_nonnegative x8) same, ?_⟩
    · exact_mod_cast constant_information (by decide +kernel) x8 (bit ∘ y8) 2 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) y8 (bit ∘ x8) 2 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) x8 (bit ∘ x8) 2 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) x8 y8 4 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) x8 x8 8 (by decide +kernel)
    · simpa using constant_information (by decide +kernel) (bit ∘ x8) (bit ∘ y8) 1 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) (bit ∘ x8) (bit ∘ x8) 2 (by decide +kernel)
    · have h : (∑ i, (bit (x8 i)).val) = (∑ i, (bit (y8 i)).val) := by decide +kernel
      simp only [mean_eq_count, Function.comp_apply, h, sub_self]
  · refine ⟨x3, yNear, yFar, ?_, ?_, zero_transport _ _ (mass_nonnegative x3) (by decide +kernel),
      far_transport, ?_, ?_⟩
    · simpa using constant_information (by decide +kernel) x3 yNear 1 (by decide +kernel)
    · exact_mod_cast constant_information (by decide +kernel) x3 yFar 2 (by decide +kernel)
    · have h : (∑ i, (x3 i).val) = (∑ i, (yNear i).val) := by decide +kernel
      simp [mean_eq_count, h]
    · have h₁ : (∑ i, (x3 i).val) = 6 := by decide +kernel
      have h₂ : (∑ i, (yFar i).val) = 2 := by decide +kernel
      norm_num [mean_eq_count, h₁, h₂]
