import OMAStatements.S_mo_251437

/-!
MathOverflow 251437: no `C exp(-c n)` tail bound. Take `n = L^3`, `m = 2L^2`, and weights
`h_k = 1/L^2` for `k < m`, `h_k = -1/L^2` for `m ≤ k < 2m`, and `0` otherwise. Then `∑ h = 0`,
`‖h‖² = 4/L^2 = 4 L/n`, `‖h‖_∞ = 1/L^2 = L/n` and `L/n = 1/L^2 → 0`. Every outcome that puts the
`m` positive weights into bin `0` and the `m` negative weights into bin `1` has `S(h)^2 ≥ 2^2`.
These outcomes have probability `L^{-2m} = exp(-4 L^2 log L)`, which beats `C exp(-c L^3)` for
large `L` since `log L = o(L)`.
-/

namespace OMA.MO251437

open Finset OMA.S_mo_251437

/-- `∑_{j < n} g j` split at `m ≤ n`. -/
lemma sum_split (g : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ range n, g j = ∑ j ∈ range m, g j + ∑ j ∈ Ico m n, g j :=
  (sum_range_add_sum_Ico g hmn).symm

/-- The weights, as a function of the index. -/
noncomputable def g (L : ℕ) (j : ℕ) : ℝ :=
  if j < 2 * L ^ 2 then 1 / (L : ℝ) ^ 2 else if j < 4 * L ^ 2 then -(1 / (L : ℝ) ^ 2) else 0

lemma sums (L : ℕ) (hL : 4 ≤ L) :
    ∑ j ∈ range (L ^ 3), g L j = 0 ∧
    ∑ j ∈ range (L ^ 3), g L j ^ 2 = 4 / (L : ℝ) ^ 2 ∧
    ∑ j ∈ range (L ^ 3), (if j < 2 * L ^ 2 then 1 / (L : ℝ) ^ 2 else 0) = 2 := by
  have h1 : 2 * L ^ 2 ≤ 4 * L ^ 2 := by omega
  have h2 : 4 * L ^ 2 ≤ L ^ 3 :=
    calc 4 * L ^ 2 = L ^ 2 * 4 := by ring
      _ ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hL
      _ = L ^ 3 := by ring
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have split : ∀ f : ℕ → ℝ, ∑ j ∈ range (L ^ 3), f j = ∑ j ∈ range (2 * L ^ 2), f j +
      ∑ j ∈ Ico (2 * L ^ 2) (4 * L ^ 2), f j + ∑ j ∈ Ico (4 * L ^ 2) (L ^ 3), f j := fun f => by
    rw [sum_split f (h1.trans h2), ← sum_Ico_consecutive f h1 h2, add_assoc]
  have A : ∀ j ∈ range (2 * L ^ 2), g L j = 1 / (L : ℝ) ^ 2 := fun j hj => by
    rw [g, if_pos (mem_range.1 hj)]
  have B : ∀ j ∈ Ico (2 * L ^ 2) (4 * L ^ 2), g L j = -(1 / (L : ℝ) ^ 2) := fun j hj => by
    rw [mem_Ico] at hj; rw [g, if_neg (by omega), if_pos hj.2]
  have Cc : ∀ j ∈ Ico (4 * L ^ 2) (L ^ 3), g L j = 0 := fun j hj => by
    rw [mem_Ico] at hj; rw [g, if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [split, sum_congr rfl A, sum_congr rfl B, sum_congr rfl Cc]
    simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, smul_zero]
    rw [show 4 * L ^ 2 - 2 * L ^ 2 = 2 * L ^ 2 by omega]
    ring
  · have A2 : ∀ j ∈ range (2 * L ^ 2), g L j ^ 2 = (1 / (L : ℝ) ^ 2) ^ 2 := fun j hj => by
      rw [A j hj]
    have B2 : ∀ j ∈ Ico (2 * L ^ 2) (4 * L ^ 2), g L j ^ 2 = (1 / (L : ℝ) ^ 2) ^ 2 :=
      fun j hj => by rw [B j hj, neg_sq]
    have C2 : ∀ j ∈ Ico (4 * L ^ 2) (L ^ 3), g L j ^ 2 = 0 := fun j hj => by
      rw [Cc j hj, sq, mul_zero]
    rw [split, sum_congr rfl A2, sum_congr rfl B2, sum_congr rfl C2]
    simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul]
    rw [show 4 * L ^ 2 - 2 * L ^ 2 = 2 * L ^ 2 by omega]
    push_cast
    field_simp
    ring
  · rw [split, sum_congr rfl fun j hj => if_pos (mem_range.1 hj),
      sum_congr rfl fun j hj => if_neg (by rw [mem_Ico] at hj; omega),
      sum_congr rfl fun j hj => if_neg (by rw [mem_Ico] at hj; omega)]
    simp
    field_simp

/-- The tail probability is at least `L^{-4L^2}`. -/
lemma prob_ge (L : ℕ) (hL : 4 ≤ L) :
    1 / (L : ℝ) ^ (4 * L ^ 2) ≤ probTail (L ^ 3) L (fun k => g L k) := by
  have hL2 : 2 ≤ L := by omega
  have h2 : 4 * L ^ 2 ≤ L ^ 3 :=
    calc 4 * L ^ 2 = L ^ 2 * 4 := by ring
      _ ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hL
      _ = L ^ 3 := by ring
  have hLpos : (0 : ℝ) < L := by positivity
  have : NeZero L := ⟨by omega⟩
  have h01 : (1 : Fin L) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.one_mod_eq_one.2 (by omega : L ≠ 1)] at this
  set t : Fin (L ^ 3) → Finset (Fin L) := fun k =>
    if k.val < 2 * L ^ 2 then {0} else if k.val < 4 * L ^ 2 then {1} else univ
  have hsub : Fintype.piFinset t ⊆ univ.filter (fun Y : Fin (L ^ 3) → Fin L =>
      1 ≤ S2 (fun k => g L k) Y) := by
    intro Y hY
    rw [Fintype.mem_piFinset] at hY
    simp only [mem_filter, mem_univ, true_and]
    have hbin : ∑ k ∈ univ.filter (fun k => Y k = 0), g L k = 2 := by
      rw [sum_filter, ← (sums L hL).2.2, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun k _ => ?_
      have hk := hY k
      simp only [t] at hk
      by_cases a1 : k.val < 2 * L ^ 2
      · rw [if_pos a1, mem_singleton] at hk
        rw [if_pos hk, if_pos a1, g, if_pos a1]
      · rw [if_neg a1] at hk
        rw [if_neg a1]
        by_cases a2 : k.val < 4 * L ^ 2
        · rw [if_pos a2, mem_singleton] at hk
          rw [if_neg (by rw [hk]; exact h01)]
        · split_ifs <;> simp [g, a1, a2]
    unfold S2
    calc (1 : ℝ) ≤ 2 ^ 2 := by norm_num
      _ = (∑ k ∈ univ.filter (fun k => Y k = 0), g L k) ^ 2 := by rw [hbin]
      _ ≤ _ := single_le_sum (f := fun i : Fin L => (∑ k ∈ univ.filter (fun k => Y k = i),
          g L k) ^ 2) (fun i _ => sq_nonneg _) (mem_univ (0 : Fin L))
  have hcard : ((Fintype.piFinset t).card : ℝ) = (L : ℝ) ^ (L ^ 3 - 4 * L ^ 2) := by
    rw [Fintype.card_piFinset]
    push_cast
    rw [Fin.prod_univ_eq_prod_range (fun j => (((if j < 2 * L ^ 2 then ({0} : Finset (Fin L))
      else if j < 4 * L ^ 2 then {1} else univ).card : ℕ) : ℝ)) (L ^ 3)]
    rw [← prod_range_mul_prod_Ico _ h2, prod_eq_one, one_mul,
      prod_congr rfl (g := fun _ => (L : ℝ)), prod_const, Nat.card_Ico]
    · intro j hj
      rw [mem_Ico] at hj
      rw [if_neg (by omega), if_neg (by omega)]
      simp
    · intro j hj
      rw [mem_range] at hj
      split_ifs <;> simp
  unfold probTail
  rw [le_div_iff₀ (by positivity)]
  calc 1 / (L : ℝ) ^ (4 * L ^ 2) * (L : ℝ) ^ (L ^ 3) = (L : ℝ) ^ (L ^ 3 - 4 * L ^ 2) := by
        rw [← Nat.sub_add_cancel h2, pow_add, Nat.add_sub_cancel]
        field_simp
    _ = ((Fintype.piFinset t).card : ℝ) := hcard.symm
    _ ≤ _ := by exact_mod_cast card_le_card hsub

end OMA.MO251437

open Finset Filter OMA.S_mo_251437 OMA.MO251437 in
theorem OMA.solution : type_of% @OMA.S_mo_251437.main := by
  intro H
  obtain ⟨C, c, δ, hc, hδ, hb⟩ := H 1 4 one_pos (by norm_num)
  -- choose `L` large
  have e1 : ∀ᶠ L : ℕ in atTop, Real.log L ≤ c / 8 * L := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < c / 8))] with L hL
    simp only [Real.norm_eq_abs, id] at hL
    exact (le_abs_self _).trans (hL.trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg L)]))
  have e2 : ∀ᶠ L : ℕ in atTop, Real.log C / (c / 4) ≤ L :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e3 : ∀ᶠ L : ℕ in atTop, 1 / δ ≤ L :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨L, h1, hlogC, hδL, hL4⟩ := (e1.and (e2.and (e3.and (eventually_ge_atTop 4)))).exists
  have hL4r : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨s0, s2, s1⟩ := sums L hL4
  have hn : ((L ^ 3 : ℕ) : ℝ) = (L : ℝ) ^ 3 := by push_cast; ring
  have hpos : (0 : ℕ) < L ^ 3 := by positivity
  have key := hb (L ^ 3) L (fun k => g L k) (by omega)
    (by
      rw [hn]
      rw [div_le_iff₀ hδ] at hδL
      nlinarith [mul_le_mul_of_nonneg_right hδL (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)])
    (by rw [Fin.sum_univ_eq_sum_range (fun j => g L j)]; exact s0)
    (by
      rw [Fin.sum_univ_eq_sum_range (fun j => g L j ^ 2), s2, hn]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    (by
      rw [Fin.sum_univ_eq_sum_range (fun j => g L j ^ 2), s2, hn]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    ⟨⟨0, hpos⟩, by
      simp only [g, show (0 : ℕ) < 2 * L ^ 2 by positivity, if_true, hn]
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith⟩
    (fun k => by
      rw [hn]
      have hb' : |g L k| ≤ 1 / (L : ℝ) ^ 2 := by
        unfold g
        split_ifs <;> simp
      refine hb'.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  have hlow := prob_ge L hL4
  -- `C exp(-c L^3) < L^{-4 L^2}`
  have hcmp : C * Real.exp (-c * ((L ^ 3 : ℕ) : ℝ)) < 1 / (L : ℝ) ^ (4 * L ^ 2) := by
    rw [hn]
    have hpow : (L : ℝ) ^ (4 * L ^ 2) = Real.exp ((4 * L ^ 2 : ℕ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hLpos]
    rw [hpow, one_div, ← Real.exp_neg]
    rcases le_or_gt C 0 with hC | hC
    · calc C * Real.exp (-c * (L : ℝ) ^ 3) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le
        _ < _ := Real.exp_pos _
    · rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_exp]
      have hlog : Real.log C ≤ c / 4 * L := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hlogC
      push_cast
      have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have : 4 * (L : ℝ) ^ 2 * Real.log L ≤ 4 * (L : ℝ) ^ 2 * (c / 8 * L) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ c / 4)]
  linarith
