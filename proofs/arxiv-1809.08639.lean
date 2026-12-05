import OMAStatements.S_arxiv_1809_08639

open OMA.S_arxiv_1809_08639

private noncomputable def smallP : Fin 6 → Point := ![(-1, 0), (0, -1), (0, 0), (-1, -1), ((-1 / 2), (-1 / 4)), ((-1 / 2), (1 / 2))]
private noncomputable def smallB : Fin 6 → Point := ![((-1 / 2), (-1 / 2)), ((-2 / 3), 0), (-1, (-1 / 2)), (1, -1), (0, 1), ((-1 / 3), 0)]

private lemma smallP_injective : Function.Injective smallP := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [smallP, Prod.mk.injEq] at h <;> norm_num

private lemma smallB_injective : Function.Injective smallB := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [smallB, Prod.mk.injEq] at h <;> norm_num

private lemma small_disjoint : ∀ i j, smallP i ≠ smallB j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [smallP, smallB, Prod.mk.injEq]

set_option maxHeartbeats 1200000 in
private lemma small_general_position :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ aligned (smallP i) (smallP j) (smallP k) := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hik <;> norm_num at hjk <;> norm_num [aligned, smallP]

private lemma small_blocked :
    ∀ i j, i ≠ j → ∃ k, aligned (smallP i) (smallP j) (smallB k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · refine ⟨0, ?_⟩
    change aligned (-1, 0) (0, -1) (-1 / 2, -1 / 2)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (-1, 0) (0, 0) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨2, ?_⟩
    change aligned (-1, 0) (-1, -1) (-1, -1 / 2)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (-1, 0) (-1 / 2, -1 / 4) (1, -1)
    norm_num [aligned]
  · refine ⟨4, ?_⟩
    change aligned (-1, 0) (-1 / 2, 1 / 2) (0, 1)
    norm_num [aligned]
  · refine ⟨0, ?_⟩
    change aligned (0, -1) (-1, 0) (-1 / 2, -1 / 2)
    norm_num [aligned]
  · refine ⟨4, ?_⟩
    change aligned (0, -1) (0, 0) (0, 1)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (0, -1) (-1, -1) (1, -1)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (0, -1) (-1 / 2, -1 / 4) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨5, ?_⟩
    change aligned (0, -1) (-1 / 2, 1 / 2) (-1 / 3, 0)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (0, 0) (-1, 0) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨4, ?_⟩
    change aligned (0, 0) (0, -1) (0, 1)
    norm_num [aligned]
  · refine ⟨0, ?_⟩
    change aligned (0, 0) (-1, -1) (-1 / 2, -1 / 2)
    norm_num [aligned]
  · refine ⟨2, ?_⟩
    change aligned (0, 0) (-1 / 2, -1 / 4) (-1, -1 / 2)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (0, 0) (-1 / 2, 1 / 2) (1, -1)
    norm_num [aligned]
  · refine ⟨2, ?_⟩
    change aligned (-1, -1) (-1, 0) (-1, -1 / 2)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (-1, -1) (0, -1) (1, -1)
    norm_num [aligned]
  · refine ⟨0, ?_⟩
    change aligned (-1, -1) (0, 0) (-1 / 2, -1 / 2)
    norm_num [aligned]
  · refine ⟨5, ?_⟩
    change aligned (-1, -1) (-1 / 2, -1 / 4) (-1 / 3, 0)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (-1, -1) (-1 / 2, 1 / 2) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (-1 / 2, -1 / 4) (-1, 0) (1, -1)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (-1 / 2, -1 / 4) (0, -1) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨2, ?_⟩
    change aligned (-1 / 2, -1 / 4) (0, 0) (-1, -1 / 2)
    norm_num [aligned]
  · refine ⟨5, ?_⟩
    change aligned (-1 / 2, -1 / 4) (-1, -1) (-1 / 3, 0)
    norm_num [aligned]
  · refine ⟨0, ?_⟩
    change aligned (-1 / 2, -1 / 4) (-1 / 2, 1 / 2) (-1 / 2, -1 / 2)
    norm_num [aligned]
  · refine ⟨4, ?_⟩
    change aligned (-1 / 2, 1 / 2) (-1, 0) (0, 1)
    norm_num [aligned]
  · refine ⟨5, ?_⟩
    change aligned (-1 / 2, 1 / 2) (0, -1) (-1 / 3, 0)
    norm_num [aligned]
  · refine ⟨3, ?_⟩
    change aligned (-1 / 2, 1 / 2) (0, 0) (1, -1)
    norm_num [aligned]
  · refine ⟨1, ?_⟩
    change aligned (-1 / 2, 1 / 2) (-1, -1) (-2 / 3, 0)
    norm_num [aligned]
  · refine ⟨0, ?_⟩
    change aligned (-1 / 2, 1 / 2) (-1 / 2, -1 / 4) (-1 / 2, -1 / 2)
    norm_num [aligned]

/-- The evaluation matrix on the six initial points and four of the blockers
has determinant 1/20736. The equations below apply its inverse. -/
private lemma small_no_cubic :
    ¬ ∃ c : Fin 10 → ℝ, c ≠ 0 ∧
      (∀ i, cubicEval c (smallP i) = 0) ∧ (∀ j, cubicEval c (smallB j) = 0) := by
  rintro ⟨c, hc, hp, hb⟩
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hb 0
  have h7 := hb 1
  have h8 := hb 4
  have h9 := hb 5
  change cubicEval c (-1, 0) = 0 at h0
  change cubicEval c (0, -1) = 0 at h1
  change cubicEval c (0, 0) = 0 at h2
  change cubicEval c (-1, -1) = 0 at h3
  change cubicEval c (-1 / 2, -1 / 4) = 0 at h4
  change cubicEval c (-1 / 2, 1 / 2) = 0 at h5
  change cubicEval c (-1 / 2, -1 / 2) = 0 at h6
  change cubicEval c (-2 / 3, 0) = 0 at h7
  change cubicEval c (0, 1) = 0 at h8
  change cubicEval c (-1 / 3, 0) = 0 at h9
  norm_num [cubicEval] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply hc
  funext i
  fin_cases i
  · change c 0 = 0
    linear_combination h2
  · change c 1 = 0
    linear_combination (-1 : ℝ) * h0 + (11/2 : ℝ) * h2 + (9/2 : ℝ) * h7 + (-9 : ℝ) * h9
  · change c 2 = 0
    linear_combination (-1 : ℝ) * h0 + (-1/2 : ℝ) * h1 + (-1 : ℝ) * h2 + (-64/3 : ℝ) * h4 + (-8/3 : ℝ) * h5 + (8 : ℝ) * h6 + (9 : ℝ) * h7 + (1/2 : ℝ) * h8 + (9 : ℝ) * h9
  · change c 3 = 0
    linear_combination (-9/2 : ℝ) * h0 + (9 : ℝ) * h2 + (18 : ℝ) * h7 + (-45/2 : ℝ) * h9
  · change c 4 = 0
    linear_combination (-3/2 : ℝ) * h0 + (-2 : ℝ) * h1 + (-3/2 : ℝ) * h2 + (-1 : ℝ) * h3 + (-64 : ℝ) * h4 + (-8 : ℝ) * h5 + (32 : ℝ) * h6 + (45/2 : ℝ) * h7 + h8 + (45/2 : ℝ) * h9
  · change c 5 = 0
    linear_combination (1/2 : ℝ) * h1 + (-1 : ℝ) * h2 + (1/2 : ℝ) * h8
  · change c 6 = 0
    linear_combination (-9/2 : ℝ) * h0 + (9/2 : ℝ) * h2 + (27/2 : ℝ) * h7 + (-27/2 : ℝ) * h9
  · change c 7 = 0
    linear_combination (-2 : ℝ) * h1 + (-2 : ℝ) * h3 + (-64 : ℝ) * h4 + (-4 : ℝ) * h5 + (36 : ℝ) * h6 + (18 : ℝ) * h7 + (18 : ℝ) * h9
  · change c 8 = 0
    linear_combination (-1/2 : ℝ) * h0 + h1 + (-5/2 : ℝ) * h2 + (-4 : ℝ) * h5 + (-4 : ℝ) * h6 + (9/2 : ℝ) * h7 + h8 + (9/2 : ℝ) * h9
  · change c 9 = 0
    linear_combination h0 + h2 + (64/3 : ℝ) * h4 + (8/3 : ℝ) * h5 + (-8 : ℝ) * h6 + (-9 : ℝ) * h7 + (-9 : ℝ) * h9

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1809_08639.main) := by
  intro h
  exact small_no_cubic (h 6 smallP smallB smallP_injective smallB_injective
    small_disjoint small_general_position small_blocked)
