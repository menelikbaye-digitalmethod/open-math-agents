import OMAStatements.S_mo_49139

namespace OMA.P_mo_49139

open SimpleGraph

private def triList : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]

private def nbrs (i : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if i = (0, 0) then {(1, 0), (0, 1)}
  else if i = (1, 0) then {(0, 0), (2, 0), (1, 1)}
  else if i = (0, 1) then {(0, 0), (1, 1), (0, 2)}
  else if i = (2, 0) then {(1, 0), (3, 0), (2, 1)}
  else if i = (1, 1) then {(1, 0), (0, 1), (2, 1), (1, 2)}
  else if i = (0, 2) then {(0, 1), (1, 2), (0, 3)}
  else if i = (3, 0) then {(2, 0)}
  else if i = (2, 1) then {(2, 0), (1, 1)}
  else if i = (1, 2) then {(1, 1), (0, 2)}
  else if i = (0, 3) then {(0, 2)}
  else ∅

private def pQ (i j : ℤ × ℤ) : ℚ :=
  if i = (1, 0) then
    if j = (0, 0) then 1 / 12 else if j = (2, 0) then 8 / 9 else if j = (1, 1) then 1 / 36 else 0
  else if i = (0, 1) then
    if j = (0, 0) then 7 / 24 else if j = (1, 1) then 3 / 8 else if j = (0, 2) then 1 / 3 else 0
  else if i = (2, 0) then
    if j = (1, 0) then 1 / 2 else 1 / 4
  else if i = (1, 1) then
    if j = (0, 1) then 7 / 12 else if j = (1, 0) then 1 / 4 else 1 / 12
  else if i = (0, 2) then
    if j = (0, 1) then 1 / 2 else 1 / 4
  else 1 / (nbrs i).card

private def fQ (v : ℤ × ℤ) : ℚ :=
  if v = (0, 0) then 1
  else if v = (1, 0) then 1 / 6
  else if v = (0, 1) then 1 / 2
  else if v = (2, 0) then 1 / 12
  else if v = (1, 1) then 1 / 3
  else if v = (0, 2) then 1 / 4
  else 0

private lemma mem_triList_iff (v : ℤ × ℤ) : v ∈ OMA.S_mo_49139.Tri 4 ↔ v ∈ triList := by
  simp only [OMA.S_mo_49139.Tri, Set.mem_ofPred_eq, triList, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    rcases v with ⟨x, y⟩
    dsimp at hx hy hxy
    have hx3 : x ≤ 3 := by omega
    have hy3 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private lemma mem_nbrs_iff (i j : ℤ × ℤ) :
    j ∈ nbrs i ↔ i ∈ OMA.S_mo_49139.Tri 4 ∧ j ∈ OMA.S_mo_49139.Tri 4 ∧
      |i.1 - j.1| + |i.2 - j.2| = 1 := by
  simp only [mem_triList_iff]
  by_cases hi : i ∈ triList
  · rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hi :
      i = (0, 0) ∨ i = (1, 0) ∨ i = (0, 1) ∨ i = (2, 0) ∨ i = (1, 1) ∨
      i = (0, 2) ∨ i = (3, 0) ∨ i = (2, 1) ∨ i = (1, 2) ∨ i = (0, 3)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · constructor
      · intro hj
        simp only [nbrs, if_pos, Prod.mk.injEq, and_self, Finset.mem_insert,
          Finset.mem_singleton] at hj
        norm_num at hj
        rcases hj with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      · rintro ⟨_, hj, hadj⟩
        rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hj :
          j = (0, 0) ∨ j = (1, 0) ∨ j = (0, 1) ∨ j = (2, 0) ∨ j = (1, 1) ∨
          j = (0, 2) ∨ j = (3, 0) ∨ j = (2, 1) ∨ j = (1, 2) ∨ j = (0, 3)) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · revert hadj; simp [nbrs]
  · simp only [hi, false_and, iff_false]
    simp only [nbrs]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    all_goals first | (exfalso; apply hi; simp [triList, *]; done) | simp

private lemma neighborSet_eq_nbrs (i : ℤ × ℤ) :
    (OMA.S_mo_49139.G 4).neighborSet i = (nbrs i : Set (ℤ × ℤ)) := by
  ext j
  simp only [mem_neighborSet, OMA.S_mo_49139.G, Finset.mem_coe, mem_nbrs_iff]

private lemma pQ_pos_check :
    ∀ i ∈ triList, ∀ j ∈ nbrs i, 0 < pQ i j := by
  intro i hi j hj
  rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hi :
    i = (0, 0) ∨ i = (1, 0) ∨ i = (0, 1) ∨ i = (2, 0) ∨ i = (1, 1) ∨
    i = (0, 2) ∨ i = (3, 0) ∨ i = (2, 1) ∨ i = (1, 2) ∨ i = (0, 3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [nbrs, if_pos, Finset.mem_insert, Finset.mem_singleton] at hj
    norm_num at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [pQ, nbrs]

private lemma pQ_sum_check :
    ∀ i ∈ triList, ∑ j ∈ nbrs i, pQ i j = 1 := by
  intro i hi
  rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hi :
    i = (0, 0) ∨ i = (1, 0) ∨ i = (0, 1) ∨ i = (2, 0) ∨ i = (1, 1) ∨
    i = (0, 2) ∨ i = (3, 0) ∨ i = (2, 1) ∨ i = (1, 2) ∨ i = (0, 3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [nbrs, pQ]
    try norm_num

private lemma fQ_sink_check :
    ∀ v ∈ triList, v.1 + v.2 = 3 → fQ v = 0 := by
  intro v hv hsum
  rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hv :
    v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (2, 0) ∨ v = (1, 1) ∨
    v = (0, 2) ∨ v = (3, 0) ∨ v = (2, 1) ∨ v = (1, 2) ∨ v = (0, 3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp [fQ]; done) | (exfalso; revert hsum; norm_num)

private lemma fQ_harm_check :
    ∀ i ∈ triList, i ≠ (0, 0) → i.1 + i.2 ≠ 3 →
      fQ i = ∑ j ∈ nbrs i, pQ i j * fQ j := by
  intro i hi h0 h3
  rcases (by simpa only [triList, List.mem_cons, List.not_mem_nil, or_false] using hi :
    i = (0, 0) ∨ i = (1, 0) ∨ i = (0, 1) ∨ i = (2, 0) ∨ i = (1, 1) ∨
    i = (0, 2) ∨ i = (3, 0) ∨ i = (2, 1) ∨ i = (1, 2) ∨ i = (0, 3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · simp [nbrs, pQ, fQ]; norm_num
  · simp [nbrs, pQ, fQ]; norm_num
  · simp [nbrs, pQ, fQ]; norm_num
  · simp [nbrs, pQ, fQ]; norm_num
  · simp [nbrs, pQ, fQ]; norm_num
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_49139.main) := by
  intro hmain
  let p : ℤ × ℤ → ℤ × ℤ → ℝ := fun i j => (pQ i j : ℝ)
  let f : ℤ × ℤ → ℝ := fun v => (fQ v : ℝ)
  have hp_pos : ∀ i j, (OMA.S_mo_49139.G 4).Adj i j → 0 < p i j := by
    intro i j hadj
    have hi : i ∈ triList := (mem_triList_iff i).mp hadj.1
    have hj : j ∈ nbrs i := by
      rw [← Finset.mem_coe, ← neighborSet_eq_nbrs i]
      exact hadj
    exact Rat.cast_pos.mpr (pQ_pos_check i hi j hj)
  have hp_sum : ∀ i ∈ OMA.S_mo_49139.Tri 4,
      ∑ᶠ j ∈ (OMA.S_mo_49139.G 4).neighborSet i, p i j = 1 := by
    intro i hi
    rw [neighborSet_eq_nbrs i, finsum_mem_coe_finset]
    have hq := pQ_sum_check i ((mem_triList_iff i).mp hi)
    dsimp only [p]
    exact_mod_cast hq
  have hf_src : f (0, 0) = 1 := by simp [f, fQ]
  have hf_sink : ∀ v ∈ OMA.S_mo_49139.Tri 4, v.1 + v.2 = (4 : ℤ) - 1 → f v = 0 := by
    intro v hv hsum
    have h0 := fQ_sink_check v ((mem_triList_iff v).mp hv) (by omega)
    simp [f, h0]
  have hf_harm : ∀ i, OMA.S_mo_49139.Interior 4 i →
      f i = ∑ᶠ j ∈ (OMA.S_mo_49139.G 4).neighborSet i, p i j * f j := by
    intro i hi
    rw [neighborSet_eq_nbrs i, finsum_mem_coe_finset]
    have hq := fQ_harm_check i ((mem_triList_iff i).mp hi.1) hi.2.1 (by have := hi.2.2; omega)
    dsimp only [p, f]
    exact_mod_cast hq
  have hi10 : OMA.S_mo_49139.Interior 4 (1, 0) := by
    refine ⟨?_, by decide, by decide⟩
    simp [OMA.S_mo_49139.Tri]
  have hi11 : OMA.S_mo_49139.Interior 4 (1, 1) := by
    refine ⟨?_, by decide, by decide⟩
    simp [OMA.S_mo_49139.Tri]
  have hadj_10_00 : (OMA.S_mo_49139.G 4).Adj (1, 0) (0, 0) := by
    refine ⟨hi10.1, ?_, by decide⟩
    simp [OMA.S_mo_49139.Tri]
  have hadj_11_10 : (OMA.S_mo_49139.G 4).Adj (1, 1) (1, 0) :=
    ⟨hi11.1, hi10.1, by decide⟩
  have hadj_10_11 : (OMA.S_mo_49139.G 4).Adj (1, 0) (1, 1) :=
    hadj_11_10.symm
  have hdist10 : (OMA.S_mo_49139.G 4).dist (1, 0) (0, 0) ≤ 1 :=
    SimpleGraph.dist_le (Walk.cons hadj_10_00 Walk.nil)
  have hreach11 : (OMA.S_mo_49139.G 4).Reachable (1, 1) (0, 0) :=
    hadj_11_10.reachable.trans hadj_10_00.reachable
  have hdist11_ne0 : (OMA.S_mo_49139.G 4).dist (1, 1) (0, 0) ≠ 0 := by
    intro h0
    have heq := (hreach11.dist_eq_zero_iff).mp h0
    exact absurd heq (by decide)
  have hdist11_ne1 : (OMA.S_mo_49139.G 4).dist (1, 1) (0, 0) ≠ 1 := by
    intro h1
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
    have hnorm : |(1 : ℤ) - 0| + |(1 : ℤ) - 0| = 1 := hadj.2.2
    norm_num at hnorm
  have hdist_lt : (OMA.S_mo_49139.G 4).dist (1, 0) (0, 0) <
      (OMA.S_mo_49139.G 4).dist (1, 1) (0, 0) := by
    omega
  have hlt := hmain 4 (by omega) p hp_pos hp_sum f hf_src hf_sink hf_harm
    (1, 0) (1, 1) hi10 hi11 hadj_10_11 hdist_lt
  have hf10 : f (1, 0) = 1 / 6 := by simp [f, fQ]
  have hf11 : f (1, 1) = 1 / 3 := by simp [f, fQ]
  rw [hf10, hf11] at hlt
  norm_num at hlt

end OMA.P_mo_49139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49139.main) := OMA.P_mo_49139.disproof_aux
