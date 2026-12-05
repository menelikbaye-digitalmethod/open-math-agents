import OMAReductions.R_mo_203962_R1

-- Reduction mo-203962.R1.H1.R1 of step mo-203962.R1.H1

/-!
# Split 1D, 2-Row, and ≥3-Row Cases for the Fractional Ferrers Coloring Bound

Discharges empty and 1-dimensional Young diagrams (`D.colLen 0 ≤ 1` or `D.rowLen 0 ≤ 1`)
by placing weight `1` per cell on distinct colors `0, ..., N - 1`, and splits the remaining
diagrams (`2 ≤ D.colLen 0 ∧ 2 ≤ D.rowLen 0`) into 2-row diagrams (`D.colLen 0 = 2`) and
diagrams with at least 3 rows (`3 ≤ D.colLen 0`).
-/

namespace OMA.R_mo_203962_R1_H1_R1

private lemma exists_one_dim {D : YoungDiagram} (N : ℕ) (e : D.cells ≃ Fin N)
    (h0 : (∀ a : D.cells, a.val.1 = 0) ∨ (∀ a : D.cells, a.val.2 = 0)) :
    ∃ N' d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N' ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N' → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  classical
  refine ⟨N, 1, fun i => if i < N then 1 else 0, Nat.one_pos, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs <;> omega
  · intro i hi
    simp [Nat.not_lt.mpr hi]
  · refine ⟨fun a i => if e a = i then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro a
      simp
    · intro r i
      calc ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), (if e a = i then 1 else 0)
        _ ≤ ∑ a : D.cells, (if e a = i then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ j : Fin N, (if j = i then 1 else 0) :=
            Fintype.sum_equiv e _ (fun j => if j = i then 1 else 0) (fun _ => rfl)
        _ = 1 := by simp
    · intro s i
      calc ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), (if e a = i then 1 else 0)
        _ ≤ ∑ a : D.cells, (if e a = i then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ j : Fin N, (if j = i then 1 else 0) :=
            Fintype.sum_equiv e _ (fun j => if j = i then 1 else 0) (fun _ => rfl)
        _ = 1 := by simp
    · intro i
      calc ∑ a : D.cells, (if e a = i then 1 else 0)
        _ = ∑ j : Fin N, (if j = i then 1 else 0) :=
            Fintype.sum_equiv e _ (fun j => if j = i then 1 else 0) (fun _ => rfl)
        _ = 1 * (if i.val < N then 1 else 0) := by simp [i.isLt]
  · intro k
    by_cases hk : k ≤ N
    · have hsum : ∑ i ∈ Finset.range k, (if i < N then 1 else 0) = k := by
        have : ∀ i ∈ Finset.range k, (if i < N then 1 else 0) = 1 := fun i hi =>
          if_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
        simp [Finset.sum_congr rfl this]
      rcases h0 with h1 | h2
      · refine ⟨1, 0, ?_⟩
        have hempty : ({a : D.cells | 1 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells) = ∅ := by
          ext a; simp [h1 a]
        rw [hempty]
        simp [hsum]
      · refine ⟨0, 1, ?_⟩
        have hempty : ({a : D.cells | 0 ≤ a.val.1 ∧ 1 ≤ a.val.2} : Set D.cells) = ∅ := by
          ext a; simp [h2 a]
        rw [hempty]
        simp [hsum]
    · have hnk : N < k := lt_of_not_ge hk
      refine ⟨0, 0, ?_⟩
      have huniv : ({a : D.cells | 0 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells) = Set.univ := by
        ext a; simp
      have hcard : (Set.univ : Set D.cells).ncard = N := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fin]
      have hsum : ∑ i ∈ Finset.range k, (if i < N then 1 else 0) = N := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        have hflt : (Finset.range k).filter (· < N) = Finset.range N := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨lt_trans h hnk, h⟩⟩
        rw [hflt, Finset.card_range]
      rw [huniv]
      simp [hcard, hsum]

private lemma colLen_le_one {D : YoungDiagram} (h : D.colLen 0 ≤ 1) :
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  have h1 : ∀ a : D.cells, a.val.1 = 0 := by
    intro a
    have hlt : a.val.1 < D.colLen a.val.2 := YoungDiagram.mem_iff_lt_colLen.mp a.2
    have hle : D.colLen a.val.2 ≤ D.colLen 0 := D.colLen_anti 0 a.val.2 (Nat.zero_le _)
    omega
  refine exists_one_dim (D.rowLen 0) ?_ (Or.inl h1)
  exact
    { toFun := fun a => ⟨a.val.2, YoungDiagram.mem_iff_lt_rowLen.mp (by rw [← h1 a]; exact a.2)⟩
      invFun := fun i => ⟨(0, i.val), YoungDiagram.mem_iff_lt_rowLen.mpr i.isLt⟩
      left_inv := fun a => Subtype.ext (Prod.ext (h1 a).symm rfl)
      right_inv := fun i => Fin.ext rfl }

private lemma rowLen_le_one {D : YoungDiagram} (h : D.rowLen 0 ≤ 1) :
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  have h2 : ∀ a : D.cells, a.val.2 = 0 := by
    intro a
    have hlt : a.val.2 < D.rowLen a.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp a.2
    have hle : D.rowLen a.val.1 ≤ D.rowLen 0 := D.rowLen_anti 0 a.val.1 (Nat.zero_le _)
    omega
  refine exists_one_dim (D.colLen 0) ?_ (Or.inr h2)
  exact
    { toFun := fun a => ⟨a.val.1, YoungDiagram.mem_iff_lt_colLen.mp (by rw [← h2 a]; exact a.2)⟩
      invFun := fun i => ⟨(i.val, 0), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩
      left_inv := fun a => Subtype.ext (Prod.ext rfl (h2 a).symm)
      right_inv := fun i => Fin.ext rfl }

/-- Fractional Ferrers coloring cut bound for 2-row Young diagrams. -/
def H1 : Prop :=
  ∀ D : YoungDiagram, D.colLen 0 = 2 → 2 ≤ D.rowLen 0 →
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i

/-- Fractional Ferrers coloring cut bound for Young diagrams with at least 3 rows
and at least 2 columns. -/
def H2 : Prop :=
  ∀ D : YoungDiagram, 3 ≤ D.colLen 0 → 2 ≤ D.rowLen 0 →
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i

theorem main : H1 → H2 → OMA.R_mo_203962_R1.H1 := by
  intro h1 h2 D
  by_cases hc : D.colLen 0 ≤ 1
  · exact colLen_le_one hc
  · by_cases hr : D.rowLen 0 ≤ 1
    · exact rowLen_le_one hr
    · have hr2 : 2 ≤ D.rowLen 0 := by omega
      by_cases hc2 : D.colLen 0 = 2
      · exact h1 D hc2 hr2
      · have hc3 : 3 ≤ D.colLen 0 := by omega
        exact h2 D hc3 hr2

end OMA.R_mo_203962_R1_H1_R1
