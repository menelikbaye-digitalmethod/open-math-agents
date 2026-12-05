import OMAStatements.S_arxiv_2611_19322

namespace OMA.P_arxiv_2611_19322

open OMA.S_arxiv_2611_19322

/-- The residual `∑_{i<j, {i,j} ∉ E} 2 Y_ij ^ 2`. -/
def R {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then 2 * Y i j ^ 2 else 0

theorem R_eq {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) :
    R Y E = ∑ i, ∑ j, if i ≠ j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0 := by
  have key : ∀ i j : Fin p, (if i ≠ j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) =
      (if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) +
      (if j < i ∧ s(j, i) ∉ E then Y j i ^ 2 else 0) := by
    intro i j
    have h1 : s(j, i) = s(i, j) := Sym2.eq_swap
    have h2 : Y j i = Y i j := hY.apply i j
    rw [h1, h2]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne.symm, h.not_gt]
  simp_rw [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i ∧ s(j, i) ∉ E then Y j i ^ 2 else 0)]
  unfold R
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem lower {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S ∈ Omega E) :
    R Y E ≤ ∑ i, ∑ j, (Y - S) i j ^ 2 := by
  rw [R_eq Y hY]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · rw [Matrix.sub_apply, hS.2 i j h.1 h.2, sub_zero]
  · positivity

theorem at_proj {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) :
    ∑ i, ∑ j, (Y - proj Y E) i j ^ 2 = R Y E := by
  rw [R_eq Y hY]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, proj, Matrix.of_apply]
  by_cases h : i = j ∨ s(i, j) ∈ E
  · have h2 : ¬ (i ≠ j ∧ s(i, j) ∉ E) := by tauto
    rw [if_pos h, if_neg h2]; simp
  · have h2 : i ≠ j ∧ s(i, j) ∉ E := by tauto
    rw [if_neg h, if_pos h2]; simp

theorem proj_mem {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) : proj Y E ∈ Omega E := by
  refine ⟨?_, ?_⟩
  · ext i j
    have h1 : s(j, i) = s(i, j) := Sym2.eq_swap
    have h2 : Y j i = Y i j := hY.apply i j
    simp only [Matrix.transpose_apply, proj, Matrix.of_apply, h1, h2, eq_comm (a := j)]
  · intro i j hij hE
    simp [proj, hij, hE]

theorem R_nonneg {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) :
    0 ≤ R Y E := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs <;> positivity

theorem W_eq {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) :
    W Y = wt Y E + R Y E := by
  unfold W wt R
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : s(i, j) ∈ E <;> simp [h1, h2]

/-- If a point `Z0` of `C` attains the lower bound `r` on squared distances, the distance is
`sqrt r`. -/
theorem dF_eq {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (C : Set (Matrix (Fin p) (Fin p) ℝ))
    (r : ℝ) (Z0 : Matrix (Fin p) (Fin p) ℝ) (hZ0 : Z0 ∈ C)
    (h0 : ∑ i, ∑ j, (Y - Z0) i j ^ 2 = r)
    (hlow : ∀ Z ∈ C, r ≤ ∑ i, ∑ j, (Y - Z) i j ^ 2) : dF Y C = Real.sqrt r := by
  unfold dF
  refine IsLeast.csInf_eq ⟨⟨Z0, hZ0, ?_⟩, ?_⟩
  · simp only [frob, h0]
  · rintro _ ⟨Z, hZ, rfl⟩
    exact Real.sqrt_le_sqrt (hlow Z hZ)

end OMA.P_arxiv_2611_19322

open OMA.S_arxiv_2611_19322 OMA.P_arxiv_2611_19322 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19322.main := by
  intro p d Y hY
  refine ⟨fun E => ?_, ?_⟩
  · have hd : dF Y (Omega E) = Real.sqrt (R Y E) :=
      dF_eq Y _ _ (proj Y E) (proj_mem Y hY E) (at_proj Y hY E) (fun Z hZ => lower Y hY E Z hZ)
    refine ⟨proj_mem Y hY E, ?_, ?_⟩
    · rw [hd, frob, at_proj Y hY E]
    · rw [hd, Real.sq_sqrt (R_nonneg Y E), R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  · have hne : (B p d).Nonempty := ⟨∅, by simp [B]⟩
    obtain ⟨E0, hE0, hmin⟩ := Set.exists_min_image (B p d) (R Y) (Set.toFinite _) hne
    have hd : dF Y (Sd p d) = Real.sqrt (R Y E0) := by
      refine dF_eq Y _ _ (proj Y E0) ?_ (at_proj Y hY E0) ?_
      · exact Set.mem_biUnion hE0 (proj_mem Y hY E0)
      · intro Z hZ
        obtain ⟨E1, hE1, hZ1⟩ := Set.mem_iUnion₂.mp hZ
        exact (hmin E1 hE1).trans (lower Y hY E1 Z hZ1)
    rw [hd, Real.sq_sqrt (R_nonneg Y E0)]
    refine ⟨⟨E0, hE0, ?_⟩, ?_⟩
    · rw [W_eq Y E0]; ring
    · rintro _ ⟨E1, hE1, rfl⟩
      have := hmin E1 hE1
      rw [W_eq Y E1]; linarith
