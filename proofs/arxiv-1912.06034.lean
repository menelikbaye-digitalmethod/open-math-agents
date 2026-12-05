import OMAStatements.S_arxiv_1912_06034

/-! Counterexample of Fan and Sun type (the quadruple `{1, 7, 8, 15}`, which is `V(1, 7)` in the
classification of Yi, Gill and Bu, arXiv 2610.40694): `ML(1, 7, 8, 15) = 5/22`. This is below
`1/4`, and `5/22` is not of the form `s/(4s+1)`. The lower bound is attained at `t = 7/22`. For the
upper bound, the fractional part of `t` lies in one of fifteen closed intervals with rational end
points, and on each of them one runner is within `5/22` of an explicit integer. -/

namespace OMA.P_arxiv_1912_06034

open OMA.S_arxiv_1912_06034

/-- The four speeds. -/
def V : Fin 4 → ℕ := ![1, 7, 8, 15]

lemma V_inj : Function.Injective V := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [V]

lemma V_pos : ∀ i, 0 < V i := by
  intro i
  fin_cases i <;> simp [V]

lemma dist_le (x : ℝ) (k : ℤ) : distNearestInt x ≤ |x - k| := round_le x k

lemma dist_le_half (x : ℝ) : distNearestInt x ≤ 1 / 2 := abs_sub_round x

lemma le_dist (x c : ℝ) (a : ℤ) (hc : 0 ≤ c) (h1 : c ≤ x - a) (h2 : c ≤ (a + 1) - x) :
    c ≤ distNearestInt x := by
  unfold distNearestInt
  rcases le_or_gt (round x) a with h | h
  · have : ((round x : ℤ) : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (a : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma bddBelow_inf (t : ℝ) :
    BddBelow (Set.range fun i : Fin 4 => distNearestInt (t * (V i : ℝ))) :=
  (Set.finite_range _).bddBelow

lemma bddAbove_sup :
    BddAbove (Set.range fun t : ℝ => ⨅ i : Fin 4, distNearestInt (t * (V i : ℝ))) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (ciInf_le (bddBelow_inf t) 0).trans (dist_le_half _)

lemma cov {u : ℝ} {m : ℤ} (c : ℕ) (k : ℤ) (h1 : (k : ℝ) - 5 / 22 ≤ u * c)
    (h2 : u * c ≤ (k : ℝ) + 5 / 22) :
    |(u + m) * (c : ℝ) - ((k + m * c : ℤ) : ℝ)| ≤ 5 / 22 := by
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

lemma upper (t : ℝ) : (⨅ i : Fin 4, distNearestInt (t * (V i : ℝ))) ≤ 5 / 22 := by
  have key : ∃ i : Fin 4, ∃ k : ℤ, |t * (V i : ℝ) - k| ≤ 5 / 22 := by
    obtain ⟨u, m, hu0, hu1, rfl⟩ : ∃ u : ℝ, ∃ m : ℤ, 0 ≤ u ∧ u < 1 ∧ t = u + m :=
      ⟨Int.fract t, ⌊t⌋, Int.fract_nonneg t, Int.fract_lt_one t, by
        rw [add_comm, Int.floor_add_fract]⟩
    by_cases h0 : u ≤ (5/22 : ℝ)
    · refine ⟨0, 0 + m * 1, ?_⟩; simpa [V] using cov (m := m) 1 (0) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h0
    by_cases h1 : u ≤ (49/176 : ℝ)
    · refine ⟨2, 2 + m * 8, ?_⟩; simpa [V] using cov (m := m) 8 (2) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h1
    by_cases h2 : u ≤ (7/22 : ℝ)
    · refine ⟨1, 2 + m * 7, ?_⟩; simpa [V] using cov (m := m) 7 (2) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h2
    by_cases h3 : u ≤ (23/66 : ℝ)
    · refine ⟨3, 5 + m * 15, ?_⟩; simpa [V] using cov (m := m) 15 (5) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h3
    by_cases h4 : u ≤ (71/176 : ℝ)
    · refine ⟨2, 3 + m * 8, ?_⟩; simpa [V] using cov (m := m) 8 (3) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h4
    by_cases h5 : u ≤ (71/154 : ℝ)
    · refine ⟨1, 3 + m * 7, ?_⟩; simpa [V] using cov (m := m) 7 (3) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h5
    by_cases h6 : u ≤ (53/110 : ℝ)
    · refine ⟨3, 7 + m * 15, ?_⟩; simpa [V] using cov (m := m) 15 (7) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h6
    by_cases h7 : u ≤ (93/176 : ℝ)
    · refine ⟨2, 4 + m * 8, ?_⟩; simpa [V] using cov (m := m) 8 (4) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h7
    by_cases h8 : u ≤ (181/330 : ℝ)
    · refine ⟨3, 8 + m * 15, ?_⟩; simpa [V] using cov (m := m) 15 (8) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h8
    by_cases h9 : u ≤ (93/154 : ℝ)
    · refine ⟨1, 4 + m * 7, ?_⟩; simpa [V] using cov (m := m) 7 (4) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h9
    by_cases h10 : u ≤ (115/176 : ℝ)
    · refine ⟨2, 5 + m * 8, ?_⟩; simpa [V] using cov (m := m) 8 (5) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h10
    by_cases h11 : u ≤ (15/22 : ℝ)
    · refine ⟨3, 10 + m * 15, ?_⟩; simpa [V] using cov (m := m) 15 (10) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h11
    by_cases h12 : u ≤ (115/154 : ℝ)
    · refine ⟨1, 5 + m * 7, ?_⟩; simpa [V] using cov (m := m) 7 (5) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h12
    by_cases h13 : u ≤ (137/176 : ℝ)
    · refine ⟨2, 6 + m * 8, ?_⟩; simpa [V] using cov (m := m) 8 (6) (by push_cast; linarith) (by push_cast; linarith)
    push Not at h13
    refine ⟨0, 1 + m * 1, ?_⟩; simpa [V] using cov (m := m) 1 (1) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨i, k, hk⟩ := key
  exact (ciInf_le (bddBelow_inf t) i).trans ((dist_le _ k).trans hk)

lemma lower : (5 / 22 : ℝ) ≤ ⨅ i : Fin 4, distNearestInt ((7 / 22 : ℝ) * (V i : ℝ)) := by
  apply le_ciInf
  intro i
  fin_cases i
  · exact le_dist _ _ 0 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 2 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 2 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 4 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)

lemma ML_V : ML V = 5 / 22 := by
  unfold ML
  apply le_antisymm
  · exact ciSup_le upper
  · exact lower.trans (le_ciSup bddAbove_sup (7 / 22 : ℝ))

end OMA.P_arxiv_1912_06034

open OMA.P_arxiv_1912_06034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_06034.main) := by
  intro h
  rcases h 4 (by norm_num) V V_inj V_pos with ⟨s, hs⟩ | hs
  · rw [ML_V] at hs
    have hpos : (0 : ℝ) < (4 : ℕ) * (s : ℝ) + 1 := by positivity
    rw [eq_div_iff hpos.ne'] at hs
    have h2 : (5 : ℝ) * (4 * s + 1) = 22 * s := by push_cast at hs; linarith
    have h3 : (5 : ℕ) * (4 * s + 1) = 22 * s := by exact_mod_cast h2
    omega
  · rw [ML_V] at hs
    norm_num at hs
