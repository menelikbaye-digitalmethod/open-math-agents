import OMAStatements.S_arxiv_2609_08522

namespace OMA.P_arxiv_2609_08522

open OMA.S_arxiv_2609_08522

theorem ball_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (z : Fin n → ℝ) :
    z ∈ simplexBall x d ↔ (∀ i, x i - d ≤ z i) ∧ ∑ i, z i = ∑ i, x i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * d := mul_pos hn' hd
  constructor
  · rintro ⟨l, ⟨hl0, hl1⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · have := mul_nonneg hnd.le (hl0 i)
      simp only
      linarith
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (z i - x i + d) / ((n : ℝ) * d), ⟨fun i => ?_, ?_⟩, ?_⟩
    · apply div_nonneg _ hnd.le
      linarith [h1 i]
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · funext i
      field_simp
      ring

theorem lemma25 (n : ℕ) (x : Fin n → ℝ) (d : ℝ) (hx : x ∈ simplex n) (hd : 0 < d) :
    simplex n = simplexBall (fun _ => 1 / (n : ℝ)) (1 / (n : ℝ)) ∧
      simplex n ∩ simplexBall x d =
        simplexBall
          (fun i => max (x i) d + ((∑ j, min d (x j)) / (n : ℝ) - d))
          ((∑ j, min d (x j)) / (n : ℝ)) ∧
      ∀ y ∈ simplex n, Real.sqrt (∑ i, (x i - y i) ^ 2) ≤ d → y ∈ simplexBall x d := by
  obtain ⟨hx0, hx1⟩ := hx
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hx1
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · ext z
    rw [ball_iff hn _ _ (by positivity)]
    simp only [simplex, Set.mem_ofPred_eq, sub_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hn'.ne']
  · have hpos : 0 < ∑ j, min d (x j) := by
      apply Finset.sum_pos'
      · intro i _
        exact le_min hd.le (hx0 i)
      · by_contra hcon
        push Not at hcon
        have h0 : ∀ i, x i ≤ 0 := by
          intro i
          have := hcon i (Finset.mem_univ i)
          rcases min_le_iff.mp this with h | h
          · linarith
          · exact h
        have : ∑ i, x i ≤ 0 := Finset.sum_nonpos (fun i _ => h0 i)
        linarith
    have hsum : ∑ i, (max (x i) d + ((∑ j, min d (x j)) / (n : ℝ) - d)) = 1 := by
      have h2 : ∀ i, max (x i) d = x i + d - min d (x i) := by
        intro i
        rcases le_total (x i) d with h | h
        · rw [max_eq_right h, min_eq_right h]
          ring
        · rw [max_eq_left h, min_eq_left h]
          ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hx1, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    ext z
    rw [ball_iff hn _ _ (div_pos hpos hn'), hsum, Set.mem_inter_iff, ball_iff hn _ _ hd, hx1]
    simp only [simplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, -⟩
      refine ⟨fun i => ?_, h1⟩
      have : max (x i) d - d ≤ z i := by
        rcases le_total (x i) d with h | h
        · rw [max_eq_right h]
          linarith [h0 i]
        · rw [max_eq_left h]
          exact h2 i
      linarith
    · rintro ⟨h, h1⟩
      refine ⟨⟨fun i => ?_, h1⟩, fun i => ?_, h1⟩
      · have := h i
        have := le_max_right (x i) d
        linarith
      · have := h i
        have := le_max_left (x i) d
        linarith
  · rintro y ⟨-, hy1⟩ hy
    rw [ball_iff hn _ _ hd, hy1, hx1]
    refine ⟨fun i => ?_, rfl⟩
    obtain ⟨-, h⟩ := Real.sqrt_le_iff.mp hy
    have h1 : (x i - y i) ^ 2 ≤ ∑ j, (x j - y j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x j - y j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have := abs_le_of_sq_le_sq' (h1.trans h) hd.le
    linarith [this.2]

theorem antitone10 : Antitone (![1, 0] : Fin 2 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

theorem mem_ball10 (d : ℝ) (hd : 0 < d) :
    (![1, 0] : Fin 2 → ℝ) ∈ simplexBall (![1, 0] : Fin 2 → ℝ) d := by
  rw [ball_iff (by norm_num) _ _ hd]
  exact ⟨fun i => by linarith, rfl⟩

theorem example32 (d : ℝ) (hd : 0 < d) :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralBall !![1, 0; 0, 0] d ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralBall !![1, 0; 0, 0] d ∧
      (d < 1 / 2 →
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∉ spectralBall !![1, 0; 0, 0] d) := by
  have hone : IsOrthogonal (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    constructor <;> simp
  have hdiag : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      1 * Matrix.diagonal ![1, 0] * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨![1, 0], antitone10, ⟨1, hone, hdiag⟩, 1, hone, ![1, 0], mem_ball10 d hd, hdiag⟩
  · refine ⟨![1, 0], antitone10, ⟨1, hone, hdiag⟩, !![0, 1; 1, 0], ?_, ![1, 0],
      mem_ball10 d hd, ?_⟩
    · constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]
  · rintro hd2 ⟨l, hl, ⟨P, ⟨hP1, hP2⟩, hX⟩, Q, ⟨hQ1, hQ2⟩, μ, hμ, hY⟩
    -- the eigenvalue vector is (1, 0)
    have htr : l 0 + l 1 = 1 := by
      have h := congrArg Matrix.trace hX
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP1] at h
      simp [Matrix.trace_fin_two, Fin.sum_univ_two] at h
      linarith
    have hdet : l 0 * l 1 = 0 := by
      have h := congrArg Matrix.det hX
      have hP : P.det * P.det = 1 := by
        have := congrArg Matrix.det hP2
        simpa using this
      have h0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
        simp [Matrix.det_fin_two]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, h0,
        Fin.prod_univ_two] at h
      have : P.det * P.det * (l 0 * l 1) = 0 := by linear_combination (-1) * h
      rw [hP, one_mul] at this
      exact this
    have h10 : l 1 ≤ l 0 := hl (by decide)
    have hl1 : l 1 = 0 := by
      rcases mul_eq_zero.mp hdet with h | h
      · linarith
      · exact h
    -- so the second coordinate of every point of the simplex ball is at most d
    rw [ball_iff (by norm_num) _ _ hd] at hμ
    obtain ⟨hμ1, hμ2⟩ := hμ
    have hμ0 := hμ1 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hμ2
    have hle : μ 1 ≤ d := by linarith
    -- but diag μ = I/2
    have hD : Matrix.diagonal μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc Matrix.diagonal μ = (Q.transpose * Q) * Matrix.diagonal μ * (Q.transpose * Q) := by
            rw [hQ1]; simp
        _ = Q.transpose * (Q * Matrix.diagonal μ * Q.transpose) * Q := by
            simp only [Matrix.mul_assoc]
        _ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [← hY]
            simp [hQ1]
    have h11 := congrFun (congrFun hD 1) 1
    simp at h11
    linarith

end OMA.P_arxiv_2609_08522

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08522.main :=
  ⟨OMA.P_arxiv_2609_08522.lemma25, OMA.P_arxiv_2609_08522.example32⟩
