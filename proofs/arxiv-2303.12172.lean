import OMAStatements.S_arxiv_2303_12172

private theorem row_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    A.mulVec v i = (∑ j, A i j) * v i + ∑ j, (-A i j) * (v i - v j) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem row_terms_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (off : ∀ i j, i ≠ j → A i j < 0) (v : Fin n → ℝ) (i : Fin n)
    (hi : ∀ j, v j ≤ v i) (j : Fin n) : 0 ≤ (-A i j) * (v i - v j) := by
  by_cases h : i = j
  · subst j
    simp
  · exact mul_nonneg (neg_nonneg.mpr (off i j h).le) (sub_nonneg.mpr (hi j))

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_12172.main := by
  intro n A _ off
  classical
  have stable (d ε : ℝ) (hd : 0 < d) (he : 0 ≤ ε)
      (rows : ∀ i, d ≤ ∑ j, A i j) (v : Fin n → ℝ)
      (h : ∀ i, |A.mulVec v i| ≤ ε) (i : Fin n) : |v i| ≤ ε / d := by
    have upper (w : Fin n → ℝ) (hw : ∀ j, A.mulVec w j ≤ ε) : w i ≤ ε / d := by
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ w ⟨i, Finset.mem_univ i⟩
      have hmax (j : Fin n) := hm j (Finset.mem_univ j)
      apply (hmax i).trans
      apply (le_div_iff₀ hd).mpr
      by_cases nonneg : 0 ≤ w m
      · have hn : 0 ≤ ∑ j, (-A m j) * (w m - w j) :=
          Finset.sum_nonneg (fun j _ => row_terms_nonneg A off w m hmax j)
        have hmul := mul_le_mul_of_nonneg_right (rows m) nonneg
        have hrow := hw m
        rw [row_identity] at hrow
        linarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge nonneg) hd.le).trans he
    have hp := upper v (fun j => (abs_le.mp (h j)).2)
    have hn := upper (-v) (fun j => by
      rw [Matrix.mulVec_neg]
      exact neg_le.mpr (abs_le.mp (h j)).1)
    exact abs_le.mpr ⟨neg_le.mp hn, hp⟩
  refine ⟨?_, stable, ?_⟩
  · intro a ε ha he lower rows v h i j
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ v ⟨i, Finset.mem_univ i⟩
    have hmax (k : Fin n) := hm k (Finset.mem_univ k)
    have excess (k : Fin n) : v m - v k ≤ ε / a := by
      by_cases hmk : m = k
      · subst k
        simpa using div_nonneg he ha.le
      · apply (le_div_iff₀ ha).mpr
        have hcoef := lower m k hmk
        rw [abs_of_neg (off m k hmk)] at hcoef
        have single := Finset.single_le_sum (s := Finset.univ)
          (fun j _ => row_terms_nonneg A off v m hmax j) (Finset.mem_univ k)
        have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (hmax k))
        have hrow := h m
        rw [row_identity, rows m, zero_mul, zero_add] at hrow
        linarith
    exact abs_le.mpr ⟨by linarith [excess i, hmax j], by linarith [excess j, hmax i]⟩
  · intro rows v hv
    funext i
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun i => ∑ j, A i j)
      ⟨i, Finset.mem_univ i⟩
    have h := stable (∑ j, A m j) 0 (rows m) le_rfl
      (fun j => hm j (Finset.mem_univ j)) v (by simp [hv]) i
    exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
