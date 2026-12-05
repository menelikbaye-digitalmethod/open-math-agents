import OMAStatements.S_arxiv_2602_07844

open OMA.S_arxiv_2602_07844

namespace OMA.P_arxiv_2602_07844

section Theorem51

lemma simpleBiquadratic_hasSOSDecomp {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    HasSOSDecomp (simpleBiquadratic E) E.card := by
  classical
  let eEquiv : Fin E.card ≃ ↥E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  refine ⟨fun t i j => if (i, j) = (eEquiv t).val then 1 else 0, ?_⟩
  intro x y
  unfold simpleBiquadratic
  have hterm : ∀ t : Fin E.card,
      (∑ i : Fin m, ∑ j : Fin n, (if (i, j) = (eEquiv t).val then (1 : ℝ) else 0) * x i * y j) =
      x (eEquiv t).val.1 * y (eEquiv t).val.2 := by
    intro t
    rw [Finset.sum_eq_single (eEquiv t).val.1]
    · rw [Finset.sum_eq_single (eEquiv t).val.2]
      · simp
      · intro j _ hj
        have hne : ((eEquiv t).val.1, j) ≠ (eEquiv t).val := fun h => hj (congrArg Prod.snd h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (i, j) ≠ (eEquiv t).val := fun h => hi (congrArg Prod.fst h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  have hsum : ∑ t : Fin E.card, (x (eEquiv t).val.1 * y (eEquiv t).val.2) ^ 2 =
      ∑ p : ↥E, (x p.val.1 * y p.val.2) ^ 2 :=
    Equiv.sum_comp eEquiv (fun p : ↥E => (x p.val.1 * y p.val.2) ^ 2)
  rw [hsum, Finset.sum_coe_sort E (fun p : Fin m × Fin n => (x p.1 * y p.2) ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma eval_single_bilinear {m n : ℕ} (f : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    ∑ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i (1 : ℝ) : Fin m → ℝ) a) * ((Pi.single j (1 : ℝ) : Fin n → ℝ) b) =
      f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Pi.single_eq_of_ne ha]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma eval_pair_right_bilinear {m n : ℕ} (f : Fin m → Fin n → ℝ) (i : Fin m) {j l : Fin n}
    (hjl : j ≠ l) (σ : ℝ) :
    ∑ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i (1 : ℝ) : Fin m → ℝ) a) *
        ((Pi.single j 1 + σ • Pi.single l 1 : Fin n → ℝ) b) =
      f i j + σ * f i l := by
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_add j l hjl]
    · simp [Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjl.symm]
      ring
    · intro b _ ⟨hbj, hbl⟩
      simp [Pi.single_eq_of_ne hbj, Pi.single_eq_of_ne hbl]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro h; exact absurd (Finset.mem_univ l) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Pi.single_eq_of_ne ha]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma eval_pair_left_bilinear {m n : ℕ} (f : Fin m → Fin n → ℝ) {i k : Fin m} (hik : i ≠ k)
    (j : Fin n) (σ : ℝ) :
    ∑ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) *
        ((Pi.single j (1 : ℝ) : Fin n → ℝ) b) =
      f i j + σ * f k j := by
  have hinner : ∀ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) *
        ((Pi.single j (1 : ℝ) : Fin n → ℝ) b) =
      f a j * ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) := by
    intro a
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hinner]
  rw [Finset.sum_eq_add i k hik]
  · simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik.symm]
    ring
  · intro a _ ⟨hai, hak⟩
    simp [Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hak]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro h; exact absurd (Finset.mem_univ k) h

lemma eval_pair_both_bilinear {m n : ℕ} (f : Fin m → Fin n → ℝ) {i k : Fin m} (hik : i ≠ k)
    {j l : Fin n} (hjl : j ≠ l) (σ τ : ℝ) :
    ∑ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) *
        ((Pi.single j 1 + τ • Pi.single l 1 : Fin n → ℝ) b) =
      f i j + τ * f i l + σ * f k j + σ * τ * f k l := by
  have hinner : ∀ a : Fin m, ∑ b : Fin n,
      f a b * ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) *
        ((Pi.single j 1 + τ • Pi.single l 1 : Fin n → ℝ) b) =
      (f a j + τ * f a l) *
        ((Pi.single i 1 + σ • Pi.single k 1 : Fin m → ℝ) a) := by
    intro a
    rw [Finset.sum_eq_add j l hjl]
    · simp [Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjl.symm]
      ring
    · intro b _ ⟨hbj, hbl⟩
      simp [Pi.single_eq_of_ne hbj, Pi.single_eq_of_ne hbl]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro h; exact absurd (Finset.mem_univ l) h
  simp_rw [hinner]
  rw [Finset.sum_eq_add i k hik]
  · simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik.symm]
    ring
  · intro a _ ⟨hai, hak⟩
    simp [Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hak]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro h; exact absurd (Finset.mem_univ k) h

lemma simpleBiquadratic_single {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    simpleBiquadratic E (Pi.single i 1) (Pi.single j 1) = if (i, j) ∈ E then 1 else 0 := by
  unfold simpleBiquadratic
  by_cases hmem : (i, j) ∈ E
  · rw [if_pos hmem, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      by_cases h1 : p.1 = i
      · have h2 : p.2 ≠ j := fun h => hp (Prod.ext h1 h)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    · intro h; exact absurd hmem h
  · rw [if_neg hmem]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : p ≠ (i, j) := fun h => hmem (h ▸ hp)
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ j := fun h => hne (Prod.ext h1 h)
      simp [Pi.single_eq_of_ne h2]
    · simp [Pi.single_eq_of_ne h1]

lemma simpleBiquadratic_sign_inv_right {m n : ℕ} (E : Finset (Fin m × Fin n))
    (i : Fin m) {j l : Fin n} (hjl : j ≠ l) :
    simpleBiquadratic E (Pi.single i 1) (Pi.single j 1 + (1 : ℝ) • Pi.single l 1) =
    simpleBiquadratic E (Pi.single i 1) (Pi.single j 1 + (-1 : ℝ) • Pi.single l 1) := by
  unfold simpleBiquadratic
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  by_cases hpj : p.2 = j
  · subst hpj; simp [Pi.single_eq_of_ne hjl]
  · by_cases hpl : p.2 = l
    · subst hpl; simp [Pi.single_eq_of_ne hjl.symm]
    · simp [Pi.single_eq_of_ne hpj, Pi.single_eq_of_ne hpl]

lemma simpleBiquadratic_sign_inv_left {m n : ℕ} (E : Finset (Fin m × Fin n))
    {i k : Fin m} (hik : i ≠ k) (j : Fin n) :
    simpleBiquadratic E (Pi.single i 1 + (1 : ℝ) • Pi.single k 1) (Pi.single j 1) =
    simpleBiquadratic E (Pi.single i 1 + (-1 : ℝ) • Pi.single k 1) (Pi.single j 1) := by
  unfold simpleBiquadratic
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  by_cases hpi : p.1 = i
  · subst hpi; simp [Pi.single_eq_of_ne hik]
  · by_cases hpk : p.1 = k
    · subst hpk; simp [Pi.single_eq_of_ne hik.symm]
    · simp [Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpk]

lemma simpleBiquadratic_sign_inv_both {m n : ℕ} (E : Finset (Fin m × Fin n))
    {i k : Fin m} (hik : i ≠ k) {j l : Fin n} (hjl : j ≠ l) (σ τ : ℝ)
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    simpleBiquadratic E (Pi.single i 1 + σ • Pi.single k 1)
      (Pi.single j 1 + τ • Pi.single l 1) =
    simpleBiquadratic E (Pi.single i 1 + (1 : ℝ) • Pi.single k 1)
      (Pi.single j 1 + (1 : ℝ) • Pi.single l 1) := by
  unfold simpleBiquadratic
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · by_cases hpi : p.1 = i
    · subst hpi; simp [Pi.single_eq_of_ne hik]
    · by_cases hpk : p.1 = k
      · subst hpk; simp [Pi.single_eq_of_ne hik.symm, hσ]
      · simp [Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpk]
  · by_cases hpj : p.2 = j
    · subst hpj; simp [Pi.single_eq_of_ne hjl]
    · by_cases hpl : p.2 = l
      · subst hpl; simp [Pi.single_eq_of_ne hjl.symm, hτ]
      · simp [Pi.single_eq_of_ne hpj, Pi.single_eq_of_ne hpl]

/-- Theorem 5.1: For any `C_4`-free bipartite graph `E`, `SOS-rank(P_E) = |E|`. -/
theorem thm_graph_sos {m n : ℕ} (E : Finset (Fin m × Fin n)) (hfree : IsC4Free E) :
    HasSOSRank (simpleBiquadratic E) E.card := by
  refine ⟨simpleBiquadratic_hasSOSDecomp E, ?_⟩
  rintro r ⟨c, hc⟩
  let v : Fin m × Fin n → Fin r → ℝ := fun p t => c t p.1 p.2
  have hnorm : ∀ p : Fin m × Fin n, ∑ t : Fin r, (v p t) ^ 2 = if p ∈ E then 1 else 0 := by
    rintro ⟨i, j⟩
    have h := hc (Pi.single i 1) (Pi.single j 1)
    rw [simpleBiquadratic_single] at h
    simp_rw [eval_single_bilinear] at h
    exact h.symm
  have hzero : ∀ p : Fin m × Fin n, p ∉ E → ∀ t : Fin r, v p t = 0 := by
    intro p hp
    have hsum := hnorm p
    rw [if_neg hp] at hsum
    intro t
    have hsq : (v p t) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (v p s)).mp hsum t (Finset.mem_univ t)
    exact sq_eq_zero_iff.mp hsq
  have horth_row : ∀ (i : Fin m) {j l : Fin n}, j ≠ l →
      ∑ t : Fin r, v (i, j) t * v (i, l) t = 0 := by
    intro i j l hjl
    have h1 := hc (Pi.single i 1) (Pi.single j 1 + (1 : ℝ) • Pi.single l 1)
    have h2 := hc (Pi.single i 1) (Pi.single j 1 + (-1 : ℝ) • Pi.single l 1)
    rw [simpleBiquadratic_sign_inv_right E i hjl, h2] at h1
    simp_rw [eval_pair_right_bilinear _ i hjl] at h1
    have hdiff : ∑ t : Fin r, ((c t i j + 1 * c t i l) ^ 2 - (c t i j + -1 * c t i l) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have halg : ∀ t : Fin r,
        (c t i j + 1 * c t i l) ^ 2 - (c t i j + -1 * c t i l) ^ 2 =
        4 * (v (i, j) t * v (i, l) t) := fun t => by simp only [v]; ring
    simp_rw [halg, ← Finset.mul_sum] at hdiff
    linarith
  have horth_col : ∀ {i k : Fin m}, i ≠ k → ∀ (j : Fin n),
      ∑ t : Fin r, v (i, j) t * v (k, j) t = 0 := by
    intro i k hik j
    have h1 := hc (Pi.single i 1 + (1 : ℝ) • Pi.single k 1) (Pi.single j 1)
    have h2 := hc (Pi.single i 1 + (-1 : ℝ) • Pi.single k 1) (Pi.single j 1)
    rw [simpleBiquadratic_sign_inv_left E hik j, h2] at h1
    simp_rw [eval_pair_left_bilinear _ hik j] at h1
    have hdiff : ∑ t : Fin r, ((c t i j + 1 * c t k j) ^ 2 - (c t i j + -1 * c t k j) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have halg : ∀ t : Fin r,
        (c t i j + 1 * c t k j) ^ 2 - (c t i j + -1 * c t k j) ^ 2 =
        4 * (v (i, j) t * v (k, j) t) := fun t => by simp only [v]; ring
    simp_rw [halg, ← Finset.mul_sum] at hdiff
    linarith
  have horth_diag : ∀ {i k : Fin m} {j l : Fin n}, i ≠ k → j ≠ l →
      (i, j) ∈ E → (k, l) ∈ E →
      ∑ t : Fin r, v (i, j) t * v (k, l) t = 0 := by
    intro i k j l hik hjl hij hkl
    have hpp := hc (Pi.single i 1 + (1 : ℝ) • Pi.single k 1)
      (Pi.single j 1 + (1 : ℝ) • Pi.single l 1)
    have hpm := hc (Pi.single i 1 + (1 : ℝ) • Pi.single k 1)
      (Pi.single j 1 + (-1 : ℝ) • Pi.single l 1)
    have hmp := hc (Pi.single i 1 + (-1 : ℝ) • Pi.single k 1)
      (Pi.single j 1 + (1 : ℝ) • Pi.single l 1)
    have hmm := hc (Pi.single i 1 + (-1 : ℝ) • Pi.single k 1)
      (Pi.single j 1 + (-1 : ℝ) • Pi.single l 1)
    rw [simpleBiquadratic_sign_inv_both E hik hjl 1 (-1) (by norm_num) (by norm_num)] at hpm
    rw [simpleBiquadratic_sign_inv_both E hik hjl (-1) 1 (by norm_num) (by norm_num)] at hmp
    rw [simpleBiquadratic_sign_inv_both E hik hjl (-1) (-1) (by norm_num) (by norm_num)] at hmm
    simp_rw [eval_pair_both_bilinear _ hik hjl] at hpp hpm hmp hmm
    have hcomb :
        ∑ t : Fin r,
          ((c t i j + 1 * c t i l + 1 * c t k j + 1 * 1 * c t k l) ^ 2 -
           (c t i j + -1 * c t i l + 1 * c t k j + 1 * -1 * c t k l) ^ 2 -
           (c t i j + 1 * c t i l + -1 * c t k j + -1 * 1 * c t k l) ^ 2 +
           (c t i j + -1 * c t i l + -1 * c t k j + -1 * -1 * c t k l) ^ 2) = 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith
    have halg : ∀ t : Fin r,
        (c t i j + 1 * c t i l + 1 * c t k j + 1 * 1 * c t k l) ^ 2 -
        (c t i j + -1 * c t i l + 1 * c t k j + 1 * -1 * c t k l) ^ 2 -
        (c t i j + 1 * c t i l + -1 * c t k j + -1 * 1 * c t k l) ^ 2 +
        (c t i j + -1 * c t i l + -1 * c t k j + -1 * -1 * c t k l) ^ 2 =
        8 * (v (i, j) t * v (k, l) t + v (i, l) t * v (k, j) t) := fun t => by simp only [v]; ring
    simp_rw [halg, ← Finset.mul_sum, Finset.sum_add_distrib] at hcomb
    have hother : ∑ t : Fin r, v (i, l) t * v (k, j) t = 0 := by
      by_cases hil : (i, l) ∈ E
      · have hkj : (k, j) ∉ E := fun h => hfree i k j l hik hjl ⟨hij, hil, h, hkl⟩
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hzero (k, j) hkj t, mul_zero]
      · refine Finset.sum_eq_zero fun t _ => ?_
        rw [hzero (i, l) hil t, zero_mul]
    linarith
  have horth : ∀ p q : ↥E, ∑ t : Fin r, v p.val t * v q.val t = if p = q then 1 else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl]
      have hn := hnorm p.val
      rw [if_pos p.property] at hn
      simpa [sq] using hn
    · rw [if_neg hpq]
      have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
      rcases p with ⟨⟨i, j⟩, hp⟩
      rcases q with ⟨⟨k, l⟩, hq⟩
      by_cases hik : i = k
      · subst hik
        have hjl : j ≠ l := fun h => hne (Prod.ext rfl h)
        exact horth_row i hjl
      · by_cases hjl : j = l
        · subst hjl
          exact horth_col hik j
        · exact horth_diag hik hjl hp hq
  have hli : LinearIndependent ℝ (fun p : ↥E => v p.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p0
    have hdot : ∑ t : Fin r, (∑ p : ↥E, g p • v p.val) t * v p0.val t = 0 := by
      rw [hg]; simp
    have hswap : ∑ t : Fin r, (∑ p : ↥E, g p • v p.val) t * v p0.val t =
        ∑ p : ↥E, g p * ∑ t : Fin r, v p.val t * v p0.val t := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hswap] at hdot
    simp_rw [horth] at hdot
    simp at hdot
    exact hdot
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun] at hle
  exact hle

theorem thm_bsr_ge_zarankiewicz (m n : ℕ) (_hm : 2 ≤ m) (_hn : 2 ≤ n) :
    ∃ E : Finset (Fin m × Fin n),
      IsC4Free E ∧ HasSOSRank (simpleBiquadratic E) (zarankiewicz m n) := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin m × Fin n))).filter fun E => IsC4Free E
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i k j l _ _ h
    exact Finset.notMem_empty _ h.1
  rcases Finset.exists_mem_eq_sup S hne Finset.card with ⟨E, hES, hEcard⟩
  have hfree : IsC4Free E := (Finset.mem_filter.mp hES).2
  have hz : zarankiewicz m n = E.card := by
    unfold zarankiewicz
    have hSeq : (Finset.univ.filter fun F : Finset (Fin m × Fin n) => IsC4Free F) = S := by
      ext F; simp [S]
    rw [hSeq]
    exact hEcard
  rw [hz]
  exact ⟨E, hfree, thm_graph_sos E hfree⟩

end Theorem51

section SmallZarankiewicz

/-- Double-counting upper bound for `C_4`-free bipartite graphs:
`∑_{i} deg(i) * (deg(i) - 1) ≤ n * (n - 1)`. -/
lemma c4Free_double_count {m n : ℕ} (E : Finset (Fin m × Fin n)) (hfree : IsC4Free E) :
    ∑ i : Fin m,
      ((Finset.univ.filter fun j : Fin n => (i, j) ∈ E).card) *
      ((Finset.univ.filter fun j : Fin n => (i, j) ∈ E).card - 1) ≤
    n * (n - 1) := by
  classical
  let N : Fin m → Finset (Fin n) := fun i => Finset.univ.filter fun j => (i, j) ∈ E
  have hcard_off : ∀ i : Fin m, (N i).offDiag.card = (N i).card * ((N i).card - 1) := by
    intro i
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  change ∑ i : Fin m, (N i).card * ((N i).card - 1) ≤ n * (n - 1)
  simp_rw [← hcard_off]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun i => (N i).offDiag) := by
    intro i _ k _ hik
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨j, l⟩ h1 h2
    simp only [Finset.mem_offDiag, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hfree i k j l hik h1.2.2 ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.univ.biUnion fun i : Fin m => (N i).offDiag) ⊆
      (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2.2
  calc (Finset.univ.biUnion fun i : Fin m => (N i).offDiag).card
      ≤ (Finset.univ : Finset (Fin n)).offDiag.card := Finset.card_le_card hsub
    _ = n * (n - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
          Nat.mul_sub_left_distrib, mul_one]

lemma card_eq_sum_deg {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E).card := by
  classical
  have h1 : E.card = ∑ p : Fin m × Fin n, if p ∈ E then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1; ext p; simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

lemma zarankiewicz_le_of_bound {m n B : ℕ}
    (h : ∀ E : Finset (Fin m × Fin n), IsC4Free E → E.card ≤ B) :
    zarankiewicz m n ≤ B := by
  classical
  unfold zarankiewicz
  rw [Finset.sup_le_iff]
  intro E hE
  exact h E (Finset.mem_filter.mp hE).2

lemma le_zarankiewicz_of_witness {m n : ℕ} (E : Finset (Fin m × Fin n)) (h : IsC4Free E) :
    E.card ≤ zarankiewicz m n := by
  classical
  unfold zarankiewicz
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ E, h⟩)

/-- `z(m, 2) = m + 1` for `m ≥ 2`. -/
theorem zarankiewicz_m_2 (m : ℕ) (hm : 2 ≤ m) : zarankiewicz m 2 = m + 1 := by
  apply le_antisymm
  · refine zarankiewicz_le_of_bound fun E hfree => ?_
    have hdc := c4Free_double_count E hfree
    have hsum := card_eq_sum_deg E
    have hpt : ∀ i : Fin m,
        2 * (Finset.univ.filter fun j : Fin 2 => (i, j) ∈ E).card ≤
        2 + ((Finset.univ.filter fun j : Fin 2 => (i, j) ∈ E).card) *
          ((Finset.univ.filter fun j : Fin 2 => (i, j) ∈ E).card - 1) := by
      intro i
      have hle : (Finset.univ.filter fun j : Fin 2 => (i, j) ∈ E).card ≤ 2 := by
        calc _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_filter_le _ _
          _ = 2 := by simp
      set d := (Finset.univ.filter fun j : Fin 2 => (i, j) ∈ E).card
      interval_cases d <;> omega
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at htot
    omega
  · let E : Finset (Fin m × Fin 2) :=
      insert (⟨0, by omega⟩, ⟨1, by omega⟩)
        (Finset.univ.image fun i : Fin m => (i, ⟨0, by omega⟩))
    have hfree : IsC4Free E := by
      intro i k j l hik hjl ⟨hij, hil, hkj, hkl⟩
      simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hij hil hkj hkl
      have hj01 : j.val = 0 ∨ j.val = 1 := by omega
      have hl01 : l.val = 0 ∨ l.val = 1 := by omega
      have hne_ik : i.val ≠ k.val := fun h => hik (Fin.ext h)
      have hne_jl : j.val ≠ l.val := fun h => hjl (Fin.ext h)
      rcases hij with ⟨rfl, rfl⟩ | ⟨_, _, hj0⟩
      · rcases hkj with ⟨hk0, _⟩ | ⟨_, _, hk0⟩
        · exact hik hk0.symm
        · have := congrArg Fin.val hk0; dsimp at this; omega
      · rcases hil with ⟨hi0, hl1⟩ | ⟨_, _, hl0⟩
        · rcases hkl with ⟨hk0, _⟩ | ⟨_, _, hl0⟩
          · exact hik (hi0.trans hk0.symm)
          · have h1 := congrArg Fin.val hl1; have h2 := congrArg Fin.val hl0; dsimp at h1 h2; omega
        · have h1 := congrArg Fin.val hj0; have h2 := congrArg Fin.val hl0; dsimp at h1 h2; omega
    have hcard : E.card = m + 1 := by
      have hnot : (⟨0, by omega⟩, (⟨1, by omega⟩ : Fin 2)) ∉
          (Finset.univ.image fun i : Fin m => (i, (⟨0, by omega⟩ : Fin 2))) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, not_exists]
        intro i ⟨_, h⟩
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact congrArg Prod.fst h
    rw [← hcard]
    exact le_zarankiewicz_of_witness E hfree

lemma zarankiewicz_m_3_le (m : ℕ) : zarankiewicz m 3 ≤ m + 3 := by
  refine zarankiewicz_le_of_bound fun E hfree => ?_
  have hdc := c4Free_double_count E hfree
  have hsum := card_eq_sum_deg E
  have hpt : ∀ i : Fin m,
      2 * (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ E).card ≤
      2 + ((Finset.univ.filter fun j : Fin 3 => (i, j) ∈ E).card) *
        ((Finset.univ.filter fun j : Fin 3 => (i, j) ∈ E).card - 1) := by
    intro i
    have hle : (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ E).card ≤ 3 := by
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
        _ = 3 := by simp
    set d := (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ E).card
    interval_cases d <;> omega
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at htot
  omega

/-- `z(3, 3) = 6`. -/
theorem zarankiewicz_3_3 : zarankiewicz 3 3 = 6 := by
  apply le_antisymm (by simpa using zarankiewicz_m_3_le 3)
  let E : Finset (Fin 3 × Fin 3) :=
    {(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0)}
  have hfree : IsC4Free E := by unfold IsC4Free; decide
  have hcard : E.card = 6 := by decide
  rw [← hcard]
  exact le_zarankiewicz_of_witness E hfree

/-- `z(4, 3) = 7`. -/
theorem zarankiewicz_4_3 : zarankiewicz 4 3 = 7 := by
  apply le_antisymm (by simpa using zarankiewicz_m_3_le 4)
  let E : Finset (Fin 4 × Fin 3) :=
    {(0, 0), (1, 0), (2, 0), (0, 1), (3, 1), (1, 2), (3, 2)}
  have hfree : IsC4Free E := by unfold IsC4Free; decide
  have hcard : E.card = 7 := by decide
  rw [← hcard]
  exact le_zarankiewicz_of_witness E hfree

end SmallZarankiewicz

end OMA.P_arxiv_2602_07844

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_07844.main := by
  exact ⟨fun _ _ => OMA.P_arxiv_2602_07844.thm_graph_sos,
    OMA.P_arxiv_2602_07844.thm_bsr_ge_zarankiewicz,
    OMA.P_arxiv_2602_07844.zarankiewicz_m_2, OMA.P_arxiv_2602_07844.zarankiewicz_3_3,
    OMA.P_arxiv_2602_07844.zarankiewicz_4_3⟩
