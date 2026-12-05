import OMAStatements.S_arxiv_1905_00099

namespace OMA.P_arxiv_1905_00099

open OMA.S_arxiv_1905_00099

def matching (p : ℕ) : SimpleGraph (Fin p × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma large_threshold {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 2 * (p : ℝ) ≤ t) :
    HasThreshold (matching p) t := by
  let s : ℝ := 1 + 1 / (p : ℝ)
  have hs : 1 < s := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    dsimp [s]
    linarith [one_div_pos.mpr this]
  have hb (i : Fin p) : s * (i.val : ℝ) < (i.val : ℝ) + 1 := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hi : (i.val : ℝ) < p := by exact_mod_cast i.isLt
    dsimp [s]
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith [(div_lt_one hp').2 hi]
  let rank : Fin p × Bool → ℝ := fun v =>
    if v.2 then s * (v.1.val : ℝ) else -(s * (v.1.val : ℝ))
  refine ⟨rank, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩ huv
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp_all [matching, rank]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hi : (i.val : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ p := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := by positivity
    have hj0 : (0 : ℝ) ≤ j.val := by positivity
    have sum_nat : 1 ≤ i.val + j.val := by omega
    have sum_real : (1 : ℝ) ≤ (i.val : ℝ) + j.val := by exact_mod_cast sum_nat
    have hsum : 1 < s * (i.val : ℝ) + s * (j.val : ℝ) := by
      rw [← mul_add]
      nlinarith [mul_le_mul_of_nonneg_left sum_real (show 0 ≤ s by linarith)]
    have hdiff : s * (i.val : ℝ) + s ≤ s * (j.val : ℝ) ∨
        s * (j.val : ℝ) + s ≤ s * (i.val : ℝ) := by
      rcases lt_or_gt_of_ne h' with hlt | hgt
      · left
        have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
        linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ s by linarith)]
      · right
        have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
        linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ s by linarith)]
    have hi1 : 0 ≤ s * (i.val : ℝ) := mul_nonneg (by linarith) hi0
    have hj1 : 0 ≤ s * (j.val : ℝ) := mul_nonneg (by linarith) hj0
    have hbi := hb i
    have hbj := hb j
    cases b <;> cases c <;> simp only [matching, rank, h, false_and, false_iff,
      Bool.false_eq_true, if_false, if_true, not_or, not_le] <;>
      rcases hdiff with hdiff | hdiff <;> constructor
    all_goals first | (rintro ⟨hlo, hhi⟩; linarith) | linarith

lemma small_threshold {p : ℕ} (hp : 8 ≤ p) :
    ¬ HasThreshold (matching p) (p : ℝ) := by
  rintro ⟨rank, hr⟩
  let a (i : Fin p) := min (rank (i, false)) (rank (i, true))
  let b (i : Fin p) := max (rank (i, false)) (rank (i, true))
  have hab (i) : a i ≤ b i := min_le_max
  have hedge (i : Fin p) :
      (-1 ≤ a i + b i ∧ a i + b i < 1) ∨ (p : ℝ) ≤ a i + b i := by
    have e := (hr (i, false) (i, true) (by simp)).mp
      (show (matching p).Adj (i, false) (i, true) from ⟨rfl, by simp⟩)
    simpa only [a, b, min_add_max] using e
  have hcross {i j : Fin p} (hij : i ≠ j) (x y : Bool) :
      ¬ ((-1 ≤ rank (i, x) + rank (j, y) ∧ rank (i, x) + rank (j, y) < 1) ∨
        (p : ℝ) ≤ rank (i, x) + rank (j, y)) := by
    intro h
    exact hij ((hr (i, x) (j, y) (fun e => hij (congrArg Prod.fst e))).mpr h).1
  have ha (i) : ∃ x : Bool, a i = rank (i, x) := by
    rcases min_choice (rank (i, false)) (rank (i, true)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hb (i) : ∃ x : Bool, b i = rank (i, x) := by
    rcases max_choice (rank (i, false)) (rank (i, true)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hbb {i j : Fin p} (hij : i ≠ j) : b i + b j < (p : ℝ) := by
    obtain ⟨x, hx⟩ := hb i
    obtain ⟨y, hy⟩ := hb j
    exact lt_of_not_ge (fun h => hcross hij x y (Or.inr (hx ▸ hy ▸ h)))
  have hba {i j : Fin p} (hij : i ≠ j) :
      ¬ (-1 ≤ a i + b j ∧ a i + b j < 1) := by
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨y, hy⟩ := hb j
    rw [hx, hy]
    exact fun h => hcross hij x y (Or.inl h)
  have hred (i : Fin p) (hi : b i < (p : ℝ) / 2) :
      -1 ≤ a i + b i ∧ a i + b i < 1 := by
    exact (hedge i).resolve_right (by linarith [hab i])
  have hgap {i j : Fin p} (hij : i ≠ j)
      (hi : b i < (p : ℝ) / 2) (hj : b j < (p : ℝ) / 2) (horder : b i ≤ b j) :
      b i - a i + 2 ≤ b j - a j := by
    have hir := hred i hi
    have hjr := hred j hj
    have hu : a j + b i < -1 := by
      by_contra! hf
      exact hba hij.symm ⟨hf, by linarith⟩
    have hl : 1 ≤ a i + b j := by
      by_contra! hf
      exact hba hij ⟨by linarith, hf⟩
    linarith
  have hbound (i : Fin p) (hi : b i < (p : ℝ) / 2) :
      (b i - a i) / 2 < ((p - 2 : ℕ) : ℝ) := by
    have hp2 : 2 ≤ p := by omega
    rw [Nat.cast_sub hp2]
    push_cast
    have hpr : (8 : ℝ) ≤ p := by exact_mod_cast hp
    linarith [(hred i hi).1]
  classical
  -- At most one edge has maximum endpoint rank at least p / 2.
  -- For all other edges, the floored half-widths lie in a range of p - 2 integers.
  let f (i : Fin p) : Option (Fin (p - 2)) :=
    if hi : b i < (p : ℝ) / 2 then
      some ⟨⌊(b i - a i) / 2⌋₊, (Nat.floor_lt (by linarith [hab i])).2 (hbound i hi)⟩
    else none
  have hf : Function.Injective f := by
    intro i j e
    by_contra hij
    change i ≠ j at hij
    by_cases hi : b i < (p : ℝ) / 2 <;> by_cases hj : b j < (p : ℝ) / 2
    · have eq : ⌊(b i - a i) / 2⌋₊ = ⌊(b j - a j) / 2⌋₊ := by
        simpa [f, hi, hj, Fin.ext_iff] using e
      have hu (k : Fin p) := Nat.lt_floor_add_one ((b k - a k) / 2)
      have hl (k : Fin p) := Nat.floor_le (show 0 ≤ (b k - a k) / 2 by linarith [hab k])
      rcases le_total (b i) (b j) with h | h
      · have hlo := hl i
        rw [eq] at hlo
        linarith [hlo, hu j, hgap hij hi hj h]
      · have hlo := hl j
        rw [← eq] at hlo
        linarith [hlo, hu i, hgap hij.symm hj hi h]
    · simp [f, hi, hj] at e
    · simp [f, hi, hj] at e
    · have hc := hbb hij
      linarith [le_of_not_gt hi, le_of_not_gt hj]
  have hc := Fintype.card_le_of_injective f hf
  simp at hc
  omega

end OMA.P_arxiv_1905_00099

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00099.main := by
  intro k l hk hkl
  let p := 2 ^ k
  have hp : 8 ≤ p := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
  have hp' : 0 < p := by omega
  have he : (p : ℝ) = (2 : ℝ)^k := by simp [p]
  have ht : 2 * (p : ℝ) ≤ (2 : ℝ)^l := by
    rw [he, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega : k + 1 ≤ l)
  refine ⟨Fin p × Bool, inferInstance, OMA.P_arxiv_1905_00099.matching p, ?_, ?_⟩
  · exact OMA.P_arxiv_1905_00099.large_threshold hp' ht
  · simpa only [he] using OMA.P_arxiv_1905_00099.small_threshold hp
